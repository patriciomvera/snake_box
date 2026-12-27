import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x20230440841)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x107607262)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb5563234)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e635270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x14224447889) (leaf 0x11161b434)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x12de54278)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e899) (leaf 0x142854))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x87)) (.fork (leaf 0x1622bc558a7) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf45e1258)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x125e44274)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5388)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x101dfc260)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcd593242)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x13a2544681d) (leaf 0x134e6227c)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4e891) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2c45682d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb956b236)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x12263d272)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe3dc024e)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ba354668c5)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x120890)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x13e84c)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdedb624c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x134838)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x73066)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x129e4c276)) (leaf 0x1d239c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1298a2)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb155b2b4)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x11a62d26e)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1e22c457831) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x103e003fe)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xd159b244)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x108e0a264)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762b45582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x139842)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1358ba)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x12fe5827a)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x5b036)) (.fork (leaf 0x1622bc5388f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe75c738c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x11862926c)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xcf597242)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x20238460881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x13a8c4)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x128820)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x11562326a)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x133e6027c)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629c51883) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb836e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x110619430)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12e8ac)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x12be50278)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb355f2bc)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x11c63126e)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x105e04262)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd2d9e33a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x14227c4781f) (leaf 0x140850)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19224444809) (leaf 0x132834)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6565234)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x11f637270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12789e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec578ab)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x111e1c436)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12620c09803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x13d8ca)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1622bc5582f) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf55e3258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x11762744c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150870))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1025fd3f8)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xce595242)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1ba2744a81d) (leaf 0x13f84e)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd95ab248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf15db256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba56d236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x12363f272)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x114e2226a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xff5f73ec)) (leaf 0x1e634c49853))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1ba2744d81d) (leaf 0x13365f27c)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2bb))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x10fe18268)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x79072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x13c848)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe9dcc252)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x11b62f26e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1318b2)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124898)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10960b414)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12b826)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x12163b272)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe35bf24e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x16228448889) (leaf 0x113e2026a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x130e5a27a)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b3364)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2d459895) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x10e615266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x6a054)) (.fork (leaf 0x1622bc5382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe7dc838e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13783e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x122894)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1338b6)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12c8a8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x125643274)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x13683c)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x130830)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x121812)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1422744681d) (leaf 0x13466127c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b9370)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4d82302)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x12ce52278)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb4561234)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1388c0)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x106605262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x17e27c4b88f) (leaf 0x139e6c280)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x153876))) (.fork (.fork (leaf 0x15224444809) (leaf 0x10760740c)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5d64234)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12781e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x16224447889) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf4de2258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc6250)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1ba2f44e895) (leaf 0x134e624c2)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 78 [74, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd8daa248)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc51833) (leaf 0x15587a))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023f460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x122e3e272)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x114621440)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x13a26c4a81d) (leaf 0x132e5e27c)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d452895) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1348b8)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf8dea25a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe95cb252)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x20220430841) (leaf 0x131832)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c244)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124818)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb7d68236)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x1398c2)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x11361f26a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x13065927a)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2cc52895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5d03a)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12d8aa)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x128649276)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe7dc8250)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1035ff260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12589a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x133836)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12c828)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x124e42274)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1288a0)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x115623444)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1005f93f0)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1422744a81d) (leaf 0x133e604be)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x110e1a268)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc578ab) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfadee25c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc4581300)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x12c651278)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11a804)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x138840)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456891) (leaf 0x152874))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x105e04406)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x123816)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x1408d0)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2d459833) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x15226444809) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6d66234)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x11fe38270)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13583a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x12f65727a)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb224a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5a034)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf5de4258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x13b846)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x117e2826c)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xced96242)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf1ddc256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x13a844)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1458da))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe45c1380)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be35c678c7)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x114e22442)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xffdf825e)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb824c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x110619268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12e82c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c8c8)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xea5cd252)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x11be3026e)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x105603262)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xd259d338)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd7da8248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x13623445883) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5582b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12b8a6)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb8d6a236)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe35bf37c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x113e2043e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfedf625e)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ba2844e89b) (leaf 0x13165b27a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12681c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x10e615428)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x72064)) (.fork (leaf 0x17e2c45788f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e80c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x12964b276)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x129822)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1378be)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc48831) (leaf 0x151872))) (.fork (.fork (leaf 0x2022043e841) (leaf 0x103e00260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd0d9a244)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc59833) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x10c611266)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf3de0258)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x125643484)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe65c5250)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1308b0)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x121892)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x1346614c0)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de39c578a7)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x11161b268)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x11f80e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x11de34270)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x106e06262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xea1742a815) (leaf 0xd45a1246)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d280)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38fa776c06d02b13bae22e878f08753ba626d893f09a93b9e06780d11c793b9635986b71c753b8e12d878b115d3b8612487150e1d3b7e45686df1c0e1b8a76eced91db707b40f48e389db306f47504ed783e607c471c4ed59a5634ea747ce8f17293b4e7478b929da33a3c5c84ecf9d1e2e3a766ce8f171939867308aa69d9739845524ec99cc22a8a763ce6115413b167308a9e9cbb397454c4ec39cba2a5a760ce5d15293afe72e8a929d7b39745484e639cc629ea75dce6314f13ae67318a769d6f398c53a4eb59cc629ca759ce8314d53ac67358a149d5f39ac5094ead9cd62842755ce6b141d3aa673b89f29ce339c44f14ea79ce22782739ce7313a9399e73989d29cfb271473e8e67136d3a9673e89b29d4722c443186230f6d3a86116821a9d3f136c49284d89d3b115c26c4e9b89be111c24d4e99883a107c4604e97915e18243e487a69d2b18243e4863a9d27390c1b686bf06c53a4606388a29d1f2e247238b8a9d1b29f42278a7e9d1722a40cf84610aa93a2603380629d0f27ac4f68e8586ee229a731ca6f1c8a29c272eca8d151e397e2318465115203944584e6d94fa23cc53f4e6995522aac732c0f509062292730ca9b1c9a2a72737c3b9012222aa740ca5b14b223b45174e7b948602ac5224e839d0629545218a451cea3a0c73c8e6b14aa39ec5028a15144e3a0c7358e7714aa39ec52b8a3b147a28bc5118a131d02280a73aca1911d6286a73dca45148627ec46e89fc9d073a0c73d8e6b142e39e45048e7513f239c44f48e6f1cc239947348e6d1cbe397469c8d3712f1397672e89869cbf397c4ca4e6d9cda267a734ce691359399673289bc9cc339844e64e6f9cde276a73dce6b1cf239dc7388e73145628b450c8a1b142a281450389fb13fa27d44f189d51cf6399c73189b5136e26c44d28d9d134539ee4e289bf138202c473d4e839cd639e473b8a3f148228bc73f8a27142a281c740c9f313d623644f64e7f945e28644728a1a9cfb39f44d08e41134539f673189a49cf70fec4514e6b9416392c5064e799cee39d44fb4e779cee39e47358e671cc6271c4e489c1136a26dc4d889a51b36268a73cce7313ad39de73889e49ceb39d47398e6f13b139d673889e69ce7273c72489d09ce3277472189de9cdf398473589ca9cc3399473089ba9ccb39a473289aa9cd339b4734899c9cdb39b47378d371a6a25da737ce5d130939b672f89929cd7398473389b89cc3399473089a89ccb39a4732899a9cd339a47358d351a6625d2735ce5d130539a672f89909ccf398473189a69cc3399473089989ccb39947338d331a6225ca733ce5d1301399672f898e9cc739844cb8e631cca34bc696896e9ccb39744be4e639cbe262a730ce611cc634c469789709cc739744bf4e61931a397e44f89889cbb226c4bd4e5b801224640054e598012245c0054e57801224540054e558012244c0054e53801224340054e51801224040054e4f800a23440034e4d800a233c0034e4b800a23340034e49800a232c0034e47800223240014e458002231c0014e43800223140014e418002230c0014e3f9142227445e4e3d913e226c45d4e3b913a228445c4e399136227c45b4e37801622640044e358016225c0044e33801622540044e318016224c0044e2f801622440044e2d911a002a715c88b001538a6444800a9c4f22140054e2590e6002a711c8710015388640d800a9c3f20640054e1d902e002a70dc81500153866409800a9c2f20440054e158ef6002a709c779001538463bb800a9c1f18e40034e0d8c6e001a705c635000d382631980069c0f18c40034e058c5e001a701c62d000d380631580069bff18a40034dfd8c4e001a6fdc5f9000537e62fb80029bef17cc0054df58be2002a6f9c479000d37c623b80069bdf11d40034ded88e6001a6f5c471000d37a623780069bcf11b40034de588d6001a6f1c469000d378623380069bbf10e40014ddd886e000a6edc4350005376621980029baf10c40014dd58742001a6e9c39f000d37461ce80069b9f0e6c0034dcd8732001a6e5c397000d37261ca80069b8f0e4c0034dc58722001a6e1c38f000d37061b080029b7f0d7c0014dbd86ba000a6ddc35b000536e61ac80029b6f0d5c0014db586aa000a6d9c351000d36c61a780069b5f0d340034dad8696001a6d5c349000d36a61a380069b4f0d140034da58686001a6d1c341000d368619f80069b3f0c440014d9d861e000a6cdc30d00053666003830b0009365e00383090009365600383070009364e00383050009364600383030009363e00383010009363600182ff0001362e00182fd0001362600182fb0001361e00182f90001361600182f70001360e00182f50001360600482f3001535fe00482f1001535f600482ef001535ee17580089af3092c0044d77836200126bac1af000935ce0d380009ae303740004d6f80e200126b6c061000135ae02f80009ad301740004d6780b600026b2c0590001358e02b80009ac301540024d5f805e00026aec02d0001356e01580009ab300a40004d57804e00026aac0250001354e0028023000d35460028021000d353e002801f000d3536002801d000d352e002801b000d35260028019000d351e00080170005351600080150005350e0008013000535060008011000534fe000800f000534f6000800d0005) (ReplayFast.packedGroup 6 0x3e447bf4f739f321c127eec035006e00e46ad8d571c9239047ee8f73116622d44528f8f1eca3e447ba88a706d20dbc22084471c7e38ec2fe8fc09ec7229445a8f8f0b6e11fc7ba84971bd21dbc7e08f631b6e3f047b18fd70c2e38fc1b788a69f2b3d8c705867a9ed70edc31f83ed0cfe372c77e4db786ca36dc71f8f5b8c2e1c327a3c50908753dce7ee88a3016e3cf445988b5048609746ab8d5b007200d44528f651ab23e3c3b788b1100e188c7ae8f73006a00cc01c8e411e8e3d6a7b9c8ab1ece3d2c7c888a9028e3f347d64fd78e1a37e471d8441114d3eb64358fac9fbb00d46ac8d570072228c79e80b7006e39047ee88b30ede3dbc4528e491eae3f547e08fd7115605e42e488a71eea110422383691ec63dcc71d4fdd9166228c79e80b7006a35646ab80391fba1dbc4528e411ed61dbc01a88a5006e00cc01c8d5b1aae39247208d3d0b6e3d6479c847f1f2a3dc41238f571eea125c7e38f4f049a22ba7b5c1790b92229c7b78f571eea113412688ae9fbb22cc0198039006e00d445288ab1eb2090c2db8d3d1e721dbc6ad8d571c92390423f8f951ee23d5c7ba84971bd23f742728de909c222ac23f85b71c9235243a787530eb21d5c7b288ad04363da47b581ef0e1621fc7df8faa9fbb0fa47118f610c3a38ec22088a69fb7218c78b8f251b9e38fa7ecc2051206081a7ebc8a50ede3dbc7ab8fc11c9216dc23f8f75092e37a47b18f610c2e38fc1b788a69ec7373c7b14fd5914a0f8c7ba88a70882111c1b4836f1c763f4e71f8efd0c7a17f43404f9788fe173427084d89edf22c47b8862310c63dbc7cb4fd189c213944604fcf996e09f465c4fcd914a12bc25c84969f9733ec16b8cfc9f931a6449286969f8f1394270874f0ea61d643ab88ad04363da40f78fab0e161c9c460887f0bbe3f16406888e9f87188c3824fc18cfa257433d4fbf8e4e23027decd0b1cae34327ddc6450da217f42fd4fb988c21eda7d2cfa511453e7e4548f9910ce3e7a7dbcde11bc6124a7dac45b1f313e8e451833b1f453ece29185211c753ec677f88329f5f21947d6c4610aa53e663668f989f57139426f8f691e4a38fa7d4c5a3129e16a27d3c6a10fde19fa7d2c4011262100a7d1c8a30bba0ea42004fa18a3a146c71d4f9f8aa61c1428e851b0c3a38ea7cec5b707520faa7cdc3b107d53d163af870c9e8f1dbc45285b707d6090c7a34f67915604ec7a54f479e8e375c452847f075e3d9c24b4f658e923d92798cf7d115222942db8f590bb60fac1d78219043a242c4568f311152146422f886508b23d142ac4f3191623d5c7978e3b090a375c24a4f839efa3e0c2db8f309f331b2c71d4f958ede00d445280391c8234f479c82431f2a3d5c4588f9788ba218c3118e3b0d961c127cac8a51c8234f42db847f1e723d1c24b8dd71ecf12ac2548f671c753e4e454855d129a15527c8c5bf114d3e3e3f98255115d3e366e88deb1c7d3e2e268894309a53e1e1f48f751ba237ac77e8f869f131a7c35088c09f0f38fc303867a9f0b22a44588865100e154c28e851b1dfe38ec30f87b69f0722ac0bc8e911f0317247bfc3eb12620fa27bec7590e9208727bdc5bf114d3de66e98e3e9eef22947ba8441088e38ec71f86450bfa19f27bac8a5092a250c2494eeb9c8234fc4318f191c7611f42208eea9ee718747b04f719162201c31188631e9a3dbe36687049e773cec4544f6d8882229a711cdd31dfa38fc703867a9ed722d43a787571ed23dac30e86171c7638fc2908ddb0b42169c41d8833079e177c37688c11c460e8a7b5c7050d9638ec29085a7096212bc7ae4f6990b621844604f678c7a18743474f658ea61d6445681eb04353d8e7038e3e9ec31c344b287069ebf180c2fd4f339c1e38fa79fcb3102c62cca7adc033007200dc01a88a51aae35546ad8d610b6e3cc41248e411eb63cfc4588623114a3d642db8f3307d60ebc4588807114a3d3c79b88ae9e7f00d479f88a49ebb1a444ae868e9eb700d4452847f0b6e00e424a8f3f8fe63cfc4574f598b6e3cb27abc7f3049a22ba7aac8a5092619fc6f78efc9ea7183442287a29ea305e44554ef19de222b27a7c4431c7618f4301867c9e9b22c477f8ea29e9705d44554f498da614741d883629e8f229424a84a109253d167968219043a242c3ac88ad07d60fa41d78dd11c763bf431e86010d053d0e454851910ca154a7a0c6d11c753cfe45888071e6e22ca79ec06f071a22a279dc5191e453ce636683af0a460d8a79bc25504b63a8c45a4f359cae08341734f338ea61d644568ef904353cc67968e91043a0ea43ac83ea9e5f18f4300867c9e5b1d241db83ea9e5706e40d98e389e5338fc77e86170d2d3c9e452832109c61272792c7051c021c2a791c8a910ce154a790ce450a22110421d4f1f909220d278ec4f309f23bba78dc45d09a13c6631087049e2f1c344ad870a9e2b218c35a87049e133c242fa4f1388fa3baa788c87710861fe44434f0f9cb621f4401885f111d3c3645a884110b23c02785c8a70d3e1a8429e8545108621044608f098aea3c1e2b98efc9e0b16ec2e088c09e071a4c4ac86969e0322d441d8967106d3bfe3c6878f1c753bf6351869d1c7d3bee4558143020e05d277cc1ef03d61c1477bc86311693bd619086a30d013bbe38a8eee9de707d40fb8e389de33b7c3718eef8e32)) (q (ReplayFast.packedGroup 6 0x17a480e87fb1eae22cc14b88b11dc6202c23088650f7e1edc7018e3f0702406c791501d9ebe00d46b08d571aaa00e47c18e411c92228c06688a5203a16fc453501d915217a43b7901507023bf471f8617114a090c7e4863d070e38ec7ba8441114d406e3108fa09f3f37446e683e89f6b05dc4555015915240547da8f9ea0330a2445f50178f7625643df50159152219c792870b0e0a38fc30e8dd51f421562809c8a3033603327f0c8a9114a3edc7f0855aa0231214221843a9fef17b47fb500fa01e22ca7b5c6af1ed5403e4878296a01b09344594fe99162218c77f87ba9fab370c6e584069bd3339472a8ce69f8b115c71f4f5f9aae00d44528f7b1f0600dc6b080391aaa39047af88a51c923f143b88de91eae3dba6f4cf75114a37a422388a69bd337a43b88f6f11663f547f44fc5914a39244518f9d019a0694455847f1f520ebc1e888b3049236f47ab8f751e9e09344574f5f806a22947bd8035114a39047248d571aaa35847c18f5f11563e743b88f6f1eae229c7208e490ee200e47b78035114a22cc7ba844d049a22ba6f4c36f114d3ce66e18dcb08193f5e47e81769edf3dbc1c28dbc9f3b228c0ca80cc9ebf00d44528033007239246ad8d571c8234f42db847f1ebe1dc47ce8fd70bba0ea43a787530eae0fcc4568413081e07bc79c8dbd1eae37a424b8e3f09ca185c7b4870f0e46230472d887f1f893d7e01c8035114a11fc2db8d611aae35547c18e491c82350445180cd049206940ca8fa9075e36f47ab88b31eea093477188af08863e6471d863d0c3a3d7a7abcf571165402e6e28e3e9b7b22c47b788070c46218c77f8f4d0f82117422b8f990e1e3cce6e48f329f0f22ac0c98f669bb318843db5001996e32e43ed87dd1c7d3dae20a877c9ee7188c4318f729e730e1479c4f3d914606840664f81819a228a7fdce3f0c0e1b9a7eec7631e2d3e0e7c180351ac2355c6aa8039200a3f7445280371c92356c7208ffb1f063f7401a88a5006e00e47248d5b1aae39047c09007116a229c6ab8d551ac23f747c7833b1ab6356401b8035114a390472480391f063e044598f5711621fec14b880f0fe622bc12d8d4106ea0da479088ad1c763d6431e86d10c3e17ec3b38f3c9ff722a47fd9007116622d47ab8f6b1f093fee4528f911eee229a7b5c5e50bd23a42797cfc1114a0dc41b58f2f0c0e3dac71f8e3b09be11f424c4f859f0a22a27b5cfc106e23daa7ffc8ab114a05e42e48f77114d3cf6330869a9f1f228c46d80c6a01320dc4a7883c9f0322947bd8f77114d3dae1b58f2f0c0e38ec21e8e3e9eef3df41ba836f115a3ddc7ac4eeb9efa22942db847f1dd637a44568f6b1eb3087448582189f07355c6aa8d5b1ab200cc01c8d61006a22947ee8f831efa3d647c088a90bd24014720900911663e3c7ab8f85116940266ab8d551ab6356401980391ac200d44528fdd1f063df47ac8f81115217a48048035114a3cf42df88a69e7b355c6aa8d5b1ab200cc01c8d61006e00d44528fdd1f0602e479e8f7d1eb23e0445485e91c9239047ff8ffb200222ca7fdcf7d07d63f044548ffb115a37647c3860d1b7a15744578461049e22c2804c8a307160cec3b68fa4a00f3e3c4594f85916211847c250059e7a0e2c4515003983a30c2800c8a51eea0fac1d88f4f04aa22ba7c0c8ab11b605444518f8102ed3e4e63e8e5318fd3ffe45a8f591aae35546ad8d59006600e46b08037006a22947ee8f831146236c7208e491e7a22ac454819f1efa34f41f48f751ffe18fc7a4867f1e9e1a747c68f9308c222c4459824d115d3fe66838ff89fff3df41f588a91e7a087410c890b115a37647c38dbd10ce1562798c60d115d3d666ab8d551ab6356401980391ac200dc01a88a51fba3e0c7be8e491c823e744518f3d11b622947ac8219043a242c4568f7d0b6e0fac1d785e11bb222cc7c78f57116a22c47988f429bb322a47ba8f871e5e38ec22d8dd90ab93ff62ae88a89ff707ac10c4eeb914a16dc7e08f2f0c0e0dc41b58e3b1c7e12146f44fc78d8e1b3c10c4fdd9fba1dc47e34fbd9f7a34427fccfbd1a1d3f667ec88ac9feb1f1c3e288c09f8f3f1c7ee838b006a22946ac8d571fea1fcc45988af1f1e3d5c12d88b511623fe42f285dd0bde22a44558f4b027a229c1b48f211c823e647754ff99fba0e2c05d8faa9e4311f422e8f209fef21f44474ff59f8e3f7405d838b006a00dc01c8d591aae39247fa88b51f563fc62f285dd0bde3d9c4544fdf8f7a22c27facff5071602ec7ef8f951fe23d827fac8a51ef6229c2238f749fdf3fbc2034ff39c12383433d4f7786d23dda7f8c38b1fbe3fc471f836f114d3fc66fe8dff0cf53f7e1e883d91fbe3fbe49084089fd722a40a38feb114d3f960d68fe49fdb219422c87b69fd7158c2ae4fe99f8238fc304824d115d3f9e43f885f0bc6223a7f2c611115d37a645284971bd212527f1c8b10f7225b43de4f959b9e3e527f0cdef1bd6124a7efc3d107b2101a7cacf951c7d3ede7db88a49f3f22a47cf851b1e453f0e4318fc29f8f3f7401a88a5006600e46ad8d571b6e22d44598fdd01760e2c3b88035007235646ab8fc70bde0cec7d24fab8eea0cec7d24faf9f5e22a27e3c77101760e2c4528e411f463dbc45581791eae17247ba88a7089a09344574f71874a0d8a7ebcf591f3a1d6410d4db79eca) (q (ReplayFast.packedGroup 6 0x229c2a2893b0a81398e45388471cbb111429e4e61915211642b185569cdb1afc35d8e3aa12f425c7368e611cba3aec5458e631d623abc7418e771cf239ac5358a5914da286473f8e7b1436296c1e689ec9cf727cc5038e7b1436286452d8a5913f627f405383f7114539ee50a8a03142628a451d8e7b14a13abe7578a231d663a0451b4eb19d663a047588a3b14a63a0c5364e6da1122ad284bcac9158e425c55b8e6d1571425e75d8a871d863b2c739d08915653aee75d8e731ce2294c84b8eb1147939ce5348e71149a290c5228a6714b623bc52c4e71a12e28e451b8e7f21333ab450f50979d5a3abc5124ead9d5a425c84c8e711ce6425473e50999d0e27c284bd07b140142564df833d1381424e5bd8e5116f942465da8e4f176d423e5e186431789423684688a318e20924639508d98e21dc4639508ba11622bc66987f519a1422e6688f1319a53f2e7e58cfd207633ea7e5c8af1f9633f48238cfa9f973f2c45a4ea99a36396468e4e699a46396c6924eb19d5e28a4758907b1cf22812757ceaf1cd23a1c7544e69a0f6280a844caa921122aa473488ab09122aaa844c8a5155603e44595087974e18945d4508582b222a2841c24d115d4206453884720ff113429e507d915211842ea855aa0f727ec80289fca0f3296452d842b084a38fa83bcbf3180e30245fc8bfb17da24245f250759c9638f2839c7490646191433e5071863a1272837c45709ad41b63038684a0d719fc34283211bfa38fa834c7510e9a2302833c5650ac63bf2832c6990d26380c1988e3ea0c7229c22688a7108e170c2a150618a86229a82fccb7050e32e282ec3a7062e0c4a82dce5f200a15440ac5059874a0e9c71d5057996e09fc65c505589aa378c6d98e3ea0a722bc3d389550f51414682585751f11413e36e88aca09b14ec4534de389a2378c26a504b8aee15ec77e5049916a20cc4b1883aa08f0b4c81d88aea08b0b3445a504391460f0c820c5dd080140fe24b88a4a07b399424488aaa07721544535039914610148109037882238fa81ac08f04860872819c08f043940c6311870ea05f22ac09b8107032a05d2816c079114540ae03e80811c7140a613382651c71409e14d82a5117d40963b888a2a04722b430687430d7a21148055021914610146e28400a0171b7c4564f6d8f4622ba7dbc70f1e661c12711c427085223027ffc7cb0f8e1f143e48e3f08423bae21188c09e5f32dc3e68cb89e270a8c4594f859156066c07381789e932cc40b48b329fd30dac1f54fa189f613e44604f418da63d0280dc6451c753dde3eb87d1118136de22e8e3aa03b22ac2db901c9f9733ec67e8fcb109622b27c8cefd1c7e17f43414d598e561c9471f501d915611fc1d485dd1f513e0e2b888c09aaf22c430c8fe31aab1f3c3ea88c09ab73e644194d61806a229401b80331ac200e47248d5b1aaa355c7208f83203a3e546ac88b5200e3e446db8f77114d35666ab8d551ac23e0c80e8f951ab600cc01b8f7d006a229401c8e491c8234f46ac88a90bca406c7ab833b11663f0412688af0c12180c3068fa1115a3d643b383ab1e7238fc7f484491c763dd41c18f4907ae103279cc40f1e720fc27a4c3a507060d8c7a486d50431406e45888071c8222c46ac8d571aaa35847c1901d1f2a406c77f88a908c221942f28035114a392469f87b70f7e380c7c2861f06fa38ec7d08e3f087a3c4a7fbc7691fed3dbe5718af89ab300cc01c8d571aaa35847c1901d1f2a356c01b8f7d1ab200d44528f7b1efe3924720833b1ede3d5c7ba8f2f1dd622b44558fff1eb2064c2f78e2309be3edc22484d3115e203c8074f6f9aae35546b08f83203a3e547248e410eda3dba7a7c37d0ab13eae491840a9ebf218c36586211fe31c3c49687089f2b032c451501d9f0600d445280370066358401c8e491ab2356c6aa8d571c82407445a90071f223dd47ca8447114d3e567ca88a5116a3e447b288a5116a401c4548ff11ebd3d8e455847f0b513fc645a825d11653e5645288b5200e3e447ba8f650ede3e547f8833b1ec607741218fab070a3d3c80788ae9ec737e4458825d11653e563b788a5116a401c7b28fc11f223dd47ce88ab1f2a22cc7b18dc31b6a38fc2fe8f6d1c753e567ca8fc107d60fa41d7900b1c761104453501f84ba22ca7f0c6e711593cee405900e9bf3188c4038f5ca01717f48058df8a02b09744594e238c7e0eac33f83ed081e3bf27f9c70f125e1c326fcc61d1bf21c327afc8b110d61dbc7e086231ebe3e543838381070e38fc71d8ff30c12117c3dc88af1012403a7cacf951c460fa27afc5fd1bf238fc1c08704a03b40747af88a9006a00e46ac8d571c8240542f283891e7540567af88a9202a141445350159c823d7c454901d10ce355c6ac8039006a35846aa8f83114603342f48f3b070e229480a8f571fc216fc453501b915217941c1851d1f5d3fa645284df08fa10f424c50159152219c22a8d591ab639044588eff202a3e843108fe90f6e1f2c80d5015916222a443384551c8234fc2ad8deb1be63c4c80a501b9016403c45750159fd2188471d4f3b9152219c22a88a50aa6155479d851d0a3e3e846f58df3115605dc2e48f751eae22c43108fe8a03b3d7c80e8e411c921dc445485e50712405280ecf5f11523e0c01a88a51ac239246ac8d5b1aaa355c72088a3019a) (ReplayFast.packedGroup 6 0x425c5774ead94923b1275dcebb1d5a288275dca1d14693b5668a8ed49d73344c76a4ec39a2a3462765cd131a3146b68d68ad89ce746b456b5097a35a425c56d4ec79d8e2b028d6d1ad1ce63b2c7618eb91d762a228d6cec7158946ae7638ac29dab345c76a4fbd9a123ef27e5ccf91f9546a667b8fcaa19733d486551a799e6432a6f4cccf1bd142366668de8a12b332c84a4ea599923a92733cc6f1ccd3a9e6368ea69f2731ac7c9908d18ed3e4e7c98c82a34b304c8d1cbfd21632f9c843d08f17a53ade5d28eb69d7f2e8c75f4ec197423b02848cb9d1d91423e766908f21222e6c8438baaa12342445dc508fa11e2f1a747cb6b1d1d3b4e5b48ed29da32d9c768509396c63b3a766d1a11d9a424c5b090b116e1424e8498b7ea3432d2c8cfcb35233b2c7c8cdcb0923332bdc8cbcae11d6b2b3475ed08915753b1652f907aa113422c8448ec51d7a2a0452e8eb4a1134224556508b948e3aa650e8a309d5726c47554e69935e3aaa76aced51cd23aa46904e699cd234a276aced521163aa468f508b9cd2349a6f4cde919c6422c66c4de99bd233b284ad09519c2422c66b50959bd233aa752cea519be422c66a4ea59bd233a2733ce67211a31ea733cf93190d3a9e753908d18f13a9e7c98c849d0f3a1c8468c749d0f3e4c6404eb79d6e3a1c8438bb29d0f42445e04eb7a11e2f3a75fcebf1d6e421c5d84eb7a1222efa75fd08f17993b067608ebf210e2eba75fd09117793b068478bca9d933b24760908717593b068488bba9d93423c5e44e8f9d1e3b248588b789d93424c5c34ed39da63b248588b769d93424c5c24ed19da23b248588b749d93424c5c14ecf9d9e3b248588b729d93424c5c04ec79d8e3b2475c8a851d813b1e8448ab0a0f741ec7638ebf1d6e2a0a83dd089155d3aae755907b1d0e3a9c7338ea52129465622888a6a327098c458825b0f0a22ba8c8ccdb214a3372784c789088a14448984e519ca23c228c7c8a30ba610146fb84d2a0630b7c17090311161463672386490c3e17ea8c5c8ab01e639f2861c2312185409611888ad108a430a837c4df20dd46268c4824920494626396821ea0e322942719070a30f390c039806d00c53fde12a88b49fff023c09b8195020e05fa82ece4120b9388e3e287c71c463ffa7f4c3af1fd1396e72d8ff69f77391c7dd4f37849a3cda7f3ce5b1fcd3fae09d8fea9d373a6c4524e8b832a3a2a74ace4f1d29461612e88b4a307296c20b8a589d270f242858e92a303229c2a2892b0a8545fe2f68e5b101a1dcc4474f8f9f1e3e527eacfd511453c863c78f209f533ea4455517d8ab622a28bdc557115145e62a088a6a2ef14fc45351758a8a229a8b9c559115145c62aa88a8a2df39442fa516d893a22928b5c203115945a672385fa9cab395440e51678f4a22ba8b2c7b91161458e3e088b0a2c31eec4584e579cae21d28afce4f0c7545763db88b0a2b71efc45851599cb20ba28abc5a5115545562d088aaa2a7392c1d151518dca22b28a7c6e111593c3e3b28f0ea29b1b8c456514b9c920d4a8a4ce530ef9451e10388aca28b393423d51439c86018a8a0ce41006144fe13d88b0a27b3954160513b8242229289cc11d114944de08c88a4a26b047c4525133852e22ca898ce45087544be0ae88a8a25b057c454512b82b622a2894c1611151449e3d388aea24b1ea4457512389322292890c4931149447e24d88a4a23b1254452511b8f5622ba88cce59110d445e41b88b4a22b20ec45a51139cb6223a888c8331169443e2d388aaa21b14f4453510b8f4222ba884c83d1169441e41c88b4a20b20d445a5103818a228a880c0c3114543fe0bd88aaa1fb05f445550fb82f222aa87cc407114543de7218362a1eb102c45150f38802228a878c409114543be20188a2a1db16a445550eb880a228a874c5a3115539d62cf88aa9ce3396c17650999c8a144c09d843b08b622a2864c043064e229275cceb92192298c7408a5914b6299420b88a3148a29245199099143239bc50d50c9a19239c45228a431cea39c452190c921d2426451a8a1d1d5641ec7438ea71cce425475289af11a626c273aca2f146639d484c50e9943201ec50d50e7832a05fa872cc451ab2311a871c8ab0b4225142d250e18236229286fc1c5039638e286ec08d011238e286dc5b306ea0fba78ac6231e2943664418218a1af228c0d0804d0185435656e84e715bd3d4e7a988aea1a7096471c50d19cb60bb2867c0c911454336720864106720c4a74ec4df1d39425684a89c29ce339c45264fcb9f963402865cfcb19fd43267388a4e9d0f3a1c4f7507ba0f627fa863c8ad0c1a1d5436f50c5914e15942a050c3915a08d430686e6a1832fe40f38bfaa17f2cc42b48b32a17b093445950bb914e158c2238544a173311438d8c46a16f01b43b188a2a16b13bc09a8e3f2167393c71e50b196de426c5b650af967e2d045988b33164a23fc58e50ad97f21a945fd50ab8aa622a2854c21911c6088a853c5dd0b3d429640482b91161428e13088b2a0db3bf48368e3ea143210c42088c0a13f1c5c38988c0a13b089c11e82229e4722a41c48f22a13717844558199033e22a42f588a29cfb22ac0c28fb49d6722ac0c281771cf705140a18e389cff090c12288a31cd70e242004e7988c2134273bc20b0e3622b2741c255115d3abe72083129d63)))) (q (q (ReplayFast.packedGroup 6 0x1a1298dc77f222d4c661c4855ea11701b48454e9b914a137c2238e9b123e45b2955c8ab03264aaa98bcdc71ba243ba98ac4df1c7d4c4e38292a70e1e372471f531190ce0e24382530f997e33047e78ca519554c366e58dc321dd4c2e16a9158a61330e4625507b914e45dc49b91789e9f22a477e90671e9d3a0677e86989d773aec740907aa57f061495f88a6a60f2f645f6530595ba13dc56f5303996e1fac65c530195ba04c456f52ff9dde3fc478b861b06fe38fa97ec3851c754bee2dd909ea5f3115c8ad8df109b14bde38c837f0e154bd664c8caaa58f39e423092c6a5e72b742778adea5e32c1c58752ef9152115426c8def1ff94bb6454845522fa37bc26c52eb83363d42974d1731bca42aa973cfe11b9e402a972c60122d14b8e0e481c31c714b8609b81391c714b7e34989570d294b761988692a5b722ac0c280e71ea14b664928f28a57b229c2b192bca5af308c61452d595ba13a456f52d3972e3f945cc52d1972e183c5cc52cf8e1e372438252cd8312060c45f52cb887a44c2964c86707123c8c6f29172a58f369426c52b78ac24ada962ce3f20da181c48f8682a5870cec45152c188961f2c88552399152158c91c52bf889a229295ec8a703160614830844711494aee8988e3aa57337b483052b78ace230295acc2d256730f462752b1989e3172957c24311454ab6455819b255704047a552a980a24812953c6170e1e382c34c52a1a5423bbc38552a5832a3d9a951cefd1c7e185c34c52a1925e0e0493b529f8462086a94ec6090d0136ae88e8dab223d4a6e49b903ea533327494bccaf197d4a5612190a8a52739dc71e5291a3ba42547de91a71d963fe475c4f85915606147c24feb827622a4933892f1fd54a3e2b28e3ea51b0654451528b843e241410d528988fa120471d5287961e2c92942c67f12a21a02941c36d21ed4a0619d8df8a4ff228c1c4870b1e4a3de487c527d86e61ba293dc447221949e62b2838122e549d6451876d24e949de7778e3f0c2e1c3a93ac8a307120cec8795273863e19fc9268db1124e0fc2938c36921ed49be0428231043d49b67b68ded223549ae4558f4b11ee43fa934c3151d5d499e45484550ac645f2932d0f5125a43aa931c60d24c319f46d686849ff722b47788eef06e63fea92fc31f08220fc292ec8a3081e0dfc87c4feb82763fac454525b915a1834429900aa4b30c8c3f9867ca4af0e1487b52558ea60c8c929c3750b7e0faa7f5c4551fd549464548461071221ac855524f9146023c0ca9100a077215c81d88aca49b36c46d683ec9b9b44346e69060a497103c1b783eea49322bc907921ea427484c4545247915a214c86352458b623d8a921c07f010638e2920c5b1245616aa91fd0a5226548f685282bf0d1d48ee0a0813f23e948e622c917ca46f16c491ac47f0b5544ee8529132a273229489c88f1227548ce85282b50d1d47be77e856f23dd48c618c8eaea45f12342458e3aa45b03bc71c5017a02e22c282ac68f0d2637fc82a522b890e121471d522986363aba913c8ad06da214c8f452259b8e374487c5223915e214c3069166a3d322b430691e8a44338fc77e86190d31487e457911b224a18242258e3ea43b44947048f6ca437112c8bb52198f021e0c71d52178c0645a26eac8ad06e645e46ea914ca42b040407588a50b6240f4876521386fa15947fe894122e5481e3c09206a42302148ff520f8f921f2c71f520da326093412e88af2417211c88252098c064632903c6052319434e12b90d2a40b00ec04180e92281480e0a0813f1c7144de89b88f521c14806094812d1c7947fe0c9818501ce05fa81dd03b05ae22ba8fec29f115d47ee01e8105228147e61dd90f6a3ef08ec3aa88aca3eb07340e78e38a3e71e1c3c48e3aa3e3141445351ef9f1215ac77e51ed8f0e47ae30e9168a3d322b43a1900a9e2309344594e598e8e39642e08f10a3cf325c65651e5992e32a2743cc8b18d23a1a8f1cc4918b1468e8d18c3aa3c3309461d51df984a30da7e5cbff18293aa65ea8be8a1232f545f75093a12642427b5cb371699466659b8b52a343465c5904ecf96162c82766cb0b164d3ad675a8af8a113422456a4ec9957a2b528cfd089159d469655e8acea347468c8d28c26a34742c48d18c16a163421c8588c00a10f423c8438beaa11f423c8cf8ec91d9a2e7a847d08f17ad467e8cf8ecf23422d928cfd19d233e2d3a8ced19b233a2ce28cdd19723362c8a8cbd19723322c328cbceb5232e2bea75acebd1d6a2b9275ed0891d7a2b42744ce431a863b5c74450899d8a422455f4f2b9a7e34f4720804f1e5600c2729c74f1ca63daa845ce4300fa019c09c8062a16b13a409990b49e8f122c3c18e4508ba11147a34f718d9a0da47218515070a3dc2808ce450f1214848084ead8b8239643a887f910a2221a75dcebb1d5941ee75d8a4920f6422c5304ec59d763b147548a4a9bd337a47e5508da11a3f2a8d4cde92351477684691a8a3b732cc66251d9996a330a8ebccb3198547566488ca2a3a7324465051d198c2399a8e7cc4318a947366208c54a397310c62951c99882314a8e3cc1d1865471660f8c30a3872fd460551c197ee302a8dfcbf7181946f675b8be09d1f2d6474751bb96b63a3a8dccb2f168546de5968b42a36b2cbc5a251b396022c5a8d8cb031631425e84b8af0a35f) (ReplayFast.packedGroup 6 0x3b40788e38a88f3b949415445928e4132a21cc1103de303aa20c8a9163642fc79fcb2516754e2e452832327154a669e392989e933d2479f88bea87f22bc2248f6ca87b137c22a84d8a4ff22a49a492e924fd3eb67d688a8a8771b143648e3aa8731b241c390f6a86f22bc4239392a86b042469e81c1007a50b2857cb41215e2c6c5925433a1fa23847a5543191621dfc907915a9fdf3fbc45150198b7e4062a17c08b228150b671c902b228150ae19c942989020c5c7575427850222faa12c481219940663a4832307d94176240905ca0bf32dc65c905f2031508e59893af166546568ca844f1149508603980751c714ff613e828b116238f43ed93fca83f313c65f8c5d195e3a9ca0ed3c71939506e2da87f12231506614187cd1161505e1e583c91c754d369a68fc8a207440446f9102a82b401438254138ebe1c12a08c867107d503e85282b51162218c8b154059b0e360ca0288aaa807500c457540d9162458c49f9160a81722bc422877f280550262d9837507d5501e9b08e491c7950162d8922b22a9500e8b389392235500628c8865107d4ffe424910ca7fb392471f53fb8c4245a29fcc847107d4fde3af8df8a7eb191490b53f3915614342d890e2a7e3201c7515353915e38ec8f99352a7df426c8be53eba7d6229a9f6c77f10c620fa9f3c77f27cd44d6452919522694fae2869080a32b03848ca88aea7d30f2c7a053e790c63e6441f53e5a15a300a9f1c23103de4a2a9f0c68524c2382c71f4f7b9ef642029efc3bd24ad4de69bc813d11514f764329110a7b722ac0429320a7b32b7456f8133026a38f281bc40f206d4f5e19d90eaa7ab229414f88af089a1fdc88e53d38bba48da9e8c25511693ec645a88651f614f3e76d929ea79b0efc24383372451423e8f99216a3571d3c3ab88c09d0f200435092dea67f22b499f914ea3a322ac1db888321c54a461d490eca3234644948508da32242329b9d37323a14b4e96993731d0d3a968c88ea49f274dcc7c94e699cd246aa849d2d121253aae73492d11d56423c5f74ec1a5a23b028cece691d5646745a94ebfa5a23afa8ded2d1237939ce7348e729d8f39a476350899d5639a484451ad9cd246b2843ce6925a23aac84351a19cd23aac8d0519b9cd23aac8cd50b19d5639a496890b11829467e7558e69233d4f2e7558e69233a2d3275ace691d563ad275ece691d563af2762ce691d563b1275dce691d563aea8cbce691d56465c59351b3a35e46ca8d8d1af2361468e73492d11d56468a8eed19123b937a68c88de8a35346448d45095a32242528ead2d323a9474e96991d29d4f4dcc7534e67a6e6318c73353c9a5a632329e3d2d3191d4f161d783b31c754f0e3ab91189fcb183c7f288aca7830b8c1598247034639c29dfc0fb01fe38e2853d0a711554ef645588b31f6a024c04a90d2a777093445853b9a07a229407988b2a74f22b471d93a70c02402a9dbc107021238e29dac50d11561414454819321f94ece8578b05161d4ec64518d93065e40e29d1c8a520e20c7427193a2a75f15f42bc8e3ea75b229c27f85651d614eae4588e3f241e18647ef52e58c3e4b929d4d14f12a245329d3c6c10d8638ea9d2c8652637211498d53a3927240fa9d0c33b100e1a3a9cfc1bb037e38e29cec8b50a32219c888539b87021c229ccc8a910ca11848be539794b6105c52c539594320eb450d5017a41e1dfc80b53938efe483c8925391915604040c990fca71f32fc6608f2f194e32aa9c6c60b1c7d4e2e2df911ca71332dc9b08cb8a70f3aac7348ebd21aa3dba9c2c2a701e64e0e4889132a703192c9bfc75f0e8142ae8608bed17a22f628b8d171128e42aa9bec8b1202e188c7fa880322b94dee31e86411c754de628388a6a6ef1f3414288b0a12f16c44535371915e21143028f6ca6eb1dbc3af8f58a35f39a48d7937515963a349b89096a6eb39cc84b4e8da6022ada969c8b323263222734ca7d1cd229f453f92d31d1a229a969c0e1114939a6457919514fd46468c888b29d573aac1928e68a5a34b4496988aca6e7319c3ac8c64a6e33b1c8d652db915601dc0cd92daa6df01dc078934ea6db0f0419a9228a6d7435455c536983164afc8865367810a4a7a9b2c0f126954d8e0248d6122814d863f587e91c7d3e1645580771f094d7e1e083351d5d4d762fe861522d1380e701915aa6b701343b388a2a6b322bc30486851c1a442a9abc23104494d56457844b26a7180c7b65351877a0f0471d5279a4f222a29a7c04f2695381e7038dfd0e1d4d367058dff0e1d4d2e01d91409b3b36746cd90f2a69343e46d190f2a68f22bc71f921f0c12383434251479d0a0dd48a35345915e229c22591771be6459a92fc411063e497c9a1c92707d94d06209841511814cfe4948fe0a4374cdc493921aa67b228c71f833120714cee6b0804722814ce645788a71b223654225921f1be6418290dc8a70ac6486a99bc8a70ac6112c83053358c461f0a789c7f51e254cce45287f3089a3dd2789cf13115d4cc62de85c51f114cbe33f8e050cf94cb6192832322824cae07888a4a65322ac2e385bf1ea2039c4524deba21a37ac8bc527b914e16fc93d5327807e4502992c8a307123e92701ce0322b94c8e20d841911814c86455818501e63d4294ecefd253a38fa98fc4df08aa3a7a962cefd25894c7677e8e3f0c12)) (q (ReplayFast.packedGroup 6 0x55ce7688b3b16a155c68a58e3eaadb55b4888556f915a0dd4ab74ed1a35a3b42849d1ad21253b4e8d68ed2a37746b48dd4e8fa35a3a3a843d1ad210d42c68d690b0aadf22b4424900aaadb252c884556b87561d243a05569867a01449ad8692a923229c1ba9490aacf22ac0c98f4aaacb02340269140a4eb023ca5f9274aac70b448ac556188b63c22aafc24d116555763a9832307d5556e3b68f14aab322d442486b5222d4a660e391c5857e403a83bcbd917e641dc8df8c1b238a30b48e48c3d26e6313c8eb94892532464278fc8b50d7a3c7aaabc8b511061b1c8885555875216cc2d552f1967e42bc85f92f0a7df3d447eb93eea6ef50649bb8e3ca327464c4595553866a544aa3ac33328e94ebe9d788a6a5db22ac9c888e125554bbe45492ef125e4bb2aa8cadd09fa2b7aaa7c33b0bba378aaa6cbf90d5a2feaaa5cb3d160a3b3aaa4cf13053e442aa03d377280d51766d5945d223d49d693a85e51145551e32583390d1d5516458915d12d24592aa1c5e508c2157aaa0ccb719721f749fe553f908a4fb2a9ec25d116554ee8b6891f223d46568ca88a6aa73229c1b6851522194bde97b9276aa6f16bc2dc88c0aa6b11747a655338666138c26a55319c9e38faa97c8830a1a4f4aa03d419280d54b677794d507023c5aa95c38521e554a6a5c909b21f9535e456871529ad549e6c28d8908fa110c22d9510a803220ca00546380d6518aa92c5110a2a38eaa91c4470ac6137c8a2552188be44c2a8fd28d24d5547645a86cf2221546e2108427200154664518243009e45040508e90a35b2d7ca5c8b5ca3ab47548d6951715a546b68d68aeaaa2f2b7456f88fb15954ff665b93fd1971545645388472219544e1d99230aa2347cc95d550f83d64a7aa86c8af089a183488589691ed9542e2ea85e529d622aaa84c0851eb1541e1c49348aa0b143412e88b4aa0720043558690aa03191c93454ffa21e1ccc87654fd81ee4d3aa7dc8af22ce254c89254f98a1e229aa7bc3bb077e38eaa7ac12f025622faa79c36b21ed53c638289610e0d53be39d8643043553b63b7876d043253ae04788a2a923229c42485bf0a225242a74cae721aa539e55c8ec9114a2b9c574930129cb2b2c8d254e3915602140c28fd791563f5c7a854e184864b8c7ac54d3836a534a952d2a51155537e45488650a0a48e4947917c9cf30cec73c54dd8bae0ea487c5173a136064c8b954db8d963c62a6cc6cf1db13efe38f8fbea9af182c99f54d59dde38fc30d870ea9a708b411154d18c0649629c6c6d71ed939e62f28e78a81722bc422920f2726502c224938ca99f097c130947ea99b228c3b69324a9970c5c1f954c991563ed447390fca36b213472b51b9a37246d45988b3316522c7447f8b1aa98f22bc4238f6ca98b1d0c35e87409d6f229c4238dcc9b970fb46e583ea9d83228c52193951d754f1e4578ff5118221348b34e679cce4f1a8e9ce6723a53b467688ec09ce739cc57551d5a35a2bb29e3d3c723a94b469e38c9e9d7f3afc9688eb717c5530e75f8bdea9833afc5ee4ea798be3a9aa3fc09328fd52fe73783ad114552f643782e5115152ee73783c7114552e62e388a6a96f39bc1e288a2a8f73644a3d54479b12511a847cd8b211d405e80b88b0a7274e4c45752f9a5f222c27f5d3791fd537566ea88a6a7bf1ac41b693dea92f1d4ca4b548d84ca5232a08c6b5282152d63c6861b1f754f5615393d4a52322ac2ee9290a6db12049b654b3830a062c95f911ea76336449d8534f80ea4d3a972c63d25c94e169c288b2a96306140c592bf22394e969d288b4a437486c45352c9a59222a2994c5b326514cae2d988ab0b8e16fc9958f50a95f0ea42e7841321d5491692288aaa3db1b2c8f651f98a160db48fc52098f0248228fdc1c123f53a2669e8e88a8d30134a34505d866a4172a13c6c927bd509618d9424a0af32dc65c9057284d4ff614693fca86750cc45553a9a75222b29b2c08126c9481e35d9206a08f411c41190449ccb4de4732858f1e953b267348ec8a95b228c03590cea957426c0ca9171a2e222a2a54c1951151529e4319108a94b1dbc3b6875f1146023c10f54a39092441aa50c867220d527e12f82611c7152762869104a937021c8a154998302409aa4bc3752925525618f8682a927183442986e8a9231104886531b916a1ad4431931aa91b22d48c9825f2919523e45383750b7e4202a46c8b12917218c780548998ba3a9aa3dd47b115d521e07f948580a24502a41d09b1e95520635a88670e1551fe04a8e38a8fb1ad445a547ba41e112c8b35479888a44c2a3bce031c7d51d627184d6a8e736bc6d184daa8e3426c93552cb88a64b2aa08c8490a0a5042a22c8a7288a4432a37c243044951b60499142a8d7021c0458e389f2b228c86788d51f294dce9b991d2a8d301d4074934aa8cf3cbc45854659d7a3ad47b793011595516ea2d90b91159518e45190cf11ae3e027c9cc4b27934f2462d8f92a8c31f8c65c545f87de246c1f8531589c64c52a2ecdf11c7d516e622820f188d516652d8a5901aa4e5c451538fa71e4252958d2b11d4d515e7e7900111614b4e5fc890917f5478e8f192d2a037191c80d54558ece514e19d8692a8a3228c3b390f2a89f45cc49e917aa07740ec453544d8a060e1c938544b91460654867543987620da42819438a893) (q (ReplayFast.packedGroup 6 0x138c18e903eac3746144585619876e0eac95288a2ac1b2b2cb064da99b520fbab0bc8a706ea398a72ec37510a63972b0ac3b3278a3b948f556138eb21d1410d54f3870e53cab06d19f2c19577e1d483b72bbd47ae30291eaabd70dd4af556119ba238fab07cdc11c7954fe35a953eac1b3dbc9b59394ac17497471f56098c1a402a9c9c8af1b2236542259392a2d3181430f9168ac0f13a42778e3eac0b18148f656039146177499e5601a06e4ec419790f5925a43d2affcb31167557f681b83eeabf7368c6d784d4abf31d4c9d350e1a8be0fc419290e0abd357a471f55e38a2214549d355f7abee22aa6b0cd612bc557de0c0818f21f93aae6d183e89f971f4c3ec88c0a3230ed418c83eaa9db1d7ca765231866e48c2a32c6a71c7d53c6311876d071221aca7851a7a34e3fe2adfc0df28fd37f66fe95bea72b37f49ca9464a70f37f49ca9386a6cf4d9c8c85443a8863f2a8d6cdfd272a46b4755519da72a37f48ce51c7a886471a801d443200542269ca9088a3434e546fe91a0a3374e546fe919aa33f4e548cf53cba72a37f49e54eb5a72a37f475a4ebda72a3af275dd3951d753dbe6fe8f6ea32f37f49ca9196a36737f48d951af9bfa46bc5808b18a347510c6fe9395235a468a7ded3671f793fe69b38ff8abeb510c60c55f39bfa2bfaaf8cdfd15f957bea218c1aabdb0c941f555eb8ea6496aaf4c6192442248c34a55e79146175c81b8fab9f5643e2af2d3c528993c1e3119162a0a341447838f88abc701148a055e1875240dc1fa55df9146090c10c55dd843623a411155db8486023c10c55d99162115c6f9957cabaf22c422b87cb2af957569bc813b21c54a3e2b1928e9e5700fc79555d3807e5592ae8d0dd04314cf645183a90eda497499e50b1a9723f5a843cdfd28864e548438fcb25a642c2908d2e124214d869bb8e4b26c1377eac79244ab7b211c4535077888a531a82ac33b20424152accc32924d136f67679199a3323b428d8c8a30ece4f5aac3c60d2b0d53a645a86bd29454b4e9698be4a6cf4d9c4588d0310da34129b3cd03297a3412a21cc0f2886303c35c8c10a88722b40f78c10a15f2cac8574f61914e1a743518efd2b170dbcacbd33f22130fbc48e83f2a55f52dc1d492af1eb14ae66f992b89b8315a40b388a8a9d714cc86d83eb1b523e3299fd10d1f1a45e28a6c8ad0d621d148a64dfd95e64de457a53b391522c7459493b2ab230214119821aab8b5714ac888b4ab8b571445686b51bfa383cae2933eab571dbcad555c591665714ac888b4ab8b5714a758dc12b2252fc88486cb2b2e48bc7d983192199565e458861b2b8a365c6c9940d241e22bc45580950126434aa75c94f105a22acad794eaab8b37f46ff95c51b8222c430d95971c1e562c367870f0ede3d62ac5d58b0a1a229aac5d3952b1622c430d8e0f2b8a37f46ff8dc12b2e08643b78f610a962c7438786b518463b64ac88cef17a2365c6c9940d241e325461a944318ae311c9bc8af31a0a400465288ab16924aac5659367145e3b1473491d515a62bfca7491b115fa2c548dc8b291d1e4ecc8de8b551da653046de8d852b32090c4518a43198e4e5c83b919f1da22d44a7c8f6f26d656f26decd931b79565e45886432b2e201c7518ddf1c763e648b455cf894e12c47014dc19c1e370445855cda83a32baae5c6490c9638eaae2d5c52b2222d2ae2d5c5114d572645787c9223548b607b922c9b83186c6e054299d523eee7b59092ab8b22c4ae295250c2a3eeaae2d5c50a1a1b1cac593792851571e455819528d649aaa14c3b5116622c44558e0f1b2e364c6cc95af0c36228ca0687091f6e065490790050ede1cc4457825704b251ac9359101114a0cf4a1455c58d8e5644884542b876a192ca1555c386721a52ae0c8af0f92500aadbc6190d2937fe6ff8e0d281956f69ca937915e6229c72795bd2b16229c762937915e622ccadb8f6f234a2b2cac888b50a1a567c73755bd948a56f44518ec52b164de48d28acb1166567c2869591116956f6ade8f6eab7f4e54aded0d5114a4f64a2c9464ab6f4e549bc8af321aa22948c195b714865192addcb3102ca2ccaad9c167160a2ccc5878f3eab7322ac0ca808f24d556de45295b72b7256cc28688a6ab67562c9bc88ab032a56caadcd591116956de45888af0f92186ca0655b5832a03cc0c2807702fd383e7008e0f281956ce93580870116434aad8d379129e4bb2ad7c8b10c3650347078ff0ab5b090cad5c079043956a612180790441569e7899132ab4b095445955a39c7650ec8b455a18e921d64111559f9156023c9554e6fa72a228c52193971d793b1676293959432286c9ca8e6f114553e65888b252a9537f66fe8e0928195646ac888b2a6f34de4a7c88aaab2b0cec3b6869aab235644aca559da9822fc2acdc8ad0ea60dd48275599a6f63f22acbc1c7100e190c19c92deab2b365c4588d93281a483c12a88ae9b7708c403c821e9b8337046dd8708ab272d242ca8b46ab23186c458558f8a12142c71d558dab0a22ca762cec51d764e5c522558b916222a423088071c05562612a88b2ab0f22b43a18fe0a6db191c9b6558581e6560e1539132ab033bbc37986fb269155fe327865307d555f67ef895b22b555ee11e822b0439494645485e524a155e619c83b5246155de45585b321c555d6455850d21c5) (ReplayFast.packedGroup 6 0x486430293faae1313fc9478546aa5b22c443585d508c254b4aa292c70c4248bab83c4611c053ae6049809520513c1e45888631e0d3b2e7658eb8ae0b22c423091c6ae0722c44548461238d4746455850d0b664742b80c8ab09fe175487656ff8c365512b7ec36b201557fe45188b12bae1d8cabe960124ba483ab3fd67f2bfd5beeafd8e3ea4cf3ff44979266adf35104b2d56f78ea60c64a04539b92ae4e6a72ec8a70a1216cc72e56f58b664a42b48c18501ce5a42b79cebb23495bc65f896ef980e57cab76cc3523bd5bae0f596e9845a5772b73c06d22855b969079334adc7228c19d85e529995b865e895b2a38f22c443586232a89552e61f8c4eab674244856966ca2a324ac8a8567f963a22a4b3f95b32a9553ce1d794f2acdf59bc56e5449a89243eaa03ccb7280e32e2b03cadd2c0e2b7a75fc44b2289546604181c92a3148c632083a72461549e6c6851b2a4d50d66a08d3f286946ee8dd8ebe9d1f3a3c75f51bda37646f2761ce8f23793ef67de8ec29d973ef476555efabde471a849d5ef185d57ceaf78c2c9ce739ccaf951d5a3aa57ca769cb571da557c657495f0ac5f3b7cb17569580ee5a52a75c52f29d54d6e86988b2ad4f5a9c45a55dfa96e577ab0cd029116959d6b3a88aaac13582445650a7a14e22aaa54c50d295145a63c09168a0a34144452564bac9622b28f5c6b323d552eea5d9618a55f0edc95755b5827656d2abcc6472af15616ac288b2aaa71234aa94d5f84ba22ca798c2a71e260a847988fc0aa5f0f0ca975299a53222caa6ed4dd114551ee6ca947aa88f360ca23508f9b0e423a9dad379276951e63c19478abd757ac456557daafa22c26aecd5d0ede357c9ad8f58a59711f496553cd8c824f32a57d4af11453cae0788f2aad575aac84952478462491ab6fc8a30eda0cecaca954f20423bf2b6ec1eb1b755b6e4548517070e17547d65695830a5a52b6cc32f21d549a61959268adaf0c7c77756d583d608c494556d3a9c205040f594e1251601b410091429f973f2c65c56d18ea6502418c958eaba706fcae953cba796424aae9c0e92ba55956b2a8cb6ad9f1f4c65c56cd85b253d2b65cb472cb55a66454886b0baa5a62894c5d509fe16aa6b7d0851ade44a2b19c8692c6553e659d9198a56330fc9584eeb996e32e43ec8cb92002546c3e98eea9bab3754a7c56c9986a30e2b4eceef241e5a7471f56c79f6654fab00c8a31b265802768c1eb1d4146768ce8ed0ad8b483c8b156c39152117c280917aad830ec41da8e3aad7f367c71d56bd84623b6c94556bb88ba3c2287ac8a3206e43d481c56b98d460ccc34d56b7a39230f49b98c4f29125ad665288b1115e324c7979296ad67575cb58ceef292d5abe7b78eccac7b3654b1e56ad9156065409d926aad572c149e554d383d6534ab54c33509a15a9ea929558ad435a8445556a5882640dc20a84571eee55f2b51c33526495a8609d95b8ad3f0e147f7569d8c36182c8af569b915221ac1c485e52d3311848b852b5abde4ad4a445309a6123a9aa73d4e72be157d660295f4ad2f229c225910b1be645dab4ad44921cd3756b448b3aabc7229c76f95e31bd63752760cec11d8a4b6c51755b39ede393cad993d8ad27296c06b8a589e57022c7955691833605fab47c6070d3a1a0ab2bc0d92cad5a3642488b4ad174d048845689a17e2c727b5cf6b212541d665b8cb920020a341459074ac1f2cc459981652c1d5a1e5178ab9114a228c521939727295a1645887c90c32458ab41c1a122014eae6cc8d931b2e4eaab3fcb1d1676552cb3f9422ad032cc4599942302ce05948595465a5a232ba6fec18102fd3dae7fc8f6aa8f31404a3c5671945e2ae4b388f6f1c9e37f2aa6cbf917f65534a32567fa5e63dbab3ec7d1268136a66d483eaa7cb4f94afa567b9156021473e567997da59b2b3bcb551da54dde65b9377197159d627f85b322ad59ce57395f0ace328bc55c88a51ede4e5496a9078acdf42d456f566d980657d2b35c7c70f8a228c2ee833b21d64084b34ce99241d599e8d28f6eacab595465c541f980e4724af79373185a475c61e941ea8873dbc5884ff99ede3b3a865d0cb1ff150a6a149442accb2f6c5f656639d9e3eeab30cc392cbf300cafa8c28ac132114b045477a58e51dab2ed20f1fbd4d9e56e8adf27b2392cb03541fa83e4d9ab2dcb511da159667b78b111649595e06d88bea8ef4be4a3b5297a3ae507494b9366acab0a2c1468e3caca70c7c33f56519dde4a8c71f8efd12ae593e303915eac9b175498f564b8c1a21149735649996e4d8465c505189be1124891547988be51e28fdc04d00ea47ea757d4f71c760cdc757504ba0964142a80c32b2a01591e0ed934aa3f30e148fc50a78bba429c4a490e8ac8b4b1c90756439d52510ab20c60127f558fe28085031c7558f66c78eef06fe3f72b1dc7192751440e88188a2a93b22d4424949cac733d649d4563784aa22d283fc8a710a641fab1acb311b822ccab19c5df222552a645593790a0a52a47a55631a6f23d2ab17c8a70b7e49ec6eacdd51c7d58b60ca808f1e95573eae79314a263116c89852f78eda4bda7f8c61b1fe158ae702904eac5322ac04792acac4f22acac79576ac4b1834827539b8e324e6aa79c51729e5588e42e88c0ac4322c422b87dd2af9587e8029282a88b1134a22561d914a))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc30595c0aed3400c8e4576786d6517abb2c2331de651babb1d2430435447e2d8844d223d414e45784490f96414abb0d31509b95d7698a903eaebf464cbaf975d116a253c4319559114d5d7e458824d2eba22d4457894f291e22d2891c4e3224550fe16d9084a7c321247fd4d9d8c1a21146ce93e1063647cca1f4fa18e2e3e827f8ceef1fe238fabaec255115e097445888a72303214ca864def914e111c88f8def23015c562239714aeb70dd483f57598fe611347a94f1f916a14344418f1eaa1b22bc3f9950caeaf22d4286975590925cca824c863209143be878893321dd3f063a983231f8145562db9154aea722bc3f984430f123d4aa50c8b50a3252828aad3c522a95d460d08eec9f431c4c77783211f41528e45a850d29455d3e2db83a91f5154fe286953ea2a33fec7779150ae9b13fc2eb90ecae730414b9c574b89ea427aba4ccc721293e867d0903ea8c3518465b5295838e4a52ba3c3850e095d167898f6cae8750fcb8656698f8a1f1cb34558381d6560a95ad6b529824ad2ba0c0e321095cfe5878f3f2cb55cf676490d52ce539ae2eb8e6aae773bfc9fd54639146033ca3156cfad9e32daae8c2432ba15ce607e8e38ae6314342d89730ae6f229cb7b8e5d1dc95c4e5828b0f2e26229ab9ac78d25c95cce883896d22095cc68aa8933221d5cbe1db9154ae5b2cec769572ba2c625047ef56f1a9825bc295acbf125695c266c8844b2e115bde1d996f69c433b1471057298b9645f2b93c31f07d953a645a888329d1429685288b29d2722ac0c2967b010a4de49f7559b92c2566ab87cc072bdd4d667dd90bf114d468645391a1217e3eeaae4ca2f1d89388676496729b3b183433e571191665c44458880b1152367423091c704aa22ba6cecd9d0d6a22d26fbd2d525e657a2b21cbe5215a590a70ac2332bb9542e84d950b24d55c4648888b2a1632c3ca204d9d9b3a22cc85897109bb322c4246922f1dfe3762b88c8a9114e22c4435919328a15806b008e3e9b3b244445956e99db65ba276ac519222d514645a85052ab14b0e9619450aadf1d4cab74fbd9f7a3b52ad5c70b12ae1c229afd71704aa22bab48ce7b2d215b4e45585b3076e5c02858d71704aa22bab90d721114d54b677e952cad670ce477f4de39152175427f9266ad5b18f43209702ae2f5c5c45996ad122222c412a829104ce09948c9860d214a2294453885328f6378c852919305220a4c48888b12d5a229c94096b304ca099c48888b12502229c92196d52bd55ace3a996b32bd60dd4208831f24be0fa4a5f92af2161378e45196a121ba378cb6995ea9bc7229c7a388531bc6543cb1d935f2b564dec32a836d24b55ab648890a52e0a22a26f1c8a7292e1c5430688530ea649f494088a32d4239746f1850b26f65ab46ce4de3914e16cc72e837510a61d4c6f5910d22f24d7ca7583af26f536769e296d0a5031db494056a990a658ea9d0c6230eda4e82b44d1992d124672ad5c60d10a63d1c9608efd26be5a749bd833323f20db46fc88a3218e56aa9afcefd25be0cccb4e552b8bba122c91794f72a555c2e2d98eb0a4130ce4a8955e99dfa57a2b1dc3732c755c3697393e11fc13a066c89600ae2f22ccb8b88a7214a0afc30682b71162214c8c9825528f618fc3a1875f0c4649f47404ea798963a9ab48c0772d213ace3f687c522355c5e45990a5114a5c5c759970d114e538c90488a72e1a229445997171d66538c85289072e1608c40f5946f114617741e188b11e8e214c3a1860d24fa1d8c8fc901b2d5a1d049178e3b1106220443d950126be0cd4b549637241e36746f190eb1dd25c44b4e8e3f1c2a37dc71094930cda19c4ae4935911821ecc29991b4ae1722cc453970d114a5c5c75987431162538c7a392272036214c85296ad2e1648bc71d95011ff6464caeb52099162482442987430c1a5c3c3af836d1d2637e437483332e2151be03c946ead531774b5454e3915603cca7154c58ede5312b92d4c317e14ad660392b4a69f313475357238282461aa96c3330d295c3645982b5114a5c5c759970d214a1d7c31f860d0e86229c429927d2e3e5414b90c3750b6637aab86c8ab01e6538a759c8b3214a229c759970d1152229c75984ff0baa214c30688b3214a0ad4b90570d915222c427f85d52e1a499cb6d952cae4318fc3a1875f2e42499e45484550ac6499a759c8a72e2e22cc85288a51d6622ac079967b27b6426c429860d214a0ad4b914eb391623acc45580f32cf605140a191f527b6426c429860d269e5c8a759d69b11454d3e45580f3269e01dc1328eb2ae4718fc3a1875f1fd65c86b8f927d8e3249f2b8fcefd25460ccc96f54099e8e38ea95dd22f25753ff64978ffcae2f1d0c45990a52e2e0edc4538853292e5bdca04831f2e3e1d0c1db9409063e16cc1ba95050e2a565ab8fc8b1292e5accb888e9324314fd690c93f51c755c7686e946eae373c4c15382a122363db46f693e0ae330dc438c86e8ad5b1e04b20571191623bbc37c86fb2e215ade80195f32d6d5c5e4598911114e22cc3a190a52e2e22cc45290a52d595c5e45183ab24be464cb5957039c7648642228f6cad5b099c13288ab28d65ab4b81571589fe4a3c8c0570f8c461d7c7a3970eae273b346ea571188ae5512b87d5471c755c3645888a92d3221ac23087012a895c2e1e583c9282e) (ReplayFast.packedGroup 6 0x4a3488057bda00a5ef2c19d4b90b663ed26e1c8451b8539ce7398add23aa3b1c55c8ab711f22b7a836d26120d93e867d088a4af0f5e1c458575d8ca2181c329975cad5b5ab44575689ad12229abb2c1b52ec945468a888acae075c0c457519d9d6a46728cbc2430ede188c7ae57e7afce22aa75aceb5232d5e9e6a097a6aedb3614bb6577fae725dfab25ceb52c9537be6f788a4a2ab4554455552d9b2254b2b84cd992e115cee6c5973aaa5754ac4515697ad2e22ba9f5c63f0c860862c06c75f3019425e84b93ea9c17382c457579d85425e72bbece2f2ef93fb67f688b0a42f1e0490b57cd8f025f32bb7d76f116560c613388b2ae635cc4455572fae5e22aa735ce6b11455d3eba788aaa413123490456f5adea22aaac1d58311653ace75988aea5834b04457563bac7622b2ab7d56f11595aa6b5488acb05f095c4595633900a58cab20c6b32c81441645a911512ca4412a27d44f115139d673a88aaa013402445a57db83e65f6a7fec8a91ffa45f2bbad09b2ee943be87788a2a553072495457358d825cd2a7ec1cb29f953ce35b94f2a3f31adc8fc51898eb24622949d29318895cf6b9e94e69a9f22ac09d95f6a94f529c45a56eb837a5baa6adcd871b1a22d44318d5a9a9335346a493d89aa7354c6a793d8b05b408498b85810b2245e2870c3ef29724382c15c8ab25c24aaa85ec807217a22c2c14c8a7115e112ca929827a3e64ae4a7d5825aaf238ec2298f08b047483c71f861b28195dde1b29776a26f44dc4525821915e1dfc42392489cab1ffc72a581fa3264412c0ed1932209606e3bf94a69c0f381c71f56679c9a4392b06d60d2ccd4d269a48e3eae675ccc45a581990c61c3a729c71d0eba394ac0bc8a7115e4d1c2228eb6a577114c21f92ba9ec342847b05815a3ea543aad4c1c72b51604e295852922116046493950cb01f1a8c8a556bf9b2e601a6eecddd2d7d60363b7876d205a087ac05cfe522d54a4e623945b2525602630b8f5cb00f228c81b8e3f06fe43c2820c8a3066a0efc820580581d62292c01c50d108e4452bd8cd852f6211743cc9334b00302b405257ff914e211c90d57fda77e0434bd357e9afd2229abfdd2e121cd5fe6452844127155fde7318f98afeb093445757f3838e576abf8c8ad0462019c8b557efa4be38fabf6c91d0d015fae1c08706afd30dbc86257e7832a4b847a54e75a1d2252473a55a9846256a2a50d4a111695f96457844d108e4872bf1c8b511061b1ca50d4a112d64e72bf0c50d2fbf211c88b57dd914e1434453844d0b623adabedc0672e455f663af88630c461b1c9674ed5916a219476a53eb9d0a4faa705c44d108e44929dfce39277e01440934e019c02382c34857d781d644cabeac8ab075255dabe9d67321aa539abe8c0f3091e22aab33cacb114a2adc86a9666af9f1c8439488c0af9b180c9fd57cb810a5b52be4d36d1e4238eabe3c74924bd5f169bc813b1e0156564039594af8722d428288651e015f0685c8c22af7f22c440395449b3b188c4318eef0e1d592e8cb965aab0f22b43a188af108a1fccac3964b1b393fce3af8ff2af7b1d7c7e15415a82a3e028c6cc4d27914fe628693f8a7ff4ffc45357b9af72229a7bccda91ef1531e22694c69e833bfc71d8f4123195eee9318e3eaf7314342d89080af6b211cbda57b78a1a38ec8f9844525755ed636393ecaf672ae484357b188ba4aeabd7cdcd257238fabd6c8a710a654e48f957aba97206141f557a9915640ac935814528915e9e9df9484a5e32c3c9d98b2b25e15126455818528915c1645888072e09511645385bf28895e961ba874507dd5e8ea5f8218af430dd43a986e89ad31dbc3b1821e9acf359c6b482189bab1d4c79851979d8a39a456996731622465c6ea88a6af3f098412f9242af3b3c4c7a9579b84ae22cabccc8a508fe3a6abcbc3230fe6127a7a1c23128dd496e28590f6a30f05048c388a71d0a019c92d50258c1a47b435a88b30d06368418a8f030592099c16590290ede1db49218e431146087c71d96dd204a402c37a909f1d0a461c454845f0b963d0a964c8a90bae4b22bcace8500ce4ea26e1c7190d6a4c6c4318623259e1c243b796dd1b855c663a99718a02f173c7d44dc39b8637249d45787915e36443e59787202d5e4e451920f2cd20cc48755791916603ac158978f853644cabc6d37b23d541b67b6911b1bda41b2bc5d34107d95e2612f88b2a92b1a8ca4a57879bc2459ab44d19b2d114f2e58e93ca9f973f2c65b57858eda0dfc3885683914601b4b415783a326095488b5781848e08fca7a577f9c7247d4ab24fe98ea63fa2bbec56d23dd5dee12688b2ac872f44b2157799042207c8b1577786f643da913c8ad0d7e489a90bc61f242d4f669ec90d511495dd680283ff22014f7645a851927b939f69bc850d1cf9555e45a88632aad47c69bc956723e222a2bb9c8ab28fe4b84ab3530b85524c2aa4ec86506fa157aa86c8a7108e45da957c1c7255d46068c088aeaebf5d7ca8688b5114e464c35a949caee31d4c19183e8aedf0404899556ba03655aaaaec36b2ab9412645a8eff2091543612a950caedb3bfca9050d184820b74868576b9e4a4a3ab97c5b72e5d4e3603a9140aa1b5d7c45788a70b62543445a93eb232622d428688af10a611343f9938d2209543645788a710a60974a8688b0ab83)) (q (ReplayFast.packedGroup 6 0x6f43018643242e3634147829104ba0ebc1d99219198e073c2c1859304ce3bcc8fa83a9114601b48a18e8517ca2f4462b8a45145e064c0bf8181030e229c3a98759079e4624611821f14b630d4123823f1f3233c48e7903b1276411416c9781117e44f433388070d31473e8568b0523663b1473491d5162646e484497d325e246f48e190031926229c6f5910d089a2ae49c397131da653045f88c072be630f48e793732d6a5224627911321c9512ea4a94d1289604ec079819302fe06040c388a72076214c423893b208a22b4a5e82dd05b2526c30f8603117e53d489e87952819512e6f5910d28960c94b6680652e6e22b2b66d1352402393c94793af2d9a44b26ebcf472789420e12a88aead9b0b74b66544b9f3e3e426bcc8a3047e087c6bc944aa93708fc113821ea27b449cbf687cd2279444e40396b8afeb5fd44578d67114e444c6b380f31b6a52dc09d91ff29760ea44518219047e091c1d99193032605fc0c08187114e1674bc888bf05b2526cb9b88ad059e41147a38f98a93757ac167904510c64fe2889c1f903d657aabfac2551acd4eb6453836f275941263518f029b6b359c12a8d67115222bc6da9704a7bb099c7794d67916a359c3c7878d2789359e6b383a91145359e6b388af27ba41247ff94b701e6064c0bf813923ea093415088b50b2616744318d5b0c4648fc8ae845d27894126a5b93dd114e359c45a85930b06161c2ce816b07520ecc1d7904910c648cc7cc88ad2a3a391495786232fea190c8fa91130c4639144318643042247d4036968329360cf47429083100e457434786951bae1dac785511380da526ca528e85100e444abfac8af054203cc126923f08ba4572889d1130d323c2c6eb97f51d4544f6352913ca7bb229c2cc85870b2622d42ce88a927ba219488a83b31f325486454845f2a4214d48be4d67916a1dfc2c9859d116a229c4239104a5bb1a8c96e52bf8eda3f227e2c59b0b1e4412897d005071244baa66cf4b2ace53326cdd3791b35533684d94cd1151531ea6388aea467218ca53894b222139f60f081dd22015bb69e496ed1899367e9bc9432a90322ac97092ecaaf355e4403948111561b1c3af88b30c96188c4318d9f02161a6c34786a30d3a071c73e9233201e3b8c45787cb100e4cd49678fc49cfb201c6cf875f0c96188c34d869d0d465f6471f52338c4648cc22b919327e147a6bef88ae9b370b2c8885381867237e2a40c3cb2902433444186c707964e0432586230ebe19a46cd88070d3540960e390c6a903361c6c1922ea453121c914539b87021c6443386b527365202bc3d7ed06de3bf26e1c09d145d461ea8d8fcaa8032294915911c9b6b09744594f159166560cbaf88a4af7f098445950c783d63d0a78dc33b100e3c6a7f3c8031fcd4f1e0de95829d6706840298126aab70da48844fe78ee63f9abf6d7ed0d0942de1b3837921ed60de09f814121bd5836762960ca70f4e1c9ca88a4a97b52f443688b0ad8f228c1d587631fdd5e5612a88af2326097445882670596099416492430d6a5e54b6388a3306e190c8fa8e43242e38ecba988a523163ecc85b887f10f2556c457860d108a3acc74280672c12229c731874d088a4f1aaadd55b228560de35a98370c7e431aaadd0052ab54f1e2d693c6a16f183485b50c7a326095412e97950d6a60dc457884504ce0994921950f05925d8c86382190ede5efc45897350d1a3c547518db508ba38eabdfc25d11625b1c94088a2ad8f5e5435a826704ca490c12a88af108a097445882c92d8e5efc35a96c70c7e60dabdfd50f2ec60864863876f2e6a3c5443186231b6a38ec22e97bead8f5e5435a826704ca490c12a88af108a097445882cb0592464c32191f51c8647ac71d9753114a462cb6387432802461c45456c78596099c132924304aa5e548fa8e43038e22bc3219193039e47ac71d9753114a462c12e88b12d8e21e443f862310c63ecc0de860d108a3acc1648dc32f0e3bf4b4e902523123f22bcac255115e09741648e4120525e548f497232e0a22a28f4c8a305920b2c13382652486390481497952286401412e88b10eda3c52bcace4120521ad4133826524860954457860d108a097445882c923263a14bca8067114e582486391e928f646048c4821b2516229432182951cfa4afc6e18eef1dfa359a95fc8a3066e5aa486ccefd1e05359e1968f029b93374c6e490eeb06f099c132924304aa22bc306825d11620b2c1649193306e22948c58d67216e43643b782c90596099c1329243257e0954457825d116260dc452918b298a47dc11896091d0a450c8028f14a16f4fecb634d6785920b2c133826524864afc12a88af04ba22c48c99837114a462ca6291f7046258247429143108a359c4419401079622a485b87409acf359c3b782c90596099c13292432286401412e8f1511615316a62821ab06f460445354c5a98a0f2cc1b52bf84ce09949218255115e1834422825d11620b2c16491931c72390435a92bf046209544578845218608cc1329193307247dc30692e7276e5c6c8039742ae3722948fb860d2e365c5c899583984ce099471c8e41046247dc12a88af232622acb04825d1162229c7a3836d2c8238ea95fd8371156462c9db88a51f6a401c95f8f6cb06f086c44192172d8d531610d822511065312c1ac76f03ba3d72946c33d0676) (q (ReplayFast.packedGroup 6 0x5d82c2cd02911655ade5e894c12d6d615e1ba83f4b0ab229c286970ab0a7483c3e1584fb09e22cac28d037308d5ade6498be5215a2fc48e196b6b09f0afc0db9582b09b06dcac2584ba326429413a9162acd3483cb954e319c621064b3456d99146483cb3496d8a26f465489b58498b6e229cac7844d06d24432824c33120915cde45388ad2e6e57aa6ffc8b10c36383c6ff8e94a46748cc45a58478b6660e2706ce0d2fd9447688e88a4a4df228c1c485d724dd369e6d38698b08b22c43bf96849e4b0e243b18f24b08716cc9d653499c7e4a3c1c0855ea4df49bc3b18dd126914ba645485d707124ba296bd0b925ad5d1e3649746a633175c98c5841914e14348304faf9c76406c7d7571bae36229ac1fc4cf098a55f2c1ec0b30152291452c9386b0771bf4a0650f9914610543ae90f8ae375c6c4595127a23624ec893571bae36143445a826704ca51fa9c9c44d093d44f68c988b52aae220c363913caf2717747405717960a5a22b8dd71b23264b9c4578173296e0254049808f114622cca679029116222d44238863220a445c2c4887910fe5c5c20784112e8644cc8529792ae2f024c04a9029116a4b9c04794cf010a05cca5b86cb1162228c7b888af108e16cc8c997171e264e4cc1d87c9267960ee78988a3115e446c89284451c76182419a90f4ae2f44cc88490a506de5e4aba1cf132491499693288a2af2722c4451876d2f263c1a803c38524e15c6e45994cf011e22c445988a30c86071c9d056b7980e5adabe7d7cf188d4b9e049809521a622ca859d5bb2166508ac1cc36f2211430e1b78e3ea98b2294915938b8fe611349c5517d8b62229aba5c72322bd495e3669256aff3229424297f8a33b3bfc919519986d2509a88ec32322395cf69c38b051d9e3b14b9e9713114e46648ce96352846393c9ec4f1d9e3a5d2ab7dc62310d2200c8b1510b8fe6442aaa7d54f2df5445645185dd07864b0a6f2d5cb0ebe1a3a6f0cde11bc93c2e71d937b241144b656f8add16622cccb1a857d21695b364a9867e9bcb37948305707ae0e22c2875d02121d636c471f5131a51244c2a7ac44d2801444e8e78fbaad6b555c458513da41a22c2bc0c1b72389473eb1a8e489c331a3c70c8696a897228c3b68e6a9af303dc0e09326ac37201cb0d88b2a56b22cc0809298a9a349542df837512625dc2b0ac25511655fd645283232665392685f942311523924add8e3ca453360c80d9228a5f3186c38e870eaf630cbc2718ee8a1a3065c15d90d0afa71ad49f188acab2b1db431192cf0e0a3bf41c2937b2b294f0e9bc813b24a1548619e804f27ed5fee04c809722d536fe458886b0c464592bd3c081007a5e9a937c8a307121d8c2eb83c321f14bbe3639232ae575cac4585695827642c64538b05216145660c49158ac8b38ec30e95a29f5b43947249292afaf229c424837522f1500e88d94031e265f5c45257cba13617547a84d5b8766356a841d0e71ffe04e48fa93ce9ab7356c84188b10b2616741d788a71b6a09344574db59b6a22d26add08304ba22c28ffd2791df9420e8418593296e161c2cc91ff1ab622d4be58d5b116a47fc84185930b0e16641e188a32b6a22a47d68381232659146ad958911695916b2288aeaf975f2ca878231039a07ac32181cf27a2201ca5293a1115e4e0445195b52d2a48649774fafa8765f32977c8a91f5a0e04435846125de4b1c71f920f0c361f0ab22c86b08c2201cb2293349ab7356c8ff90830b2652dc2c3859907520edc95788a32a1e5b74ada8643100e1dbc97793991f5e371cb8f4d5b90c6464c8ff81850b2652dc2c385990b3a03ccaab951d1ab64414888929f24de36fc9f181cd039e1dbc94088a72702228c71d97fb2a415a5672196db25c25a528ffd1ff278616742c98807075e0ecc8c991ff10c65f4c3658f992f6209748ff57b1a20a5ec497c53c384ba22d297cc24d115d5f4e431825d222147fe8ff81bd255e188c8418807075e0ecc2c985830b0e16642ce86432fa61dbcb1986992d724be49e888af2432575c9e1971eafa7201c1d783b30b261674be98eff1e9a11749e297f51ab6095445757d3876e190c5e892af215a30d48418acb1ce646bc5178ec51cd22b4cbe98b152372201c5f28c57075e0ecca5b88b519e24f440f588af1926087cb8292192bae1d6458e93b3198e46f44538b0523863d1c58793c52c2a2c9430194d11846525455c900321ca46948e4967f26e64ad28ffc3b7255e188c84188070752228c1d783b30b26160ca5b85870b3216748c98f5926ea465cb19833325f258dc45788a72bae3d1c9bd86992e3e58dc45793c3914e0dbc9e152f98c46201c4318eff1e9a4be4a06845d23fd4ad676992b49b7b22a458d90bf1b795ac677296b0a977073c6b057f5875e0ecc9bd93c51f325fd28ffcf991f6d4f0e4538eb12096213c3f893c29b6b47cc4239104afeb18748475469839e51a2ac8c1bd2b21359e3f994c69baf254c3415083a10622d42c9859d114e0ecc1d78dd71ace5dec4584dd7915e211c8f99104a107359c12e88b09acf359c8418d6704aa229c6eb97f5051e0a446b3825d0b0603cc6da94b7027647fca5d81cf0b26190c0de82671de647d41d488a300da450c7428eb1075e0ecc90c8d79032605fc0c388a7242e180ca258d6701e636d4a5b813b23fe52ecbfa81c70c3e) (ReplayFast.packedGroup 6 0x228c4538f47232635c416390b12ce2469456588b32b76095412e85b301d2390469e95d31c764f141b495ed148a3aeca7388a315722294b898a2f272a296452d842b114e42c4b4a8f47232635c41639671234a2b2c21285b31166097412a920f2b76574c7208f471c760da42d98d411a7a3cb4192977eabdb47d4af64e4f9c9e575c71f55d3a41e03a469e95d31f224de4852861f2e563f7c45484c5098612dc09d94ff24793e467c890df22663c4c8b44f91a6f2201c30f972b1fbe22a426284c3096e04eca7f868eaba703a469e91f52ba65594aee83250eb2201caeb8f90a2d3180c89355bb84aa291475d94e72e26229c85896712d2a0b1c8c995bb1b164deaaddc6430b6622945228ebb1572469456580e91146390471d93c506d257b41b485b31e5a55fc32c9126abdb5774ab287592bd942c68588ebb148a4de4459825d04ca22c49019250a163539c8588265116535ce9bc8d731166097445895bb11660954457825d116245a43218d73058e35c445293791a7a03dcc3b8ebb1d8a29145218a2f28424d2c05f80bd043251244538f472332572ac3bd16929ce5c4cc3b8b472cb618fc7f255bba40642c4a738ebb24a229127f2cd731ae23544a7388b3114a03dc12e88b10c860b1c55c82191fca22a458e88a7160a2c3c592967f16764694b1a95bb15964cec71e8e4f284635d402680512502228a6bad2052d0e201c9b34d5181064374b4353678666465a7f2c8b304aa22bc12e9704b0ef22cc12a88af04ba04ecb8288a8ad2b22ac5a496952cb545a68b4825d116545a6458916911464f0c6b9916914863aeca7390b12e265a1c55c88a3116261dc7f282c7114a22ac5a3965b26ce228c4588d511aea35dc9d0922500a2078c15f88b29aa322c44518a431d76539c6a88b05161e229c45280e923264de479f88a7114a03a445596870076228c45882c723264de49d0838910d64894a429543215252dc2b187631cd649bc26797069e7f2c7479f8b2516762cc4b1a95bb1c9205249008e3d008e049cb7a90a5096e22cc12a93ab115d35469bc9250a6cf2b2c8d28f6f15ba2b7c9b388a3075217746a890b527424974912876321514d9e9b38d971bee22ac72088b1058e464c91290a91166095445793790c36229c7a391992b4537de4038df6a16339ec85896caa2d322c4c3b8d73114a45a445982552e0a22ba8b4c8a9240645a4454813b168e596c58288a71ae6480c58e98771fca0b1c6b88ab9114a393ca7294e7161e2c94b3f91a5159643740748b1d11522ae44528b0f164a5e1cb3f8b3b2846435c9d09225009e4c9cad09494a2d345a4a7294e6a2d322a409d8b472cb62c144539203163a22c46b888a52e262c3c5928f3f2f0e59fc59d8b312c6a56ec0a48e3d008a5a4c55c88a529ca469456580e9025a049c8b49421145e4e544598a45057e4e828b4d0d71ac2510691293a0a9cb3aec7628a45145e4e84a7e88b2a1af291486b8ebb29c948960e588b2a163480c85858779ae64de4c3b8ebb148a4894c3b8ec51ae63aec5228a43016602fc51794411165489690188b304ba4944458583d95a659caa20c8a51a7a35c491691f526953cfe4548b1d02963cfac3bd4e72e262ae476391d5162a35ccbd482c730ee35c44538b0525e22c3ca20987b307a539c5828d711ae6229c58794411c723904bd482c72326489445688b304ba095445888af1e8e45a445888af1e8e22b471c8e411fca39b491393fb1c7545a692191f504363b94456924706da45a471d583d916635cc8c9825d04aa22cc8fa88b1114e22bc7a388a5116648b46638a2f15725a1cc1e8ec723aa46bca738b1523722c1497891bb1c723f947b297372d6e16cc720943b2a424fec8a08e3b064a5752b5bc8af11623f9462b94e11db2577461a81fd100e5254aeb90e52d6d4ec69d8920eabab0da479656b798465ada912d22529ce35cc45395d5160a35c458794411c7222944598f131b7a48b410a9878a44b22c412e88b2b0f759dc7699695168d61e6452913330f2085c9a5578782ae053458e8f3f96623cfac3cd0a50ede0cf40ed86230d1d57564528d711ae6229ca738b05161e510471c97a90ede3f94165919326f222cc12e8ff7116222bc6de922d224e5754453876f126a220443d987910f622043e588a7038216ccbf6978730f561e6c3c942111461774b6c92251faa5c2aaead5d5115e213c2da874722315756b1988a5245a0b2c7fb88af04ba22c46b88e390ede575410a942130f157569bc88a30bba0f0cb6c92130b665752c3dd04b1d6161e6452934b067a1dbc0ef88070c461a3a893d127115d51060a28141288136f61638d710462490cbb1981524760514a20d4412d955c4e4538b052e26596c6de813b168d5ea66b888a511562d24b2d969529ce3aec7628a45148628bc06097a8b0ef33c41658ceeaecf1d141d89766b0eb22d40f59044a57736146c48d8d0a424aeac39d19304ba5032bf9c6cf0d8e5fca91ac5d5246961c60339142b0df371c6e88feeb0db03cc04794a9114d61ae0c78197117d61a68529584b0cf22ac2ee8f62b0cb184c2ff95a2a2e317941c49170b0c72ca459f58618fc21f94460585fa6063eb2a91c4552a45598eb069662b0bb22c445a825d116559e65f290ad2cf1616e56e8adf09da13c4460510d9b06229c2d9958f06d2112c886576188fe)))) (q (q (ReplayFast.packedGroup 6 0x40468088e3aa9eb22942d894f49b7b1dfcbe153fb8d9a51327b7d1b91edd5fee0c297fa9d833b045a493fb162a3a3cb3b8b0525e15756b3b8e8e9edf3dbc74756b79d7639a2b9bc8a9163642fcc3150b3819e01a40525635ac6a3524aa890b2a82f0e244359542aedb13fc6c4848508825db29f4c8830b6213fc91a8f2127d2220c28c8865282e5b2c3c69110a7f746bc58a91b8a73b3e649ce4e6d8c466062c02d75f30093c6e24585dd1e3550563a983192f554d66453837527fd466e8cd9358aa7754ec4525787a14a0adc7a6508f838e56b285ac8a3048642d2972c7191b8a56aa86bc24d21ae3cdaa42c2a729095b2e1d783b30c465b2c7cc8e3b25ca4dec84752e5915e095445956cb89160ebc1d98eff11665b2c12e96baa8eb201ca3a56cb875e0ecc77f96cb115a1ad49728e3aad97218c1d783b32d9622ccbc394b726ea3bfca0a88b3114e09547a388aea82b38ec12e86230d9618f440394152625435e6f38f06af0f5e1c45356bb88ba4fc2bc3c8b3075e0eccbc3882f2d76095445756bb8c865f34b5d8e3aaf0f0ecc4319787114e4fe4b5d8f98af0f22bc12a88b2a9cb3e2446087fd0d313aae6d08eaaad9722cc0e382c92bbd38de2e68e36a79708cc0de821ca82b458c6f38ea2a627369c9895533900e54cc74e8e3e9d233a443b79414a6b34d649e54df78592086a85ac8a300a65a0a9d5cefd1bae594a900c04b1e7945be2dd916e9c930954459526faa4a4f7aa31c8a300ee0654a314f3f915648bcb7a4e319c623fd2b12c8532c49560e45982b72b0535de45a86b510ce4022b9dcd8d1f325cea7d4d2e7296e3ea26bac25d1169443e887893521d93f9645788470efe608471f895328f537ee45183350bba49928f5c78123d637ec9724dbf88b236fa6d3cda70d1d512631f971ea2e345c445454218646372a909c8a909fe175c9094df595ba2b7c6a484ef2c91518665b8cb90fce518445190ef21e637d474c88c108364e22c3bcee52e3145a636788b49d43350c69e8edb1d413aa62d983752bc144c671d844122614e9645a85050d6a4e92afad66d2bea4b4c754546f846651baa9bd7b5115d38be24595549c6722a42f2845b1e4538d645a86cd294138de71b8e351c6638bc270953722dd52563a99494a47b3a146b28e633066229aa7fce851cc53f7e43197e09f231fcc94e55ed8c86071cb94cefd1e06201c1999220aefb22a4bbe97291f11471607591c49d8347547398ec71cd22b2c7608ab6ad3f5a7c45154e9916a3c7c4b694e8aba73bfc45a57a984a638e29a1d34307e135469bc96f5114d583e32181c72741488e4578445244560ee37f983aa80322946c38d830fe60c6ca004e4fa97216c487f578b8486023c0f58224ae5722cc0de9384a75f36649d75035838e40d279cd2e12dcd528e45a86b5294545ae13c9084af1f0abcbc74dc3865e452a8f7c33b23dd4e5611981b52b59554e3239552aff703cc7eb5485a45a44cab9fcacb21aa60f27b7d2f12ced454e20d9152acd359a445853b1914e213c99b57858e325e12a20c75925155a1e19e81e11eb954d645895351e815a560c88dfcae270ab415988bea16f1b4c85b560dac1a3b3aa73d193297a0b148045077a0ee22baad1c6212b45599eb339292aa8f188c4039546af9f5f3c62254138c46504a9fcc77f27f147061189762a37f46fc8e092d317e14f5e9eb88a2adff22c443596ff269148960a98157220156ee3b3861f2b961a3a73cc8071cf1469676291a4ace30e248f7c76d08193e0e05f934aae1316cc1ba88532e115df6350869f2efa3e0c8f74d73876e59d2b29cefd2ca64c72a0fd4c123862fc4801941ea16342c4458825d116542c68588d7305860b1c8c98ab9114a4de4b3895bb244a290c75d94e72e265a54b4385dd078600ec45393c30ec622cc12e825501ee22bca2093b114863aec55c90a525020afc56591a51ede2b7caff84a12de94ec68998f132b924a049d8973f234a2b2ca4297fb14b24e546e1809b22d55cfe7b7925d2c0d51063219440a76322bc42985dd1e26183489393b130de3f542d99178ab9322bc30487c9224d489685892251a8235c486e5225ab7642c445292252a42572485896712b7654849128e41114a22cc12a80f7115e45049a58749064a1d8cb9f88a71e8e16cc7bf83690c4238eab9fd6712b760f0c8589225114a464c45980f71ac254849a5874922820c94b9f85dd04aa3ce4b9590a50ffe20148998f132f16497c453578b915e229c92485b3109a213cbc555c991565a549b295c929cd5cfe1fc83ed0b66229ab95d6712b7622cc12a88af145e3b14a73874904ba0f0c2ee8f392e56497c453572ba326229c907972b11525cfc727960ea44b42c491292812ce156eeb3890b11a8234f41638d712b7642c46a08d711aa242c469e8d71116647d4bd48255115e59c416388a71a7a47d47a38d411c824a04ae89687253e22b477295eaab775c4ca738ebb148656ec32192e3274156eeae89280af5342c46a082c711565ea404a8218ace359c44578255116559c64598ab9148a3aeca739713114a0974b388acb234a3dbc453912d2e0a5cfe4548b1d02762c145a3973eacff59fcb2d5671914a59c445190b10076350469e8d712efd5b36a4a86a3063e5b32b38ca451572229475d94e72e2628bc9ca8a5b14b21094215920f2d2a) (q (ReplayFast.packedGroup 6 0x507ec4d95d52cee507a752c623116a218c45981bd1dc65f84457829f201e434c91f984b011a3a9486b93751f6d647ec259132a8130ce4a04591dae363b426f0cde11b9a38fa78acf1511655d0e6e69742b237143444197b4b233588c85f972cac47510cc804e2d9c5a588ab58ce5d2e425ac2c8bc36f308e374475856e998465bba9cfcd471a8a4e7cb745915acda424ac89c623247e096498990dd26e95fae3a7869f0cfd38961b4937a9caf188ca7288410ace395c6aa8e252fd638fac88c3b731d54f8645686b527c163ae44198eab21f3bbc8c9947ab017449c81d980ab21b490cb6a5901963a2c94c808ed2b21708b40da971ca1575c948555909988a08346235635aae658d4c5858bb97b262eac73d44331cd641ea2196ae9b43082c9ec51c788be471ab62c8b1259e5b12752c331114647ec6d1cda31d4959a6c2196689b4b36946d091209e2b0afc78a4eeba8ae3bacc2358bbb11262eabb1c8b304b25d8ac82cf992339640e8fa900eb2032c147fc511da23a2292c7fc25d116563f6a1d98d2a23b113488e58fb84aa22cac2bcda31b42615ac7cc425308d5e5e2269796b1ef0c948a057279b465c9ac7ac44b29f53a966d083f2a2eb22d43bf9802a26b44d48ba50cba196331c75258f39b464cfac78cd911b2a36647f258ef99e25b2c6775201948a3aec5828b0f164a229c451973d29f23b9eb499680a26f229c4298eb120f644dc8bb4d4d9a9a352c4518ee700f24802c76c63d23d963ae36398d2b1d317749eb574191520684ba055f19596622c8cf95f0a307622c5658a43145e4e5c8cf9182acbb095412e965d115d4f269e48c98abe71914300973aaa37546ca2b84291f9542aeb7790ab2be5639e59298b0b1cb1ac47fd572fb1c2095445758e1821222acbe888b51106638407b972f1149638e0d581d0b1c322d408488ab0a1a229ab5ad193049a5ad2c6fc61f1b4d5d46ba888a8b1bb350c69f9884a7c34f84456555b8b66556a7b1d737160e4bc2c43cbd9310d615e2d99856b087610c453510ba21622ba973d2e7296e3d8ac6dc42506de0fa27f0cdbb1fc15e66bcc88a4ac9b11fcb2657998b625e62c6cc76d2621635ea5b821ab1ab22ac28696f49acb3a146b298331efd634e3a4937eb1a32f6c8484fb990ca3ee2c67c8ab0a1a4912c66c8b30d96095490b88aeb197175ca8358c9aebe4aa445252eb915601dc97558c79d9e3fe4a2c966ea417482c45a55c3900e570a8f6c60323d95f4681e97d1114963163ef8e3eaa9f228c19d954f27ad58263a99608b13b62744554e15837a38528c1c8a31486460caf858c3996e1f9c65c58c1ae1e4b4caf758bf80fe4f3ac5ecec52e7e2ae2c45cacb311562eeb7795f325a74b4c5f658b9aa5e228aaf1c8a7115a0dd4424831f0632578ab7ec8ad0d865bf2c5bc31d1efd545e84d85dd1e954d8e0849362abe3510c9b58ec89d071134741511d914a1fcc88e5561891655828aacd891b16148c8aa4ec59d8a59ccaf89517234962d6455808f03363d2ac58cb053162229ac59cff929f162c6ab9965b217e2c747fc5137a97244dac57d03b108e4112c56c75f2625458ea5e82df22c562ae7dd93d91ff14f269e48fad189562a64518a43272e467ac53d6731d1a3aeac52cf992465628e7fc8e8d1d9d62861b483af07d5627e75d901d148962762db8f62a9eb22943f994f4a23f447c452589bae2e4eca72bce570e4e1c8c71f58999156123485358978b7e5fd2a7ac31b29e962563649412a8931d7ca245893914e0dd44299444b12309d4ad3588f964a5cb2c46d4bd05be5f82bc6d78d1c7557e6afc88ac9d773aecb3995f12a2e5bcac45d6b715a657c4b9f8ab92de53dbeacd88ac9c43229455b90d51c41566e30688532b3657aa8d9d1b31edd5756766971723724eccaea5089ad6e4222af9cc092be5424e6049092abdf3024af751bf980e424aa61d4c3237d6226a618bf2a98353048df5887a9822fca769cb3d1da5596e59e965a9ce739cc58951319ce62c528d7ce73235d47568ea8b12ae2f475458a4ecda3aa46ba9c3d3871d993b3e9c38ece9d934e1c5884ec59d8a3b22734cec51cd13aee75d8ec8a10701dc8415477a8ee22c2c3ec7f330f95c2e6ca970aa47b358c91e5865b0ca38ea75aceb52e2d60b6986982caebb5d7445250d7a326435aa42d485116538be2848e2e9e7334f479c519da33a22d2b1fd63f2261621686988b2ab773634add58499b066122b22d5cb2c89377e6ef88aaad133ad4b445405a80a22aabadd75b114d620e23f85cd0b5e16aab5dc78f2d755896b1288acaf1f5e3c4594d5182763542a37c1b528dd620612688b2a453095445951c5a38a22ca886cd8b2219606ec0d88b4b09b61344594d739ae622aa85bc3bd216d600ec0188b4af035e04459541b909e506abe9c6c72fa5359e6b388aea78f4f1c45953f1a7e222c2bd3c1b92f4d36166c29228a5df4bbc45a57e1afc222d2a96cd8f2a593ae675c88b29f573eac451573b9b0e5ceaab6d56d11695a1e8529686a5771e2495d56fbadf622c2ba3c7632e8d52ee04694ba9b37464c6cd5835a14a60d290bc63d242d48263209208a75f36449d7554fa042553ac3fc76328761d02c3ec44d241e183442987aca72711fc98a9392a233191436297cca6ff18fc9bf570ba62a111c24f540587665012c3cc3a91489) (ReplayFast.packedGroup 6 0x1d4c86d8da8abd32cc459993af0afa57a2889d1132c8556de77e95b71c7d5c562d88d911b325c528e3cbe52e4a471ac98c42b268564beb96959ca42f2f6c5f693e4a75f2ccc9d78b30ae4f363c6c8954c9ea71fcc7a988b0b06322b477798f29ea709347a957f184de09b4bf84fdf916a1dfc7ef51c7a15a5bbab7dc4c506725eda71ac8b50a1a38d46da541f849a22ca8bac8b510ca45d2aadd5a7201e464cae45531aa624f62881cbd12dc242448494ea5916605148145775a4725dd473051658e8e506ac89c37b06ce496a94bd48919e24a5a78ac8b3036e3c52c65d8cb1145488e15b80eb024d62564358387312963ce1b686b72751498e429860d24da1d0c358926324fa4d1ab68c1c71e855026a7d921d2f5d47ae0e79204b0af486cb2950dba92a18049e25925ab360974459559bab360ebc1d999251162436cc92959b075e22c4c2b88af23d6502286dc8b50a1a3bfcb4ec8b510c65562c2bc2551165566eacd88a909fe64943a9985706ea22c4265923910d63bbc93c8e3f0c0e648cb4e88b4b247212435a86e8ad3b22c477e969d115e0954459559bab3622cc45a850d324a22c4424931b0d6a218cbc188aeab370cec459992506ea22c42d988a32b360954459559b915e4604af0959b23d62294c9190db2da25f6c81450db8b6622cc45795e1114664941ba88b123022294c91959b21b65f6c81450db915e214c3a9985706ea16ccb7b90db31e6488c2229913241d63ce42983751dca525c38a98f2b22737442a35223915e1e0c9114d89a452464c78f57f5916a1dfc7cc8fdeb07f071c7ac5139864a44e2924c3231f215abeb5798b0a497492cad39248b027604ca7d55e1afa203ac88e50c38b66430caf057eb8e925102c96d5f5185164964589925325a5facc1f9925325a0ebc265850b116648541b48e430b665fd4c919028afeb16ccbfa583f8676228ac91c1cf28d2559404683251eca0faac96d925075e0da42858e43115a22c426585b3115e64b445a88631ee21b34459992311464854c1f8d892f360a8412c90d323ea51a491f99131b4645926c4c33d186a6494721850b06d222bc64a992d116a33bc4588d891b060ebc9fd8f711146291436684cb11664854456992317ca16cc7528bd1307e22a40d08cc710c6188c6118ca5156e3aec881919304b2095cbc198a52efe437440397791d223edc0518da2a2070ebc28586cd24e240147b88a452d6e4fec45497773222315c85685b30ede1dac37a924f2206311c5a391572ab6507c43c951aa2cb1a2445888630c463edc2629164b07f22ccbcc82a104b2435c8fa923eb14f2b4cc53592d915e095445957eb916a211c43186cd0efe4022c91d92311656496c9297eb116a22c43bf8863108e40243659408b1d7165ca8857ed8f2e1e6cbf657eb91626494bf5878128115faebf5850d19e213fc45698eb324a64b46498cc703d642b445888b31e5e315c61a8c23194a16ccc1f96fb296e0ea4957858b0b263b645228be5168e2f44b5b91c7283e3aec55c84b32f2d5beec92992d2fd660fc458862309965becc759925115a07acbf5983f0a124dec27f88a926f222c431188b3306209941339727100e22c2b93d7271b26365c34e8e952d0a1bcc95156fb91464cf419b95c90f921a7474a958f0fda1fc4b7d8723242e4d043788faaae4f43740f585b3067a5c9c8fa97db00da450c7428da3221238fc21290371e7960c60e3983104ca5742c1fc8b10f9660fabf5d92511625fac3c09408afd76494bf5970511515faec9297eb0fe62ae476388b11166229426588ad31d664b4c97993117ca324c66381eb215a3cbc62b8c3518463294b3494b7075263bc6ad8ed9148a2d1c5e88ebb238e5c14a0f566991626494bf587f10fda64bc31184cb2cd222c4c9288b304ce099445698eb325e58443e4983eacd3228c99e87c90d3a3a54b7d872326823eac37d84cf2d09471e19990e4ac2343740f585b32c215faec9788ad31d66494c9688b11166132cae4933d2dd65facc7588b1324a22cc456992f099664b4ae4933d2dd62f4483c993117ca324c66381eb0c4642b47978c57186a308c65285b3067a471ca5b83a931de2914b5b82672cd24c046ad8b4726fa201c458537da6fa190c91d91f52fb601b48a19683145e3a143b790891d621a646d3967320ce61429bed3012d6e331c45688b11e5e315c61a8c23194a543c51790892ce60cccb829850acd30ea452296b7116263bc5e88623215a3cbc6118ca50b66229455b94c5223a113475d863d0c0616646d297ed168e43943439669283d471e26588b12b924cf40f588b30b66099413390dd2c215fae454886b24f238fc18f832d2fd61a2c8e357eb916222a443592791dfa594cbf697eb0eae180c71d845f1ffa15849be51c7a38e4deac28d0e5283d5846b93923b23ea5f6c03691431d0a368c88496111d615c9e86e81eb0b660cf48e08f652e4e38fcc2898f91b963cf4192806d2efd64c60f588b3255e0afc0e39831242a0994ad395d12b924cf2c97d92511621f2cc1f5239915221ac91c592d84aa22cac95cc47283d64a66cb9850b24f1fbc81f5925b24a22d44588807324e1e3c3c68f0ab24f13147515925915e09544595923a55e485494c58ebb1d622c4a0486c5242d63ae1db88af31d63fdc45959218a1a22d2c73cb1d31cd40c678b903120b5))) (q (ReplayFast.packedGroup 6 0x228c222844b29ee3abc2c290eaa25721fc43c904b0d3e211c89598610b5a6102895c69d11461db42ee90eaa9cf447445188b104ba22d412698ef914a3dc4c77536191461db46f792df0c4a1c0c70b913f21de3a6674c9360b25747cc83b58d78786635aa30d46132555b4643f85e322ad4f763b68f5ca8d3228c1b9837f0a8e37448774def8eda1a5a88ec079223a37bca3493dd116a143498d88b12da237bc88e93dd116a143498d88b12b06507cca380e30d6a1834a3488530342190c0e391ed232644f4a4f920d29ce0a3caac8d771c8601b4ba8912b1ada3f84b7d91ed245e21e443f850d0c1a214c89b885b0d6a183486686b510a61a8c8258f890cce16b493e984108963ca2866c6970dee525a89bd07724da5e34c9d83730afa44dc75890c90b024332b68d6d12f7e4f3c7b74fe18ede1d4c3798fe0a7bb651c03c81a1223a37bca3493dd04ba566c814806d2e4622c412a9193280203ac8678df9057e090cbb293eb252a569c931540184ba22c40e38df9219f1dbc3b6980d013e433a6f7d11d1bde22d4452844d0b625004286931b2f5a3d4e2268f529bdf22943f9911d0c1a1134429919304aa3db26d5cdab1b9a37bc71f56d1916a1ad428688531106607288ec079115a4474458959b2da222d47ef991b0d9e4f8c6dd876f1bf15b4611881eb2da260346fc511da23a51a445682611db60974a8288b500f208c44239193220a53bc8f6994704be4844a4f8e43245e482478597b7098616cc73183d321d9488e05a9222ab0706f4ac1521586464cca88ec8a50b6211fc88e57f1afe2434a8bacab91d762914a50cf711e7d64ee3208f291dfa64ea8bdc71906e65aa4b1286b928814fae9ee93eaaecb63241339764b28f22a4ca3917b2942528e45a886729455286454825d2e0945eeca388a9115a45ec0e394a11146175c8ba88a9115a45ec90a901f2fc545d6458959b22ea650c73f54a1838e08c484790c72fc545ee454917b328e45d4c9288ad03d608c4c068df89c6b190c31f95dca2f7651c454917b114638d412e88b09c6b38d419b83bf289545ee4549947115a08c403c917b2942600ca7883b31c6953c612e88b0a9435774a8781ef2941600eca388a93006073c0e694f1246a651c45496912ce9600e45a88672326600a91ac8a909fe651c45285b1246953c62ea88a8a2f722c4454825d2fc5651e454994722f653c4454917b1146175c3b691ff115245ec4518389328e188c3b68ef910d613fc9749213328a57b4bcf929ea3ff566c99254f1915a53c44514e7f846207aca878223296e39fa8bdc8a92e0a651c8bd88a909fe097498d517b915245ecb825239915221ac91c91fea9cb213442794e4a2f76514456823100f2651c45484ff22f622d47ef86cf253e60347fe85d511513ff6454886b247249e4af6517bb28a22b4118908f00f222a4ca3886b09fe07acb6e950f324a53bcc0691971e0638a43da906722f63ff41c0857f2bda112c454906709fe4ec4830884d2ef9651eca288a91162651c90a88ad10a6531480f88b0a98b464c6bb521589fe097445a8867108e5e7c8c993e3222d632e45a94b707760efc9f197e0b28f22a4ca388a3319622a4ca388a31162651490a86430c7a1904a628643046252dc1dd950f22f253baa62d44b202a5efc19e88b52f3e4f3c9028f71298948564589947242a22a445185d707121db427f85b30752537492e83db07ba0f7c9d585631d61632e1d488ad10a6228c2eb83890eda632c7d583db07ba0f7cb848ea91dde413a90ac8a91146175c1c482b7328a13fc0de9215296e0eec1df8ed92a1e45e290ad215049a63fc45a93c72592464cad388a52fca579a8bcc1ef116a219cbf0d1f32fc1651e45484ff328e22d443391792ab21e1c3c494f31e1545e6456823100f2651c45488b510ce211c8bc8e1510fe21e42d988b5108e219c27f98432ffe4eb44a987ed1dfa464c88b97f707ca1d3c95b9854afef1a0c18c83e12fed45e645a94ef0d9e464c80458438b6647b442384ff2ffe4eb4c218efd07ce0f7c1f2874f07aa4a74731917927f64adc71d832d25be386c8a5594784ba22c270ac8b1328a22a427f8e15202a22d443388470d9e464c88b594591521cd4bf1872f0e721cecca29925328e64fc0e382bf218e22b4b5498051e2a3624960594791525f8cc9293f6b28b22c4454825d2fc5594e3a49652a1b31d7c31f90d8a71b014c08281cb271936963518da50d2d650e3b1993eb2830e1c382580bb0164492c9fc8a3078639aa6d9cdb32241546eb5d8f0aace30cc42089670b11f22a458d90bf311d511e1d79446a30f461c211951ab2630c7cc98562bab4e41da700c6911c0258aac7ac8af241e63d477e593d8d22257c34a58579b5650dac21d84330ad35e60268d78b2770c543405159853a0b5411c9158b27332e49c487911de964de423850d30825ebc82587ad10f2197ca0d59358c321a7474a5933a35e46e45828e72a93b4a3ca4e56f197a22f9485696f0b0a32f64b3c57bb8cbe199c893516590f64592960c8af0c1a214cad3955b25825eea9bec5d91f11584645787f3090a121c9a958ef915e113442385b30fe65004bfc9352aec3115cbb05093afba4a72827c60b209d54c6ab9919f2aa35a4cb349680a60b4c14aa89530b2530ea46ca9928a5a746fc9699092acd3296c2158a58a1b7) (q (ReplayFast.packedGroup 6 0x476684a91a6a3cb479465e52d1a5a24762931d2d119615076a0e91d8a88350746584f6d987e31428e6cc3d239946de61e8c509d9b3b348db51afa35e46da8dccecd23715e7e8d791b8a3bb33bc8ee51a999de46a28d3ccef234d500e67891dcaebf33c48d354f58eb21cbc10f58bf910622d272bc8651cad5d0eba188a69acb0a44c1a8f58acbb464cb2e55a3ab4638ea6b1cd631ac94e4e2d89392a73b4e7445a55e3923a578a6a1cd43317d6296c5288b4ae173664b8554478a16511ab68d6d1115563cec7988acad6b0954b5a57978b7e5e5ac74d8e911455826b0488ac9b07360ca7a562dac5a22aa8aad15511553ee67dc88b09c5f17747174f39810e3ce2addcd8b2b7561266c59848ae2b5c54453510fa21e22aa8c1d18311454d8e0e59362b00b097c4585383a70622cabf8c24d11654e1e7649386ad775aec45850b78a2a42dabd3cd3d2f4d44eebe8913aa15742ac8e34ec99d8a3b22bd0c1852105422e0f6908aace7139c81f5775915221acbba4f3d91463cf47ca833d232d651eca388b2a1134224b395347a4da4d1aa73d0032395638e15598e2adbb1dbc3af96dcb0a32f44c28511dadc230a2ca3d947223a228c8c994e710a65e84bf881c7057e6014c64975f114a1834a0195a72f3e539cbd091932fe2183442981c7057e6014ad38f6d088a4474c6488a323f20994133825d1de6490c45894412ebe613c4525441a882406c9315441adaa51048bd96ad25815e7e45a8f1f0a1a3c5498d95591162216c430825f04c25e7c90893cf22f6214c7b6844524da47e4bc6937b1dfa361c1df906d250a48bc80b8315318a41a2bd0c255049a22d4458850d26355fc688e88a30676539cbf888b50a1a4c6c458979f04c20adc35a91931e3e4474451876d23f2214cbd08f530c1a229407595832b4e49b483b978d1c8264ec9e796a8af43539cbf888b50a1a4c6c458825f2326214c88288792ab2218442d86b5223a651c32181cf1ea6183445292112f42228c8fc9605245e14343b688530b5a405c1df94f725765edc22284c728d24b72bd0cf892f424b7c3f68e1722355e863068853213e5e8296ed2dd2545405e2d69016afe34474a73994704ca099c12e92431162566cbf8919304ba22c4a7388530c1a51ecacd911d11461ac4b1e90d8afe35fc48c988530c1a51ec31188a30eda190c70c868f1e06200c351869f1dfa3bbc1b9837f2c4a43bc3a88e312f755fc6a878f6ea9cf464c88e88a3115a539cbf88dc9038e0afcc658dc9115a08c488e88a3328e6494132826703d664349218d6931ae4aa481492031d12401482158d7a23a228c45682312fe237240e381eb31ae099413392431ad26434a7399252326651c45285b1089a459488c87f31b0a3a5cac7922b020a01448a090c9266548ae45288a3205248ac72185e311024902915c8a5089a16c413288ad2326228c81492031c86019c744922b30164014a2e87c50f8e4c8ac65c8b51fbe1434423886332361b3436586cf2fa64414c6590a92f3e21fc43c959b30ae03acad3876f116a211c28691051fbe1b2c366966b088a3c2ab35c87910fe59ac89258578ede464c452922b0fe6229422685b11146382cc2b87c50f8e0dfc991d32321dd5fc6a7388ad0462095412b96371fbe646c36797f1039e5d8a6e4d11d29ce4a044514e1991461db432190490c46464c9ee8f031c32200c34f869d1b92190c781869f114641240e681cf2326099c91d902924863a2480290ef295e539420798f49b9322d4286884710c63f94882837f1b9221e4877904b1c6246d499154e7915a447445188b104ba0984126979f2a0a22d489e94e7038e4f3c95498eea9cf22c412e88b5232622b4a828847220a21e443f913d2f3e0934130825f328e038c15b911d11461db4a7380eb26764474451833b1e12651c458825f29ce073c9088b4704ba22d4ac1864323da09848fa90ad17a22f948c99505108e441443c887f227a315c663824d1926329c611911d114637bc9e6844d088a45d4a7b944aa79b185c72188b523da2f44451876d17ca211c6498ca729f63db49e68de7098e1a4c96e86630cbe430a9e6cb47215a22d4423910510f221fc66388a3279a45d4a2583bf31d537be458825d116a190c8f6911d11461db46f786a30d3a44ac222844b29ee601a895c8b12a0a097445a8643223a228c8c9824d1e1237bc423910510fe1a7435194fb22561604c9b533ba3824f3cad381ef1c824cec902988d20120cf442d982d26c218f4808844529f644fc423887f10f2228c3b6833d10b660b4a7d8f6d1c2e193c1d4885b067a228c3b688a3295e4d04460914921e144fe9ee86250e0644fc87787e31d3140464518e3b29ee0e142ee90f2a6c3216c451876d108e37bc9b086170e0653ec877844b206d452637d9148b05b228c351869d1f1216b42e79339305a38fa9e6d3cd20213c2688e88a3067622c4a82825d116a539cac1864323da651c12f81cf24221fcc8ba8b47215a2f4488e88a317ca464c423910510f221fc89e8c57198e09346498ca718463c24458950504ba22d432191ed04c247d4721911d11461db48c98847220a21e443f824d0d3a19b48258eaf29f644ac2c098409e1337bc96f944b29ee165c2638f08a897228c3b68cef14865adca2590eb14865adc37686fd28c143ae80486f70e06518661a94609d5f) (ReplayFast.packedGroup 6 0x3f028f7c3a90bba47ba96aca2f25aa3fe2c63c4eb229547be1bf840f23dd4b5696a8ecf318e365c83c537d9ff24dac7674dcf9f264f226dfcf932792519464994672d5945ee64d9262a79332649318e4d279245ea8eccc2928f15a4eb4996692ccd5516a448e671f265194aa291db1f9e47746498ecb27924762b6ecdb107e54f2665f8f2f27915c4e6228c4704120834b895055a0aa228a726d41d23b63cbc6534e3da0f23b3a7ecc40f221140ce11f9032a8cf3f3ca334dbb89524b7a6f4c8b10c3e22c477f88b1100e3ee284acfcb230e1d3c1f6530f992a22bc64c9263261e42548d38de91d953c760de8ed0b193308ca3c8c29215a59b26a6c461100e0cec2f28f8aa16b219c403862308c23bfc3e154a39162188c431919304b2435c78391f526ea3edab9cc623100e0ccca968df90c864dd27a9c42f1aa95ad645488b108c2201cb6d8f4ca8f330d48e68c391eda4842c5ece6931795516a448e6725a251948ee8cbf23b23b2ab61d42b2c7d404e45a88672ab1377689893b2a96330a4c739850a583329c45888af192a3f3c960516b84ee45aa6d2d5cd1f594a4e8d38eca9ed7522495993d9988a311ca2d820b0e4a4f647b54d53a56635246a992929f5b476cb5691dd196e32e4765828d1f5a469a7b3cc29291230e48db5567915604dcab3594190ce6502aa5cc392a963a9c8e992c09ed7473c7b5538da14a556aa83c7632a0d3e169c395729d1b3a3476250fbaa4a5ed2752d01711663a9487d969b1f093a96455813b25d93e1680a88b09df73d3c96f508fab9a3cbc8474f5b8e2a3d6a87dd0fb202e228c77d8f85114a22cc12a9180a1f7405445858aba15a46fa956d0ad2e1d3bee45990171156228c03b819b1df64ab40a2810131560afc86f90fb201e22ba87dc8b3202e22ac08098ab11463e1403b92ad033643eca5c8ea5271a432499958ab916662ac12a88ae9b6736b46d958ab914622b445998ab202e3e144558077255a0404311819b1df60514c0a875f1ece22a44359895114a113487d94b90c7e44643f98da5202a52c46ee90a5202e22ac08088a3033601dc7b388a9255a051487d8efb23ea556c1329029251e5dfc720804d014238ec80990052d8537763478ddd2a8952c63f994b128f20c6c7d758aba02a22c2966cc45188e082410692cca11f475c84753c9994e22c465f8cc1196e32e49818cab050a4f228c6cc23115a3e4c8c68c45188e516c8ef820b3156590aca3c54d0a9e1c127d0c8a51f421fbc84f5017a02e651c45788b32d6a0954c904fad9f5a3d4aa9dc4412a753ef661a8fbca517472caa59210a69f47348ef91d3269e4b02746ce8d3079547675d8e8d211163f61db98fca02f651c45788b3202e5474945850d10c61ad44249782a517651c45798fb116944868649120a52f47249599373252d423ea018cbf211e3b2aa8ed947115e547445988ad251607a40f6973925314a2ea8e88ad328e22bc459823125324a2c082807f21a5547680b92812a39495e92b8e3aa5fb1db497e8f72aa3b54744599947115e228c03c94a3216a3534c6490d29a9b528c45988a3048622b40e380791eb1528e80b94a3116a14344318d4d23265562b56d1db2d593e864528fa1088e3c74a9d4d4d914622b41188d4d00f2087445988ad1a9a405c3119947115e36ec0f481ed2e72403c15b959b306936ee45188ad1a9a01e494f4d4da02e528c45a88630a1a35348c995589a9b35343b788b3039e228cca388af115a36ec0f690d2a88332649689441261e45ee8ee917a9a9b528c45a901710c6353428691932ab1353645981cf328e22bc4568d4d03da434a6a6c8b3039e651c457951d114622b411886432946405c12690d31c8601b40338d4d1fb222d443186231c7a1b2ca8d4e3da59e6064107820b1c7a3934b9454a39166651c12a88aea0d30cc49ee551da02e5a6cca3951d20d222a4a5188b304aa22ba847d0952ebd547683488a300f2405c454886b09fe22b4a8e88a3116622b4118908f2dba405cca388af283e36fc40386430c4622a427f86991b9e1a7c3509067247211642e585d91fc642849be8ded0b6a6102a8ed50f253e464ca8e4dcf8c4622a427f86991b4e1a7c91c8efd0b9617646e785b51cad373e31188a910d613fc6c7838124f21c1c2e585d90e3e373c72b8843218941a680b88a910d613fc4599947115e41a48f586b510925e0a8f5d947115e22d412a88b2a0d3405cca388af20d24a6431188a300f222a445988ad2dba47acca388af20d24a64b6e887910fe22b480b941f1b7e201c9be51eba01e4a7c9ba81ed03de3be41c3968723d60adc8528623115221acbb6937b2626464c7f651eb914a47ac8694dbfb28e22bc45981cf046260340f690d2a6fb190c31188a909fe1a646d3869f2472172c9be8e570fae36fab6ec8a3115a01e480b88b3116a5b747fe950ea0d3405c454886b09fe22ccca388af20d264ec35a88492f0564ee4599947115e095445a5583a34e3b2a6f4cde923b650747e78ca49ea73e4c84a8c99261d41a645980fd020a228c03c9017115a08c49e78edb043e1dbc7fe58c5993251027fec8a909fe17547fe5017b28e22bc459824d11614a165f290ad23854c4630e93109f7b473461c9373236e475ca4491dd2b9a3ef465f91d8a0db4acc908d37329124b068eb95cd2d5b477465f917b9d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22cc7b792af1b5251ec45391b52ac622cc4578f6f255e5bdc3599626a8f7524c777919328f5576eac491b5115e229c42995632e365bdc2d995db0ea60dd47b781eb2a7a22c445980f3038e43449578dfd2f1e36a4c7786b12232524cac787152b2d558eab188a71fca09544594fe5b12e22baab1d589236a558caed88a70ea61ad41ba88af29261c54424860d2e3222acb5088a3116654f407988b11fca0c7c92f8f7f297e60caab1d5db236a1d4c45383752d42228cab186b107565f1cac4953d115e22c4429860d321e524aab1c8a72bb6562445588af1ede07ac45980f3038e37f4afb978f2ac5576e45488a72bb646d48c99410b247181cc9155dbabb622bc12a88b29ae728bcc5e95f12886516652d8a5928b21094b3755dba36a576c358860d114e214cb8c88a928723dbc459837527a235cc9e8860d10a61d4c1db873d11564964b88926123264d1a6b9d255114a54f46b988b101e64464a72969b11465324b8894152e055c4645280f3038e5c44ad355db914e22cc0e38f6f2a7a22c4b4d94e5114638c445553e7ad36228aa4ec4610bca5272c2bcb252cfd5fae79788aea11f4dcc614908f2fab5b24a4451b59166229c8da97d511465fac4599857116622b445397d51146090c0e381eb27ce1434aed825d323622c29f3c8a7312e5f5445191b51166071c45681eb1bfa4f9c868971b2f1603ccb12822f2aa94f9e45688b32faa228c45381eb038e090c8c288b11e8e4abc2d995a12aee142c9f3901b22323ebc91783192a2654048748dcb0982483c26491932af94f9e12181c71eb202340449028b0af095445757ebab72625c12a88aeaaab5e3cc3557d591665f5412a88aeafab46d445988a7115a5f54aaa953d2b1222c4c7893e51ee25ed4ab5c5112ad54f964539897115622c48c980f32b7207ac9f2876f04ce0994a3f88632fd6545c6ff960b074e615aaaac5dd1c5e1434aaa901f091a22c4ac488af108e4f9abeac8b3236a5f5445581c7115a07ac45393d1115e625c6fe90d101e657dcbc79537044e08f41128093012a40a2a9bc8bf204e54daab1c0f321a2071c0f5909d31de4f9445f90270426558abeac8ad116607ac8da8dfd114e4f444579897230a22c40e392af1c5e5f5486880f32e365e3cc779553200d5f564538e2f0bba64a445988ad255e4f440f59185038e5f54c4c850b2b1e22bc3018e47116248647d7862104ce5744740920f30e6449ca5e886910ba1fc43f698af2682604a803d11928763ebcac79006b1df427410d822f30d537f616782d9208961aec358dfd117d54de1179563830e558ab05d25f2c1563d6a5f83a9255546d645981c7115a07ac8da88a3114e63d445485050486576ca9e95892a6e22c26ebc31f24e649346eb5431915e22c4c109431214a569aaedd5db2f4655da8dac8a711665a6c12e88b09ae722ac2ea8d72b12f625c45258f591664f4445788a92a7a5c12a72d69b114622a40e385b3255e13fc7a396db225255dc2468faf1c613e6e1b48f9aa95f4accb498ecea7174e2c4525429945e62f45878b252ae62f645f6966d18523e4cb76969328513db6a338c92addb4784b7656c9ad923db2bb1cc352399582645686b52c1159ae4519397148628bc587951d23054976451876324b93d9e85295d6a7cb0994133947f1d11424661a88b11e5e32945e8909127ca440c8e6929726e642e48478c231ecd615eb5d98ed25f94c8e455946b2549602e3b78243262559f681b87d72cf9628e5178a433152628a836d1c92a9b325445794572a9a41b2b3ed67d206d49068cd9090a4573b6c11682249b0b36a477753118eda1b2c9884da58a461b348885673914a0adc071847f2ce63acac07c411301d471664a8c35239a4dcc5e88bd9194a22c445791c530a230a478192a9187232dc65c945b1eda3a9c3ee8da4b01f0cc4c07528b9f3256527decc23185222d47de928b1106315ab12c23f2c493ef66118c293222315c7de4e89838e3d62ab5c7630d8e55aa954cc35194a22c461c8f6d2f75372645982bf02023722c6bcdc51e2d38f675d8b0f145e2c94ab9965b275e38f28e2d1c5038e22cac1fc883048660faa53c6b5294d370e20884e31b8535a68ea91b89ea7296c52c9079085a3d4ab54c1e52d516436b4992b2b24b071c71858cba76e372686f900e9f733ee471d57bb992a5224ae69373115e48447d68d952a81385e1da8e169f631cfc1da8fb09c63023c877c2431eb1589611382249fdf0dfc7f74f03a5a64b5a70cc24321ba3d6296bd1cd242251e496b92b2a1b308f410e563d83b2075c880511b91460354a564e1787623bfa96ec8b1251244ec7dcc6211f7139f6bde8e7caabb0ec4aae59279fa2649c46054698a3638ca7feca2f1ff958165658a2f114a2ae48d2936aad530104c71593b9eda522464a88af194a51e465b95cd2c423eb296acc29288162a651798a8a0db5bbc836508f91623294847536b9ff24dac96a4ffd9146290c9cb960c9fdb1dacb1951ebb1da3c2aa14d60d2851598eb319642a42f485c61450c5a8b64ddaa38c8a31c7e601c1bf94bf28e23e9272bc753063e5b34798864327054e3e40384611f153936a448c9523963e4c8e9930ea4c732649318e4d23ba3b2c9c791a6a88332544578c35217247249598c3926e652247c994409f630ec47d858418efe5b127e0c60d0fe6) (ReplayFast.packedGroup 6 0x228c7e394cf24a222c27e3c8a31166071c4548fc70ede625ca34950b2d463e62755c2191eb21b3caf555dfab7258b4452903d2715460e5f698c8a93b1414a4e51b5a36a0954459531989fe158c22c9318a36b46d4457918304ba22ca8c1d8ef116151ee18c867ea36b22cc12a88a7236a51ec4599183129e20acaef882f1d564a5aac5cd8f1b2e562aa7fc0ef245a437472196e729fe3c2a94bc8af31da3dbc12e826704ca22c494b90dd1e8e3c2cb9c977732693aaeb65825d1161577ea3d91b52306209441588af114e3dbc0f588b3038e577c80f8dff2c0260fc044808d2051580645199290bba58028c1c8af23063aac45991b5114e3dbc8c29705163a22c49408a452c3651ec9048f472f1a4a5c8568be5194a324c2d98bd1145e464c133826521ba5ce487298d71ede22c4b9c9705163a4a0452292091e8e42b45f285b317a228bc734864323ea576c6638b051c8601b46cb836f308e63e46e891d51ad23ebc83c94231e7a3ac462b98632be25834ac991bd164a3b4ca7c8fbb238656745ec92ad2121635e9ba8f651bf2566c56598bd1bba64cc8de91c3326a365c1b798471ba241e4a1195f1164a30d4c6b972d0e723b94ace8c5718463ac4b8795931c4d64d690488b11e8e576c71f863d26f637fcc9a958f06d21bbc37d90f6a52f22c494088a2af1b22cc45788a71ede4614458918328f652fc1d78f472e724dec87295db1b2e508ca3d88af114e4614b828b1d11620ebc1d992191e8e5e346118f2f192642b45f291b528f616745a38bd1145e39a47668ec32386400c1db8c57230a32946638b0523aa618cb3b96f1186a4a5a8c1c8af114e51ec75588b3236a3dbc0f5918511623d1cc4b81c72306090cad095df0b66464c13382652ba25c7486e873b0e6a1ce488c8dd731ae38fc6ff94bd208a07fcb739029245a3904a90914130e638ea713cb05115e625c7978c9317a228bc83c97ef148a467c7c298bb198e4a5abf7d9292fdd61ce1928f9ab1af611c6e998d6a00f3d1c8035183a8f622bc4538f6f03d622cc0e395df230a228cc948c350bba3a0471f8bd1145e39a445391b528f616cc45881c72eba62f4b8b91b9148622bc8c190af237a2b2c30d88a332523dbc0f595df0bba3a049078f47272e324c8c998732b9221ac434885d1c4e1fcc3f68b1d160a5a2c9a08cc715725814592973d06ea0da46fd8ed318463ebca608c572ce1401eaa99006aebb22bcaf082bf2ab53aae45788a92e0a09744594db18e761cd4b9451778112023481450d1ad3622c2a3dd1b5114e51ec86888b3105620c44118255115e112ca7d8df32572249c8bb50d191660954868541b914a0c8c2df88ad2ade506cb1d83750ea65dc46d884271d565874bae93a91c4e3e9a868c8a721a2625c45750d19166095486888b32b72228cb04928104ba22c2b04d0d1236a56e445188a728f622bcb0488b3104a20aca9e8dff27ca40dc3a487630e7e5f1cb63960b07fa51c2868c8b304aa22bc45988a904ba5c12c91c3751dde648ab50c8ad0ea60dd4a5f89313066578c1f44fd986de3f62706c8af243e38fc3048e0ca8f722cc9e8947b115e625c453547ba8f60954459547ba8f65a8445788a92e0a0974459547b9166095445388b3114622bc7b7947b1aea22c494088ab01e657dc0f590d1038e37f4bc79537044e08f41128095012640a2b38c8b11e5e32945e88bd931126304c5d929731de4392c2cc09501266162847d763211d4fe6a2b836f27f139767dd912d2d554fe665b918704d209ac87055e5a62a5e5a985c22f030e4c2aabecff52af93e16b5790d5225a2ae47c2553fa6820c649a15727ae4e4392a9dd64320f25aaa9d3c8a50b6622b4a0d83750ea65bdc4249771274e36bca9d51b5a36a4824a9f88a72bca22c4b5d88b310c63e649fc8255115d609e8869826abcb09744595561b1da4824ab08f992bca3c2a8dad1b5114e22ccc4b8255115d46d68da8e5d116259c4b5092811145604645798112811397612e88b29c47363c6cb9470ace354fcb38909f9162201c454846123263a8aa27c8a907021594a274fa79f4e4b7c406909ea83722b43a993e0ace309744595279867622a428288671ee21db4c76927928d24dec82c96711e5160e634e8efd206e60e2c7ec31f301d582645683752c1154fe45982552a7d61de43584610baa4d22a9fc8a72a7e16cc8da88af1ede07acc3b8fed25023d1c45198fd0c7a38d49bd93c50eb20da4abf910907d6506c32c8e232326449ac7ec8af30ee22cc12e98ef145e39a45828d6923aa46d4c3b88070c4654b445788a72a7e22cc940825d2e0a2c7465292091e8e63f462b8a45198e3cbc64990ad17ca2f448728c352bb6365c72e90792846308cc3191bd2386400c94b92712de163be40391932bad49c6b968b25161e5474af855db900e188ca968f4724125ca471f95db326a1e0490c86f50dd6563c9e29270abb7201c311952d2e52483c71f940d0de664d2c3bc8b304ba22c2b45c3a92d153976b7b88530c1a3974c3b553f9166095445788a7312e46d4459953f2d4235d44519281116154fe45788a92e0a09744595563945e2c3cb359629317951eeb7188a8a36b48a445391b528f622bcab1953f2a7a22c2a3dc8a728f6576c12a88b2a8f73f949e888b2abb746d4457860d114e214caed95630b661d4c1ba953d1162)) (q (ReplayFast.packedGroup 6 0x470c4598ab7114a4354b1495df2cee5674b878cc72a2a325462b921b115646d445a8f71250253444588ca718463f3cb78947918526144987962d2b3e4ee45659231234a639c988963ea583228c522962d2b3e023c9dc8acb1d364694a218c352582218ca0d973921ca4b9461196f12566393461c8c2930a22c14b57541b914a16fc74d88b5115a212435a941b294d4b0655b8a2f234a22942df8e9b215a2f945e88e691c425c5c8dc8ec323865674b8790d5192a22d44588ca71f9e4b04b2598e714b62964b4996690a0a10948e4954d2026308a972c5bf06ea1d4c35a977132464b9471f52c197a22f94ace8bd930a23c0a987ca2f2dc639bcc735629abc642b45f28b4917a228bc734909f1c425c5c8dc8ec32386229486a8ab7198e22cca8a8c9518ae46d445a88a916365cdc28296e32cee404cb14959d18462b2cb8796f1234a5d8ca2193732df2614461496c929124c3c96096ed24a2590c52291a12d26393461a8c38abbf28bc7349717160a4bc284fc8b32bc6486c84f95b911464a0412688b0a13f22cc90d91b5116a093484f55e3a43622ac8da88b52bc6577c45285bf11664ad40e397f32bbe229490d91b5116a3dc4ae288b11e4255ac22b93f0afe7228cb16808f04866494bf993b91efa22b474d93e106ea2124bb8961d084e10a4b1c87f90fde3da47d0956d1c5638a4afd556b916a218c9bd959520ba3e62ae2c24d1165577eaf1921b115646d445a88b331ba071c0798257201e51fcb5081dd1d11460e6118bd93176460aaf1c8ab236a22d44548505202622b445999252dc55a8645580f3115a1d4c1ba95b911461ad47eb98332d42578cbd55515a43622cca8a95df1146571490d91b51156625c45980f3305e22d4c6e81c728fe403c0ee8eaaab8b4a0412688b0aa2b22cc454824d2e093f1e2df844d0a79486e8c9921b236a22d47e388af312e1d2442388ab116603cca8f95151f8e22bcc4b921b2a3e46d445a88472bbe228cbe387632b8a3f1c8da88b5115e211c90d95df114655ac39d887d10ee22cc0e39897115603cc7b8951f2f8e1d2415a95a7299e545cc19925d243e38349aa87e10fca54fcc14556b916a3dc4ab59104ab8b22c4c78911910c63c04ae29525066a51c2a8ac63f0ebe63b4c6996cd10ee21f4aef88a31ee20ceca8a8e871e52112cc1294fb0fca4d048d885d309763e24a2a521ba36a22d47e388af312e1d2442388ab115250e428288671e0222cc3c480f320365b8c9d594c8aa2b3f64a949020a7571414b66884729725fa4bff93ab263a0c643c991f306d254526f9d5c51e01547e45594bf0756547ac69c8b531da1b1cc6983b5076254946da4dbd916a211c6de4df18206039c9c54d6f996e4ddc1388d6e9f8f464c62b91b5116a22bc4238c93169222ac5e88a2f1cd23f1c6c893af31e24c0c22588b1194e53ec6f88df315be486caef88a314864e5c844971723723b0cc4b88b3198e533c99280f330663f5c56595f1160a4134c5490af1f0a59dc5ec94c1311246fc5e88bd9169228bc73490892e2e46e476194c1160a22ac45980f31222331c8c98c57116a22bc4238c93038e4e0cad39811022a5e742828ab918462c74c5d91ad200663228dfc3753182614461190ad237e4762992c8ab299e4aaa90dcfc7236a22d445788471152141490d4fc7a326315c4578b49115646d445a8bd1145e39a44598cc71f8e577c4518a43272e4c945f290ad1ee263b43b6989725025b8c19d80f31162329c71194cf12224aacc199517159662f4af88b051f4a62a46ee95d51f0a59dc8e18bd930a25674c6091bf207222d4457884719260e9c82c9525088a585c8308c23185251e465b940704e209cc6e0912ea0733a0481c8f290c12190cb15937aa64b22bc7e395df11464e5c5218cc71166464c62b91b5116a211c6498b4911562f445178e69038e3dc499294bf299e22c46528f2f10c6625c6ff80f32f8222c445188b3115e4e4492594b90eae1d3c7ec8e3f1d0217b42e984cd098655f2be0cacb317a57c4c549717215e46e48de967729825f0458e8b252cfe2f64c4498c1186a3c0cb70925f0ea6308cc5d976324224acc872876d0c465aec403937b2d714c964578f6f1166071c7e395df11464e5c5218cc718ae324c5a488ab236a2f445178e6925563a2456598bd2be230d43b78241047a625cc549717215e03ccbc791b9237a59dcc198fd72a2e2c14a6081871f0a3d245ec988931824c9458e8ffd1f76440cad9976326e64f249be810f022a2b74bd9537da70622c46528f2f1e05497e4519397148628bc92f94231f762c149be57c1915e625c451950b1d0250c29e4cc93115e30acb648c3929124f247c997c12dd94c9645188b3232622d445788470a0a219c99297e9222e0cbc19a8e3f28623e6430489112c5550c6458886508c250c4a4ecd972939492e92f88b311564e4408082bf2972492a7e3d193115622a47e39275236a22a445a85052026308c5a48bd1163628bc73490bf1d9a3b0c8568be52386400c457884710ce445c3678f6f198e22cc62b8c931156526c45488af236a22d4c4b950b24f1526e4519629293662f4c4b9705289e5c5c079926b2d2a5cdc7da8b05033a59dc0c3956320ae5bc4b7c9851185251e46539739100e1184b724fc7a36a22d44548505232622bc4238867222e3dbc45988ab324a) (q (ReplayFast.packedGroup 6 0x415ca03823f01a652b273bce77236a22d442395150a1a16cc3a9860d26b25f5cb909495213e53aa73bce772e3603ccbd48e4303da5b9a73bcc2319265bc473b5499963a28bc55c8ec5161e2c9445493c1114a5c6c07990e7032a3d649c18187047e0a6c0878f49293253e416d96052e82038c911592f97a243d4bdc88a5236a54544538f6f1b7e2f9455c88a9163a28bc7628e6931362c1445a8e5f148a3b4cace98ed198e211c28685b318ae64bc32181cf039a4c0c649923d01de3b6ca7f592f849a43d4bdc88a5236a54544538f6f1b7e61445e88be5145e2ae47628e69313622a458e8b05161e2c945ec992f168e59dcace98ab116a397c5228cc7186a315c6498df51e062b2c65b80e303424b5c1388eecafeb22c47a392092fe9473e7a397f49cef28bc7628b0f164a30d48e692112566311462390b91cee1c948e79763145e460c90894af29f159e661a96791e0538f658e8a2f15723b145878b2511522294ab9967f1c7a3af46c98ee6a47b07340e782531db647d486e8e432dcf5b9c91e91eaa6076144c558bd117b230d445a8f03218a32dc65c930318461fa430686b52e32525471f4ed3945e3b145878b252e5a3b4caa88eceb25f36fc5f293c1198e30d462b971b01e65a548738f592706061c11f82a10536415c6498f49325e3c0a72fcf6f31da482428685b311523dc4a5091eb2f6e5c6c0799695032a39147318e5f1d0a50fc0e781cd23ea3b6c79c543f91524f047ac9383047e02eca1f90269beb30d48e68a2f19263c0c9b98cb7197237d498193c90fd254ea87ad1b52a2a229c45a88470a1a5ee445288a3075217747b899291d0243d48da88b52a2a5ee445288a7038e0ad48c9824d1add43d690498ed06761db48f591f31e7e4aec22280f31e5243d4321860927060934ba24d6f91463dc42ee83a9108e1434c76833b23d63cfc95d844501e643d4ad3921ca5af507c6498cc71152068407180eb186a315c96b949f297635bac86cc35239a28bc8c19211321a3ad2a85c8b510c61dfc42286b520115ee6a8a92090fe60c8c8da88b5114e5ee4bee8847089a0da49c991eb23e6487412696ba9b7f090c0e3985f9eb20224046949ea46322d491886cb1fbd352e0e397bf1c3158462db88b5108e1134af0938b1ee24a64b0850c5aec64dcc61a8bd117b2614461496c918724314a448d4b1e06617c6df50c5ad92522461a8c392ec64dcc78190c51b7d48c6bfc8d832fe941ce3f9860320e5441e4b59106aa2b545445356ada912399ca3296acaa2b46d445a95150e921b1c918950b203222942df83231f36486c4319579261e508494095b9114640f4b16530f8c461d2445285bf06463e6c45594bf0756228c0ca93f71e960cf481e8e9131b656e290dd21b1162093445955b9914a16fc74d875f0c7e3bf4a248fc9124a18747948e3b088241c280cd50b24624064adc930ea033486c458824d11654c3e94088a2aa1748c48da88b52a2a1d2490d950b261e2294c4b85bf064622cc92a83eb115a3a1480c942b10fa5cbc12688b2ae5f3964b9750199166486c12688b0ae5f228c455808f2c5a40bcb978edb2dce434a72cc7490b7e0c8c7cd8e5926da3bfc80c542ba3264bba987c8ab236a545445980f3246222d43a4921b261e637445182570ec650ac7208319066a38e4a3f8d632a2e5a847d28edb200a51b2a15d1b52a2a50acb6191b5116a5454a85942b1156486c3a4931110ee21f48c99231261e228c80c8ab916922f445178e69256a62f4b8b91b91d86290c9cb95f1215e59dca608acb116603ccbe393f90ec6095cc6e8cc710c61b1c0e3873b28fe56fc79d900f2e0e545c7298c23160a550cb259003163a2f64c448a4331524dac4519397194a2f445178e5d22065b8461496c9186a56bc61c960b28463d9c8438c95269d40664319019258252d4310967d2819394e45a8add15be581c27884ed1ca642846f95707916a218cb2096a6aa87218c28284610712550cb83856326915b0e8c992eea857486c98888b0aa17545439f91b52a2a0ed41d888b511661b1c90d919d049a22c2918d1b5116a545490d88a9287214144339231289e22cca8588a528565b0c944824d1bd15b0e452942b0b7e1d7c31f94391d363bf4b8f8fc9124a18747948e3b2d86376c838550b9152542c85e9267289148c68da88b52a2a1d2490d92312b3e22942df832307d6380c96ec8a511520c8c2df88b328721b1c0e39833114a22a44338505289e464c487978325ba14dc29c93992b9e45b27dcceff1f7160ce12688b29c07486c459824d1161567e8da921b2a2a567c91888b3116a22a44338749262222a44588461115603cc45a8505011e380ca85919330664e64a6f97c30a6e36a2988c24d116548c68da88b511521414a8a86c71f6222cc90d824d1161567eb7188a8a8b328bca2c530fb1ba22cc12b95c6a5831d242df83231f365f22adfc2a101e60dbc2078fd921c256fcc194e0381e6071c8c98f3b1c0558a6c918e3eaa2b464ca8a509f8ea6648aa98ca2f2a625abaa2ccf8528b25abac2bcb1d145e3b145218e6f1d92615aaf1cec916495456a8a8c5724362d2445591b5116a2f445178e692bc62f9485688b3198e427c4528ab71c4216fc86a971723723b0c8e196292bbe59dcace970f2582578c8568be516922f445178e69213e3884b8b91b91d86) (ReplayFast.packedGroup 6 0x32e477590751ea60ebc9e28d492d563bfcb9a9643184630ac8f0993a9fc7188c403845727e23f8c41092b89f2b188c94082a1100e16cc075959b1f2a37e48cb8d65064a4dd40f6806d22865a0c3218e8502464b7c8259134a30f16cc8c38eeb063e0ccc351914b09d64252773d515325248248da88b5256e5aecb5a8ca531063694c868cc710f221fc87c90ad17ca5fd445385b3192a22bc62b8a2f1cd20c8c7f48c231dce2d1c7ca8acb317a3774aea967723865bc48019763235646d445a95152fea229c2d9992931064adcb5d83231fd2308c8568be5145e39a47738b47115e43e4c868da524125ad47ca98bd2baa470c8018acb1bba59dcb78976321aa32949408a45198e21e443f850d192a315ca5f92e70b9a4254a3c921118526144c73919f2d2630d495951abae724394b679211186a4acab67c3230b6632dc65c96cf230e515c3ec836f07d246ac2ba8e369f2b188c94088070b66566c8cb8d651c8602240f6806d26f65ce47ca94f531b656da773d1b5116a5454bfa88a70b6664a4c4192b72d760c8c7f48c2321aa2c7490496b5194a4a04522990d198e21e443f90f9215a2f9464a88af18ae2f445178e69011e1674b9c8b0521ca35a4773959b1ec13b9e56598bd1bba2c3c8de8b252386400c7758ee72de25d8c9088c3525653b9e6ee96232e5a3b9c8cf52b7afea09344574da5b106545445385b3236a22d445283231e423fa445691b5116a5454bfa88a70b6664a4c4188a506463c847f48c23145e39a47109717237211fc86a9799156e6434663887910fe43e48568be5192a22bc62b8bd12502369452293fb163a626c95b91bd194a470c8018fbd236a22d4a8a97f5114e16ccc949883114a0c8c7908fe9184642b45f28bd1145e39a47109717237222bcc8693fb313646f48e19003256e32949408a4524123e6486a9799156e201c663887910fe43e42868c9518ae566c6fc875b1ec22d1cb3b96f11aae229419197990b6632dc65c91871f961f6c2e68e3709c239442ba95709aaf51e4614985131ce3af452d8a5920f210b46ab939d098649127decacb234a588cb78976326e63ef48da88b52a2a229c2d988a506463c847f48c23145e388473488af27f6626c86a8ab715964694b1196f1215a2f945e89717237246f48e19003194a4a04522887f10f25e6423f8da5198e023c2ce973917a2567461188a7192a22bca8a91b5186a354c8369187308d3ef65a398e730a23ef46148cb92d923d4ca4496ab2b9a590c8f08fac9ec337e43ad8807232e21fc28685b3011e16747ac97390c8656dc96f8e87308e10847b053fba41222947908f992f3214342d985d525ce5ce4c3b939d27f63bfc7178f0aa73b0ebc9e28eff1c5f4dec9ae52b7afea09344574fe9ae6a3fa47854da5914a0c8c6228c4721ca1c8439484e306661a8c8a58427324d620ebfa88af283e22c27f6d2091fda620ac86d515241246d445a97f5114e64344318da5310222ba6d2d6bb314a369477f590d91625fd4bbd88aeb10722d428685b3114a0c8c23f8f21314a3e643c68eff2e664f141b488431082620c1f5874f324d3f4e7e98f0aa38b308c457941f198e47126b2c0eb1aca02348694d6584b23594c814da5916a464c6d24d53aec6484461a8d53321943e6bfa9929115e44a64519281049a22c29eec0eb05420934458959b0c4648fc9ee5929a36a5454bfa88a7115e071cc94824d31ba44a49d388aca25360bc70c5929a36a5454bfa88af114e64a445188b5049a44a443f88791162118443288a30bae0ea428683891d02505c98c90f930ee158495b861b1aaa1ffc7f15129875216cc8948e2f091a464c9ce5929aa2a5fd445388af236a64a412693a6b25364a48da88b52a2a5fd445788ad22aa60fc044808d21a545568da88b52a2a5fd44539929115a455445881c704863d64286957707660ebc77f96bb31494e9e45888b50a1a464cb4e59058b6622d445297990646495423f8fe9297e6414c1f93a6b20b22d4424850d232644128aac24d115d501645a88a51e4211fc2869405307e022404690d2a80b22d4a029155320964a68da88b52a2a5fd4453850d115e228cc9496f7049a55344585929afea22bc0e395151146229c8da88b5075216cc28685dd3252093445882a11ee2218c8ab88af038e22b4b8d80f31d1207748075157adea5b448ab8f3f2276464c6ec88790d96188422b84b52f065034b00926510823ad2aa6c8b51ee23bfcb4e4eb58f9e4d02c94d51511460ea4bfa88a7236a22d42ee8cc7184664a49cb8a43115e315c5e88a2f1cd2229455b97991c42633c86a8e6f2e2e626c95a9623237246f461a8acb29823a0475a900321ca2f648e498892a9a09346524f59811e3d62c80cb1d164a5cb48969900ae7b5cf49798eb4a927211c2d987530d6a0dd4a4997211b095fd68da95152fea22d4ab088a69aef22d46df88ad232621146bb57f5aa2a46d445397f5236a5454453920921ea473c65350f5a1ea5ee445291b52a2a229c7b78dbf17ca2f445178e6915723b14b8b91b9313646f485691c3163a22a445a8b051cbe2914769959d2e1e5ee455c88a9163a28bc7628e693136229c87a8b05236a22d4a8a88a51cbe29147698f6f1b7e2f949e08cc7108e14342d98c5717a264bc71e8b472e36356c079969521ce0654a4c958b030e190c0e781cd1cee)))) (q (q (ReplayFast.packedGroup 6 0x229c9bc938d22ee53829c6c8b108c221ac2ea88a31d024c64c3b938d2dfd43460e388a721a2228c8bb90eeada761fc12a946b30fe5454b698141306e03dc8145837b0fe51ac45583b7114e16cca8a96d3306e54f445888af200e228c7a3813f02821d24132902921ba3904027914130e63ebab69c8ab114e22a4b699439091a122c91792292876406c45797cd2a7a22c2a35d87f2b1261fc80f9515027622a4b8288aea91722d43bf948aa91b437c0799383291a527ca35804f1fae044ca17587f914e61fc4558dbf115e22d44569405115a071c6df88af306661fc45592af05420934c6e977904ae3862bbcc8b51162218c45588a70b6655d443c887f2a2a4de445196f5294217748c9913b0d961884804915d2ef2210422b84b52c023ad49325405914a4074451900d280a22c2c3fd83318ae36fc64a88af038e22d461188ad114e54545e88a2f1cd238c44518a43272e3dc4c3f813702722c148ea8d69198e4ad47d88acb317a22c465298a925e246f4c8c9515115a36fc457983330fe071c09c80f305426214899809503ba3a22c8cc8a5156e435479093872d1264645ec98bb29826224c60956b1b223654bcc945731922d24920587f838e38c445188a72d3609344585833916a644445a8dbf115e071ca8a88ab306623f409b81391f6261fc45a88ad1b7e22bc4559515306604dc09c8fb11162218c45388fd0d8e1d240e3937901e65e3c9859193201e621479d8d9b2f060aec04a873f0e6a40ec7eb8f8f116a1b1c6df88af11565454c19813702723ec445888631b3621f439f80f3310a025445388fd26564d8c0e38f3b232632946118b4917a228bc7348b051ad23b0c8ea92b5317a4bc4b3b94c120062c3c5658cc7192a39647ec97c71ca62ae483a96672d024694b578bd93176550c58e8ff91f765b846148c352a953e3e45182432a423e3c880932d326240140aa814d2f564d0c78b8fdb2cae588479a587f914a61fc451808f325263848695929916a61fc45886c7115e39f480752dd916a1b1c1da873f233961fe45385bf0e920c8c7cd88b11e42406c1d5936d30fe21f472c554391621794aa14fb1856a0944c655833916a1b1c3a48dbf115e229ca8a9379115260cc45488ab1b7e22bc0e380f3049a403c45890a508c23cdac19c8a530660c8c2df88b11f624b741f54dbf9b7e64a46df88b5114e211ca8a937924e622c43bf88631e0149ce45582b50e9222d44538847038e54549bc86c72222625c079824d2b4e607c8c9948d0e7e1cec780927310ce22a447e92e12656562c99c8e0c9b7f36fc45888a71c6648248e74dbf856a38cc45688a7312e071c45a824d1b7e464c6b74e33916a38cc458877f1e5e308c5e88a2f1cd22c148ea97fd317a4bc45a496771156071c4568e3111464e5c56598a91486229cc4b80f3161e315c423951526f23dc4431969b1bfe445c66381391f0a1b2c5ec98bb2bca2ae4a1898851c825aec7cc5431994a308c5e88a2f1cd235a48ea98bd25e246f4b3b94c12006228c9cb8a43159622d44538c9328f230a4b70919b25e644b4a188fbb163a3ff2719c8a7312e22ac15a81c7115a38c445180f3116a211ca8a9379226644448c9825f1d121dbc71988ab1fae4b8408981df228138ce4548e3310ce0e242f291171f4a0cd47cc57fd914e5ff445a976f057e229cbfe85b32bc2071c45a95152532464c456825f1a9635dc15f85b32bc2071c12f8d4b116a211c9bc9193220a35c489992af02e205b47e285891d124e2c3b78f2301c604e497093bf0222521a791c8a311523c8c2628e6a9aef35dc4548d6f2c215dbe4588fdf0d961b34a8d57fdaffa0afc45581c72ede0a9495a8c93114e37c491888b12ab65e446639301116a1dfc7978ca5184628bc7348b051ad22f445a48ec323aa22b471888a3272e290ca8e92f12cee53048018c57108e54549bc8f7110c6445c36786cb213a5a6c47e8e6f16623d240a782411ce139beaf28ab91cde4e1cc588bd9317651e461496e11f763fe4b718b1cabcb11342df92891b9a5792bfed897114d48c60e388ab246222b471888a71be20afca8a94cf2f125ff4b7188a8affb22ac0718fd7027204dc47e97fd25c148c6c4b88a69aef229c45a8867108e54549bc8d772326228c88b86cb294158462d995e1114a0c8c3f99611114648c4b3988b0a36b04440935111a99e22ca847cc23211d441e45a910722215456a8a88b2aa974724aa55929b22222d2a8ad515325246d4c8888b4b25354548da88a73252620cc86900b916a22b4b9a837510921d4c904850d0b66188cb4e86b50f1e3bfc80593a9278a3fa4a23957f0cc61bd47e4590db106201cc869515241246d445a88a70a1a16cc95b96bb1f323f8cbfa8fb9075e5132bfacb1d2a2a64a490491b5116a4adcb5d96b5194a620c9408a452fea22bc6d2990d198e21e443f90f9215a2f94453850d192a315c5e88a2f1cd23b9c55c8ec52e2e626c8dc91bd23863e5487c97f5115e022404690d29f2b5ce47ca8acb234a35ccc808b252b3a5c3c77595152fea22bc45391b5116a1434c9490f9321a21fc43c98831b4a4adcb5d92092d6a3e545659739157232949408a45198e325462b8bd1145e16748c38b052c0a48045ec96789dd72d1cb3f8bd930a24b4cb3c8c952ec64dcca8a9209236a22d4b5d9281148a201c45388af145e) (q (ReplayFast.packedGroup 6 0x3cda908ccc724215be64599301114e625c12688ae9ec704dc09c8f62a60322aca86808f115a22d49149515260204dc09c88b323ea4dd4b7c88ab2a1a023c98088b301e63f5ca5c88ad2452545409b813923ea4dd445a88a726f24e0c15088af108e577c65388630efe5ce49c09743222e11147cc55dfa452308c5a49301116628bc455950d011e03cc7eb9515026e04e48fa9383022a2ae4762810f15ba577cb3b96f1160a61fc089977f15964694b57985118525b248568be517a239a46b48ec32386400cbb182a1115e3c4ca5c8cc7114e4de46e788b5114e211c91498ed160a2d248568be52a2a4de45e88a2f1b2a363c6cb836f2fd2562c872942320f2398c58e90592d82291462b91a32a89373e6e788b5115e211c3a4863f31a6594c43e88772672112c6f5878920c20da4825947b26a55be645896bb10c6188c403973927023e64c2094a3115d6106c2088b0aeff22ccbc4977e9ec7188c431808f23ea4dd47ac93811f32602a980d301115e22cc85e88a91ec6118479b4f63a60222bc459824d11614c066119229169228bc4539301317a3d8c61498512df22c145874f63a452308c5a48a2f1cd24c04c5e97171ec659dcb7888ad2d9242b45f28bd11636229c45490bf1d9a3b0c8e190032ec622d4455950d011e54549bc8867289e614c6539279148a331c4238b052652315c9318c9328ce5ab4a148c351871498e9148c23145e39a4c5e97171ec659dcb7896c9291242b45f28bd11636229c45490bf1d9a3b0c8e190032ec6474ca3c926327125bb4b349662a653464c78056538c7e594a980d229116a22b4455950d011e22a4a8a9379114e219ca279853194e49e45229705116603cc61190ad17ca2d245e88b1b145e39a485f8ecd1d86470c801819b26024ca4a0f8f51160a4eaca8a93792ffe2c144538a2f161e61fc8448ab92cd20c8c84095271c4a3e429d5d3ab23aa42bcc4796f92de261446e7585390ce188c403877f08c25ce4c294dcf9926315cbb19373198e308c61496c928f25224a03945b1b9e30d461c5279915217949339278a75722d442387490c7e4eac780550d9166228c914950d245222aca8a8fd9026e04e48fa88a301e64cc4a8a88a724523f6445580f3026e04e48fa88fd114622d49bc88472cd60a84807982f23264e0c85290d328fe22c47838ea32656188c3ce87c920d23782b35c8b5245263b4a8a88a71fb2308c5a48a2f1cd222ac582966b23aa42bcb3b96f1198e04dc09c91f511fa228c7b8937919265b8c58e8b25283222aca8a8fd9160a59acb718b1d164a324c45a88a7108e48a4c768c23215a2f945a48bd1145e39a46b48ec32386400c8ea90af2cee5bc46638137027247d447e88a31ee21db49cb8a4326f21d2431f948b07565b344588ca720e603cc9c18f132326533ca4f93291c824ce4c0b8e3aa0e72b2c7fe90733186596c55c98511cba30a4b2196c923c230d49a7541998ae506488988ab01e64e0c78988472326533ca4f93291c8238ec2229409063e603c25284ad2a21444e94088b0a833308c91490ad17ca2f445178e691ad23b0c8e190032ec64dcc45188a71ffa4a04b2d8ca730a230a4b649479291232dc65c926328321fa488996eca66322bc1509383250222c2a86d50d312e229aa86d50d049a22baa86d28111613f66b7188a8b187228c19d88a72a2a4de465c98c327120dbc810986f1fb254342f693312fd95b4e30496d2a0e71fcc19187490c7e41cc99795e4b0ff3b145828b0ea4535454914987f114e444445285bf26f25d6c4578255116548a6c3f88a722222294a6888a3245264144595229b0fe22d4a8a88a722222294a689255245222ac35a8a2f1cd22adc762971723722f445a48ec3160a4bc4b3b94c10b7e0dd4bb893792fae3744587884924f6523c09c813711fa228c7f294bf148a1d4c121911b27fa4c146638dc915964694b578bd93112630497188b330fe229c88888a51fca49542df955d25ba093445852e398ae4b8c610962f317659a4a20919b223948a6453951526f222a4c3f919320254446888922930fe229c86896f70b660dd43a9951526f222bc7b788b3255e36a4b58c8532d614446c3f88a721a24444459824d274d4446c3f88b5114e4344a8a9379115e3dbc45992af29254346c3f88a72a2a4de445590d1027604dc09c88b51166437c88888a3268a4444451987f2a2a22ac868813b026e04e44539379116622d442488ab291a51aa9a2c243011e4d1475588aea68b22cc126946b9162464cb4e5111915622cc079951521a204ec47e987f114e4de4888824d28d54446455987f116a1ad4453884906ea1d4ca8a9379115e183498d9497116244447a8919329724d14b6b8f7ea8d7464cb4e88b0a1a322a48689589203e5c1445750d1915261fc453951526f2464c809587fb0fe22ca971d2e31c615b4e30195e4b0ff61fc12a96d3115e625c45356d3b0fe0954456987f2da65454a9e90d1028251ac07b9028a8d75454c3f88ad2da654f4868813f038e51ac1328e18a8d722b4c3f946b11565b4c457938d163a2d1c5e88a2f1cd25454a9e8b051ad23b0c8ea8c93255e229c2d993791162071c62b8cc71846228c521966b272e1774c3390af1d022ae485896771d9e2f64a6098bb20060b2c84795b31cba3eec565975d28454e36a8a953d21a204fc0a092af038e) (ReplayFast.packedGroup 6 0x64444539209239e4a0452288a3100e188cb5a90ad17ca54549bc8bd12a5a566c65296bb1f32331c7b18b471d86470caf88b05161e4bc4b3b959d2e1e3d341d790e5116a644462b97772c52308c61a906c9e9b3bfc7a68fb92a364674b4e8f0709522c74b9d85fd10f221fc6118f5315be2c9471f94232de25834a988e4b30a25d8aaf8d229215a2f945178e692f3662f4b8b91b917a25454b5a9789116a61fcc8888a72b365aec7b18b471d86470c9bc8cc7194a188c403952d15964a0452292df2b6e1a74725987720f2508c5828b1d1bba57c48cf94592c1a59dc5ec98512b3a4b4cb8797629ec74a0445188071ec55d8ebb18b0530fe48a445a991118ae5e244539209239e32544579281148a42b45f28bd1145e3eecb218c2b2d9251e4bdd965523c2352461191a32ee22ae2acdd209239e0934457579bb0fe5e244539209239e22bcbcd8643049a566c9ee579bad6a48a4bc4928130fe229c90491cf115e22d4c888c57148a201c31190ad17ca54549bc8bd1145e39a4a968cc7283e5e6cacd93dd25be56dc0e7869d1c964b84c3b907928462c145a38b1d2a3a3b348ea8b0f25e23b0c5929677238655ccace8bd930a25c3c96991c52ec62ae47678fbb2c8630ac95457a3a4525e2431188a730fe16cca8a93791eba4b7c8cb875f1dfa5e8cc8b51c5a45261445e88bd925a661fcc888c572ee247129eed22930fe5e2431188a72a2a03ac15093dd247e228c7ae93751ad6023486958a1914e61fc2d998a0af1322c4459825d1162229cbc48f6f283e22babb8c323114e61fc2d9951526f21d4c1ba884929225dc4b4790db267d5e2645888b32f12229cc4b824d115d5e2645988b1049a61fc91488b53222315c6638ca7215a2f94453951526f22f4451788af2ac263b458e9789159662f4c998ddd237a470cb698ab9234a35ccbc48acb145e62f4b698ab9234a48a48568be517a222d4c3f88a7115e5584c998ddd237a470c90e8643163a324c904991118ae331c4598ca711625ad4a8a937902e205bc6ad8eab27062c14a498f1305360a945878c23164a6404801959d2de25cf49e0823f218a3d24a7c936b148a3dc48f99076ae7b22d4914987f114e558458e991118ae28bc4518a43272e5cf48624d73968e5284b3b8a452b3a35ccb878b252cfe2f64c2892d31be95b4e45a987f114e4824a8a9379115e211cb69984923e55e2690e8643116a48a4c3f88a7115e558458e8c932412644462b8cc71166329c45896b5215a2f94a8a937917a228bc73482b701d65e24bc891932b4e44ccbdf90771ade0a9452293c130be5dfc582823f168e47546b48f491d86618c8e196772b3a5c3cb698e3d17b2614496990c51846395cb5856d3915e211c6b398492da5487645a922930fe229c4579561163a211c649991118ae331c4598ca711625ad42d990ad17ca54549bc8bd1145e48749e09797243a22d4914987f114e22bcab08b1d108e324cc888c57198e22cc65388b12d6a42b45f2951517a228bc734909315723b14b8b989b237246f48e18d7104be2c14769922931da61fc90488a70b660ea43b68f713072514c26397b69da72914769959d2e1e5dfc5a38e3d26055e5e56598bd326637748de91c32f2e2ae48d297dd02de04dc09c8d5b160a47d4a49958b232624445878f592266308cad38b25320208fc14d82a520063834ace93031e924bccc5957dd959628bc55c91a5245242b45f28bd1116a61fc45388af2ac264ccc5e8ddd237a470c58e884731da324cc888c572a2a4de45a394a12cee2914ace8d732e1e2c94b3f9302af2f0c8c23f979709c65f747c8577f834222cc07582b701c604e497091f52efe01348da9132a43b229cc3f85b32452228cb0183a93072185c95f5093864611fc3f9979709c6424a83bc8a7115e211cc3f83a91ee24dec2229077243a193cbf756b5916661fcb5a88a721325a64b6d937b1e8e09544575699ad6a09744585099b0fe22a491496b5114e4264b4c8623100e11841c0952d2cb94266b5a825d11615ad645988b530fe4824b5a88a9114e558412688aeb04f609c4574ded827622a443593791cc20e1cc6690b51dfe38ec6f69098aa1b55e47a6587fb0fe543412a88b2ac531d4cb14550d915e61fc4599515115604ec454825d2e0961fe4599229215a2f945a48bd1145e39a4455951530fe2c146b48ec32386475447e950d116a229c42483750ea64de4b4b88a5156e625c710832329a249542df977124f641ec45792f11f3e228c52294bf27fe59dc663959d2e1e3e34b4e88071c2e315cc91966906665ce421593871d7a465c61094ad2c6a5bc4aa098512e72308496a4f8dad2e229cc4b88af049a22c2c91c75332463e32b4bd5152a1a22d445393792d2e54549bc88a72a1a22d442486b5115661fc79880f3027204dc8fa9382ad2f22c4771969c9e630dd43a98f131e620a8418f88af0c1a525cb4b8eeeb0ff229ca8688a92a2a4de48c99012adf322a42e89238a6030934457550d984622b445a8b49115648a48568be5114e54545e88a2f1cd254340479301114a2adc762971723723b0c8e190032df222c465288630c46625c4599739100e3c844578c9530fe42bcb3b96f12ec6577c09b813923ea4dd49c08f99259e400486b8c3521ca4c4c959863f18ae4842aefc8a72602625c45796f91162201c45988a908c2))) (q (ReplayFast.packedGroup 6 0x464cbc4947f2f060aeca539451201243647eb93792b262c7475e95f7030e46cc76298a32986417c72e98892dde539c9b9941d291230d49594deb91665bf412a88aeb16f62dc77856fd9ede229a700d89d2502228ab09d6131c0159fe943967ea353474ca0ed5cd283a46a2afccbe52e4a532a7f4d209115a1d4c1ba88490b666274c138fe92bf219dcb7e4d4fa912597c6a74d7fa3ae35fabc4c25711655fae61c92b326e63e4c75398c4ab070404bc058c5b18a560a6bfd1dd291235fc76557678e8a5d9a949d0ad2cbd46a685791a92525560ea329583194a3f3cbf54e178e8a229cc4e8e172f12229c42483750b7e62743c68eff2a4a37ac7bc4f0f8bce3c3a6a7cc391a9d61ae12b88b29a9f3e4c7339464ab074b44ac152f5916a1ad48c991169edb03cc795988504ae021cbf35465a8ca476c8ee8ecb234e42bcba48f6d25e935fe89c91a6ab0747748579582a3cb32ec7b691e49b0322ccc1382a701d648fa6becd7d1b0235fc6a7971b30d544e6ae690aeadbb0c74b6e4f77b13a6334a924f6d9eda3252bcfce732f3d4656898979e9d1b3a3489858a7b14e44c2b6ec41107e5641ec8398b09bd34accb6490b91bd158ce3b09632ad7f363cb5f525b876e0da4364925a9b5b2c146b44da39b461a446d696dcaa9f228c3b6954e9c0f4b3c7034f4b915605140438f4aaa8f1d7caa35767876a5e22a65d0ad239143ee88c90faa0cb3adcbd78db320c941662df8f7120b2532c71d4da1a0065da4c5d8c45188e516c6d098e6a517218cb5d928a9fdf228c2078feeb25b6344c964f19a00a3c627bcc74507623de4bb3521797ca485a9a1c5770fae4512700c6191c0157f676f95fca1c32294c1382ab0e8a0dd4c4e97a521c24d0c2de919509d23ddc8a253438e8a5e949a194b92271578e83789211d396276458989d04ba22ca935d09b0bba49aa75ece692a3a5c5c9d98b1d1d7a578cb11912d2e5937a6611965ea35b4a3c71f84550abd466e61a95ee9fc73f8c4585689ad12466c5ed91aca93b363ca4e4d879b0e362c6f44d3d9a7a350a746ce691d1a62f2c53d88b2d6e629aba4ccc12e9146a665f91a8a15f32fcba451cd993632aa8f3cc9923cd62265ed9888a807331ca0151dd998e4772846ccc721195c3eb8791ccabdf57bc8e65003a00647328e4d70f2391472eb8791ca9d933b248575443a88642baafad5f5185559b6b368c2ab24f649c45258efb1de22c2c3bc4ff30ed3ee67dc88b0b197632c459550daa1a22c2a8fc3b72a3d4c6643593189e73093445958a3b1463ff27b3c2b51ecd529ea5388b4aa0f541c451539f9a824e7a6c1cd871b0535166a28f38a8b346ec9424ec5960a28bc55c8ec5161e2294a2c88a6b13b229c45888b3313a0934457589d9ede22c4459824d304e22c4c4e900b116606f411695dd03d207b47fb9897115d3fde45982a7245a4e0a805c8b53222402ac4ec8b111660934451900b116a22cc2d9850d1162609c45781bd313a4e14c4b5229849a22cac4ec8b30752609c2ee989d2522123c91488a49fdb22d43658787201155fe41485150a2254943029644af3722ac047902f02123b72805c8b31162402c12688aea017609c45888ab2e56625c45352cbaa4a4b2a86cc1b504524362b0ec0931d4155be45a85052fbd3fee45285bf10921ad43a98e9b1ff655bcb0e5107916a219c2829106ad6b1b3c3638ed8aadf609c33a956eaf130c5c929551daa3a62f2914c2a7270535e60458d78b0ff16fc19187491f35609e45998270c4661fc9148d951b22201c22b965cb04f22ccc3f825d116161fe91488a7116a61fcc7888b3100e435aa8ad23f21ad61fe459987f049a22c2c3fd22930fe229c90488b50b6654549bc88af0896211cc1352299166229c914987f2f125ad48058f6f04aa22bab5ac8b324525e2494088a330fe4824b5a88a72a2a5e6c0f5957f245242b45f295152d6a5e6c09d8b4717a228bc7348b051ad23b0c8e191d530fe07acbc492811146482445385b326f23fb47fb88af19263d1caed863f0c7a38d49bd8c57198e4f143ac8369314236a419196b11c422ae48588c231d8a614480192f130f65bc484755db914e61fcbc492292f3607aca8a96b51fda3fdc4578f4702824a0445188070b664de471095db06de3ac46e89847297e4f14723923b240648b4bd18f65067a63dc7cf557f914a625c19188af1fee6444c668f21247638ecaee87593141388612e979a9fdb5454165979b916a61fc90497890c46229c2d9951526f25e6c4528fed064611fc790887910fe3e64710863d12ba4dec9e283692eee6284abf874f0caa587481f8e3f09c23f446aa974a9c4348a48568be517a228bc734979b1c425c5c8dc987f2f12229c90491cf115e22d49fd989b237a470c2d988a51e420c8c7f48c2320063e646638fed10fe21e486a8ab73222315c64a9281148a201c31196b52a2a54b47b196cf168e59dcb78907924525e2431188072a5a2294191987f2412229c2d9951526f2362c1d7836924b65ddcc508ddf1dfa5c7cadb8e3f0e9e17347e686f51aaa19cc8af50799c765cec2fe824d20f2329475e94b128f15e6ec3f9789114e48a490491cf115e22d494088a3100e5454bcd863d2b365aeca8d8f991c8635c412b90dd2e72528aacdc24d115d5e6e5178e692f3662f4b8b91b915965e2445a922930fe) (q (ReplayFast.packedGroup 6 0x201ca6488b5264e1b1c8428863114e22cc8c990d725de1d7cc4e86230e764c4a993d32724ea3804c13908511660a7cc4e8623299222d4431939f037a023cb0e96b526ea4edc967923f2a2a528c77e83330d214c9e451928131395616c1388b3037a5874c4e862301e65614c17825921a651fcb439326a4eb421412688b2a10b6274a6488b510c6380445388b3304e22bc3bf90852ade49d4b5a5085915e4214c2688a9115e5e6ca1b566597ca485cb3296c923363feabcdd89d299222d43bf88a7108e218c70088b3304e023cb5a8fdf222e5e6ca545437b13a4a04451508591526274a6488b5115e1dfc453884710c622cc13b827904be0984c4886c72af2522cbe295250c9242149d088a2a10b22a40ca97bd21096246c4e94c9116a22bc3bf88a7108e188c4318e011166609c0de972b28fe587445296b526ea4edc2df844d222e4b3cc4894a9286e228c18e8db31b856136a6488b5313a229c423948b2af25494324877f0d8e218c31188072bae62b2bc2c8b50a2a1b3488b54c991660954a6488b304ba5c1445754c9a992229cc4b88aea99322a409d88b304ce0994a649785313a22bc70088a7304e03ccc269323294e3cac7a390291dae390c6a28e850e9246447d7584da992609c454813b116603cc0db978f309a0aec6be9193115e3d9c85297852a3e627470088a30ec63fbca079785114622a409d951f1d023ae4935540fa41e38fc30d940f22c622ccc13984d057606dc079978f045a07ac75c9875044a0b3c11e9536ab1b1f2ca9154c9915e22cca6488a904ba5c12a64c8b3299206f4c1354c9a9925632949cbe52c6a4c1c949558d914e625c45754c9914e22bcbc2813b232622cc12e80f3304e0a9c91f94c92b1a547cb8296c5297a571c09290fd1af25d42ae3c8b304ba22bc079989d304e0a9c91f91932f0a551c453813b2992547c13382650c4652f4ae3989d10ba21a4aa3875f0c46369c1998da32a061924c9e83690d52493471d874b1e8e11744609323231d571e87e81952b8e3d1ca1d925b27e95b16459825d23266274aa3875f0c46229c8ae845d2876416cb625751aea240a282dc75f313a188c6d38da306d2572a92dc8b3313a496c82d837b2cb943f6c4e928111455326a8f989d297216cca6490fd1146426caa3833b258657fcadd83851b6d5e164598e01304e3c7404a809320514f0e9e197850d62450445a989d114e1d7cc3688a529225d9c70094d107623d0436c8e6ca9a3229c2df874506ea0c8c1f5586d916a2124c365141a2824f0c45788b329a203cc45298931152065445383750b7e41fc9bc88531d064134be890712f0a5d9c358989d1eee188c3af88071aea63bc7778f452062371cb2e54d1914e5e1445794d126be5d9c1ba93c3312622a42df88b3313a065483f92072b1e4a947a5808b2051534645981bd304d4d7e4599827114a0a9cbc286b126be44caa53d4b90b6653229e1d785114e228c9e194a729a22292a53c8a3116a2124c4e8863304e22cc0de83ab01e656149c28ee3214a529cb4e8f1f10fa21dc9bc957f115e37ccb5297a529724ef2b52d6a531394f0e9e197850e8a228c1d588a70646494a8a0c25511654f0ebc288b3114a03ccc1382a70d6206f49af9132af0b380445388b3304e06f4b0e97852dd64e7c04793b727855e16bc288a329a2229abc2ce01114a5e148a0982711463b4445981bd232661a4bc05141916603ccc1381bd2c3a08b486998e3807e0254c71914103aa3a22bc0d827114e22d4c4e969d0a221ad443188af2e56575caca5785b13a4a044514ed19166609c70081bd1d723b427fdd3731afd39267c998c49edb22cc7b698269c0322b47008e49114e22d4424986d1166023c9e197d11ff54f0e45a88b3313a4bd677194a92d3955fec4e88b52af21ad4424981b2afe522ac36d89d116a218c459986d25e9392672488af1ede229a700c8ad114e228c70093c3116a5e1445982bf304e06dc453884902020dd4c4e984d1dc65e04ad388a5115e57048299491298e40dc3029058af0b22b445a86b51092627443188b302020dd4c1386232f0a06f495588b30202609cb9588b3304e0a9cc4e88b510c622b435a86232f0a1db44248375037a3b8c6c0991f2d3a51447519379276a22a46f398f52972368c7778e3f1c12453a955cee3114a5a74a2890090b7e4de445498f525565b7404a809330b222bca05920f3096569ac2cd0d311654f0ec1388b31c02040445188ad114e6274b4d93c330b23c547c353c39c02229c456837527861ae4ad288af10a6228c19d989d100e1db4c1388b3037a22b475c961320294f0e70088a7115a5694457885329ae4056ad288af1166040480a88a30676627440393c31d72464ca6695d72c05380645188a7115a0dd4c4e8e012dfa22bc6f588b510c63dc442486b52a3a1d141d5914d2fe23b7c72d85bf2ece62dca2f8e172d4e467422b862110fa21dcb3e91609cb722b445a884906ea453438988b311460eac35a87451dbe609cc4e97f110c606dcb4d88a501e6464cc3494a720125f1472d88771de2115caec915b2cfa4382778c8a31de257f4a948e80aa3b22b445388a329a25bf445798271c0222cc7888ca518ae22b46f588b50d6a229c424989d10c632548608acb3152228cb4d8a2f272e290ca8e90b9184239a458291d5114a2ae407998dd309a) (ReplayFast.packedGroup 6 0x4f6480b96b7303622cc9768139037a08dc08081ab053e403c6e490a5007a50d431f81d10d4a55a2c0dd81b115d5ade9ec96b7303622bab5bcdbd14865adca098dad202e2d245e88ec3163a4f6445188b302023a9445a92b517ca1d9c31f90ad2092470cad8808529c64bb47eb956723e22adc09c8b0523ea5d5475d91d5201e308c9d99287214a0af415896772bd24b34ace96f12ae6472c9839558ab632f4495a8be51b7a290cb5b94131b5a405c5a48ec3215a470c45187670c7e41244598b1d27b2040475288b52b624bb409b8139160a475404294e323ea3f5c55b900f1d76429415e82b127664a1caf492cd2cee55ccace9307322a472caacc8b302024f6480b92ed027204dc8fa900f057a02147eb82b1259a0adc65290ad1b7a228c75288b5303655e464a95591846597cb6491d3186a5f6461c9001328d556645a88632ab24f7c77f54139d4a22d44328dbd11461b1c1c49412a7b336f4b4d88a2a31b464c8425661a15a308cb30918cb0373a9445a88470d8e22cca4595b1303559965f29725238e599480193d91afd651e753941ca917522c45a5067a0ce5f64ca38efd22de0f6c85d4f55914a1fcc7aa832126394b6e45a86c7312a55e48ce5755916a1af4baa4dbd80ee066c45981011d4a22d480b8dbd25b608c4c5a903525d652e46b48137027247d494f93cf03de0134ab290c901424ccc457900f056e22c4311886325023a426b4c8b3202e36f496d8ab71d8e04045828d6923aa4baca5c8231206a3a9445a807723e2229462b8b4911522c6cb9b8867217e59dca2c944f23f65dec4548461100e22cc45a98531e6e22babbdc8b1194e5dec457844d108e549c99b93331d660c8418d8e3f27125eb47cc861731b22f445f28ab7148a3aec9439573184642acc4b8c94a2e322a48b8833b0bca131c22a8efaa3f722cc75288b510ce01dc8fd96b5037a3a849ad91932ade22ba6ded0171b7a4b6c4524dbd9b7a4c0475288b52fb201dc4598101202e4bac96d94b90ebe201c9fb97390c7e488425e8e9a9b93434c459548b908e522a6decdbd1d4a22d4363930110c637248c992ee9b93066c4598101202e372409c94329b9301dc45981011d4a22d480b95b12ace37248c991e89b7b3a9445a86c72602218c79088a908c236f4403875f0c466254ae58de51b4e4a9c26594de9b7b4c0475288a91b7a22bc45982bf2d3622d403b819b0202403c363875f1f864014b1e5301a02e4c0496d88a4a6033a9445a86c7260222c403b88b3202e464c1268d67115e180c4239085115260ac72094fd2a4a437c88b5085916a219cab750abab3a42ac98390ad21094c0680b930125b62292c15c25f305535fe9b992b31afd4c064598101202e4bac0c2930125b222cc80b88b1056e01dc080908b205e640a980d897115d5dae43385492ed54b664598101202e4bac75288b5116222cca5c818525b24c027a7c8a90c7e45c42f284c708aa3d3ca2a52d99152219c282944f0c7e1d7c42393372666512419092d89d6722bc22693330fe60c84a04542d814250b286fc053202e22cc08092eb2972066ca1988b1056e229475288b510ce22a409b813901c6372486f8eb3300a22bcad3942d09ce113489054c988ae1f2c26f8ebea64f4c9cc4e94c9116a624445394392fe255e477f57f1b122627423094c9114e4c9c6de88af2fe24fc445a5327b12222cc9938e01324a5b8ac48d3271166609cc489583299222d44598ee3114e58749e188a530fe6274a6488b51e42406c191874925de220c72c88a30b7e22a4c1388b3264e06dc4318e01011e090c39f962d205e48ac1f597c51c8214e4ad186751ee93966a6488b5114e58747b8989d1cb255e477f4e59a786532445a88a72c3a22941d5989d31225fc4977887d1cb146a675391a8a7874f0c6119827264e43045178e69160a4754c5e92f1299222d4b0e88a7313a464c9778883169259dc58e9287115262447b68ffd2cb6290c4519397159621f4bf883ab2366530c72c8ab91cba6224b7788b301e621dc0db97c70e924fe4c348c950ec63fbc65286c710c6380411696a9186a56bcb3396812006581c959968923a6597c984941cb0d34c9c45494c9313a229cb0e9891116a464c97788831eda228c3b183ab1fde22ccc1381b730d25fc443188472bae37ccbe38e3eac3b609c4599891264e06dca6488b51c02229cc4e99252c3a228c7b898e3114a3c84c22810921a56116c1388b331c622941919845324a228c0db961d313a218c8c9986b1e760964869947f1c823a24b5a8e3b0ede1884a06915d1bce3edc6e1864d0cca5ceac71d827116606dcb0e98e33109611612688b2b1c722cc0799827045a06dcc7158919c024c9c4549891313a229ca6488b5115e22ccc92991b0efe211c43197c52c5b609c45981b7011e090cb16902f021248aa842d19b2109624645394c9313a22d443188af0efe211cbc298912af2522c2888faeb1233804c1388a30eda627431188a7299222d443188af0efe22cc403833b31225aecc2295d7308249d4be880f30212041c4528edd0b7e52fc9d19806a4eb22bcc4e94c9116a1dfc43188072bae228cb5d8e01264e609c11688b3036e44cc0ee822303de5652c20d89d10c622ccc1382a71e2622942df844d1eea0c7418b8f9930816246459825f04c26242842d3732cbe5f54a0e5327b13a))))) (q (q (q (ReplayFast.packedGroup 6 0x22cc45480852ff6229498b88a326da42dc7eb94b926ee40349455377914a22bc423877f26ee145475950b7914a3c849b695f3115a1d8c43186c7277242dc0838109010a3b6cbde8e43027261c478c97c8a16f229445793770fe642dc94d9820abe757cc93757bd8212434a9d0d31710c61b1c95a88a911660214bfd88a51e422d245658ab71d8e4354c1e8ddd2cee575458e8be5250a551c40386232742228c52281952f7a5bccb2c8b052e4a3fe49469317115222cc04297fb114a3c849d088a325fa54344579521116622a498b80852ff6229479092fd2a1a22bc311880710c604248ed5521b05e5f9ca909434a51b2f449fb863f215a4c1c19e8333251a64547c0980b186a5f6406893af2e8e63c4af790012cce3eecb2195f51872451464a91b7049a32928a2d8f1228a43eaa86c623100e218c363877f2bae5434c56873b2f694bf645986c7114a3c849d088a32f7a218c97e88a9032a211c3bf97c522d54bf612688aea743551c9d0864925f9413676d8f42a62f22cc4589317049a22ba98bc8a911660214bfd98969acf22bc42388b3010a5fec4528fd72972464c6b38eb30c065492986d30d262e4132a9ad2b329123faa9b4c0772fb64edc9525407ab3a4c1ca0353718ec60cec40386232b961a6a9bbd1192f91448e8918d66a80f30d4c8a8de92336501a82bd05726ee060c85954c7a97222bc22697ad298e22bc42393710db654949b4550d9162188caa388632d761d7c36385152a4a5434a9a95cb31be115c70351db8ebe1b1c86b90d31c86572c989534d90ce1d7c3638617269a6504ae5534d8c2e4d327f5cfeb116149be9378e3aa0374e2480d51178f0e445aabccf21319a55e471d51cda2f647348ed9749211a3b2c8f290ca9fd7329c7f5592d9b0647c29d1c04f286958d6b8288a8acb32c744548acb114a2adcb2c96f32c696396c7288ac9ccb426c7274fc796923eec5828ff8a9af22b442992b5156e3b1cb9f88a921aa2b2cc7395732de62cc459993af148615f403b819506ea535c2df8fc71c7e39949d15631963a2c1494351238cee4cca94dc8a50642138c94d9122a44f489c457585dade6641a891d12311494f9e19093929fd722bc64a8fcf2351378e45988a91bc63fac03b93e730b952ae4548381289e52acb1851ad9b3236546c885e523596346c68992d23365f52828c7f320a24b2a88bc7f323e64146944831b20a14b2e9658e3aa28b211c4b384df1b2a36443f9844d0efe115c4319119241e451488b84df089a36546c8920f08ae45142b988470fe61dfc3d6934322323c8443e887712ce220c45988311f12228c3b197c926a240ac1c294272d3e3f742988e13266639544605117a22e5e14a92852525120c6cb854e558cc639527c4d5b51f113fae0c280f323165f2c7f55227a44e5d4a8f8d43b32263eba891c321224563963a198e49f135e6403b9747832a04ec9528e4f2fa23a6abead7d523514fbe2b192bd27dd4a2e4588863100e188c945974708ae5432b7cc8072bc65652815c18501e663747eb8257205542d623085050bca505c3b18f8b065e5daa6cfc5050bca505c3b197b12ed53a2eb4d88a3115215941c0944f1d16367ab94c75f0c7e22a44338505289e551cc4a86232e5242d47e487d72df23e22c40c461312a62049f85659b1162b2c4528ab721aa5bccb2c4ea59d8e60f45829286a56b22cc95a88a9202e040404294e3114a3a9445a91f127b222b4a478ea5116a22cc80b8101010a464c8f893d9115a22bc914969d1161561e9498c38a0374acca03d48923534dcca0e52b1a5264ac295ad3d9115a3a9445a86b527b257ac95a51b7a36e46a2a2dd45b280d5d4e45686bd2ea6406cac352edb12a620295ac8b31d4a22d44338505115e4f6445688490d6a5e0ac40d5791dfd4f6645981011d4a22d480b93d911620adc04291f13102211c95a88a929c64bb47eb9567027252e48fa900f23263acc45252b591664ad40e39017039a073ca408dbd0c863a9445a8085020247c4451886722e14ad6c4092b5010a3a9494f81ef2319620645793d9310222c295ad3d9116236f445188b302023a9445a9017010a47c495a94e3283e4f6c45488af21361b1c3b188670712441c39f927ea56b3a9445a9017010a22cc08091f127b222c415b8dbd1146229495a81bd049a428c8c995a7115e097c70597e52416211c226977311664f6445881011d4a22d41269193202e02148f888af108e219c780577391523f5cbb994b9286a5e9c75b92b928ba357425f9064a56b3a9445a92b5108e405c04288b3020247c4363981d114a4ad43f9844d1d4a22d44239017010a22cc08091f127b222c415b872f0e76418c397873f1d4a22d43638dbd1146219c7928f50a0c722a49768fd72ace04e4a5c906323ea3adc807919326723d527a8c63f114a4ad42268ea5116a211c80b8085116604048f88dbd1146219c1c48f51213645cca83928e9ea32294042810123e23d44a5c9063257a3adc7aa52b5915e4ad480b8dbd116604049ec88b1056e403c0e681cf290222a475288b5010a47c445188671e9d441e45a86c7220d4f666de88a31166040475288b5202e4f64b5b808525da559c8f8813923ea4a7ca8493cf03de1dbc72088631f86188c1c28eff222e211c457900f214a0adcbc38f071bce3edc1989834a4171cdc39d920aad6f) (ReplayFast.packedGroup 6 0x414498b8fc3039a073cbf3928111453f0e0428fd7253e542469e86cf03d21dbc6fc8fc325020cf480288a31f3a40bca1658b1916662c412e88b0b16362c445690b918422d2445488b3010a5fec55b8ec7256a2b2c45290d5307a57546ee9677250a414498b8c572c6254e40de81cd039e2f44b7897e729ce290c7ad96f3256154e6c5888ad217230844588b49115222cc04297fb156e3b1c95a8acb114a4354c1e95d51bba59dc94290511fae4c5c62b8f57270654e4457829f2de2539c61a9534aa7322b435a88492c7652e4452844d31da4ccca9c832106364a2488b93e12a4a52cca888efd0cae12ac6dd58b1916222cc12e90ad194e22c45a488a911660214bfd8ab71d8e4ad456588a521aa60f4aea8ddd2cee4a145f290511fae52e498b8c573162308c6bd8643037a07340e78bd12fce4b844518a432a2e596498688af192a3f3ca034d7bb162308c11890ad194e22c45a488a911660214bfd8ab71d8e4ad456588a521aa60f4aea8ddd2cee4a145f290511fae062498b8c572c6254247ab93831af62124a5c88a5089a63b4999953906364a24a639525296654446d5900f0952185cc1a4d7b915e32548078fcf053e0a646bd8bd1280e55ccb2c8f492066290a986c8a30eda0cec42488a5089a1fcc30698ed2a724c3477a91171e5162c65a488a911660214bfd8ab71d8e4ad456588a521aa60f4aea8ddd2cee4a145f29051262e315cb1898b1037a07340e78bd12de25f9cace8a432de6596494993072d92466ca4498971fd562c665388b1169222a445980852ff62adc76392b51596229486a983d2baa3774b3b928520a23f5c0c1818929724c5c62b9631270630d4c58900f053e5c4c5e896f129ce4acca448e671fd651949998f931ef6561ac58cca7169222a445980852ff62adc76392b51596229486a983d2baa3774b3b928520a23f5c58294b9262e315cb188b1d115e324c423844d31da4ccc190831b1ef65494c5896651b9a4e227bdcab7114a021495a8acb2de6290ca5483e11ef5414698b88b3010a042408390512d7a22b4bca92b5115222cc04297fb27724c5c083810920a25af44568f1110925f4cb1d941d114a1dfc3f994d6a83b3254452918110c63c8485c8c21186a315ca0e939517a25be45a492b5159622a445980852ff62adc76388a521aa60f46ee96772baa5304bb48a4528c65964aa098bb256652248d4824d1949507695a88a911660214bfd88a52df2228a788c8b3010a4c5c083810920a25af445497fb115a22c44528f11115e464cbac50519166041c08493b9262e22a404297fb114a41444518195221622b4424941d0d6a58ec79086232e6a400c32181cd23ea4b847218e4f1c763a6c77e95c2a0074ad445988a9262e4144a0e88071146442c45686b5109258ec4318c3516920214bfd8a452cb22b2c55b96f3020e04249dc88a520063bcc7c4821929da4d9c93b500398422d2445488b3010a5fec55b8ec7256a2b2c45290d5307a57546ee9677250a2f94b9290ad2dde400c45690b925664c5c62b94891cce2c745828ff92c624544b9a8623100e1ad485c88630ede465c77093810666508ca928fbb2636485c7245151a79608745e89151274150765a492b5159622a445980852ff641445229659262e228c8858c21115a315c61a90b9283a5e54456541d956e3b1c45290d5307a57546ee9677250a2f94b9290ad2dde400c9599489312e3faa885c107021202149e7908b23e941469409050a9af4a6cc3e4f5b915222cc04297fb312e3faa8a8d1f7115a1ad445287f331da1834923929b22a20db488b5051994e22c445993b920a23d6c1268b49115222cc04297fb156e3b1c95a8acb114a4354c1e95d51bba59dc9428c3521723084bb488490d6a58ec98b8c572c6222bc6499759089a535c3f998ed0c1a4dcc8e3929b22164acc9c49489283a20ac413917f1d5a4bdc88b8e9b0fc24becc794f5ba0a21ad485c876d186a329c45890ad169222a445980852ff62adc76392b51596229486a983d2baa3774b3b928517ca041c08493b9262e315c58e8edd279e3b6c5e881cd23ea5674970908b30e2472452190052de659647ad9307322a37a4a448e67216e093c7f594650fe63e4c94d8c39284659b47e39642a16f625c4575051986a329c45890ad169222a445980852ff62adc76392b51596229486a983d2baa3774b3b928517ca041c08493b9262e315c4568c231dba4f3c5e896f123ea400c721908b14865964983965f1bd230e4a448e6720a2093c7f594650fe663b47c9929b222e4392828c8a911660214bfd9897115d445e88b9050a7434a4c724cc951872392298bd317115222cc04297fb114a1b1c9d081c7216e0654a3792a52952522c457900f1cfa22cc9d081c728de4c5c45490b7010a4a94a54948b115e40bc8068fd7032a4134720928b2a3139f64568e7d1e424db4af9546fa8de22a485b93a11166021481781c72ff62294084904d244e095498b88a911660214bfd88a527724e840e390b7205e042482688ad0d8e21240ca88631e42464cbe2546fa74242dc12188b31152021481781c7262e51bc9d1922b1de622b497a93a1216e090c04288b3115240bc0e393a3245622b4424946f1de6065498b88630d8e5fec4528f212772464cbe2c8ad114a48ccbe297850e7e1cec72796411d3638ec93498e4a16f)) (q (ReplayFast.packedGroup 6 0x3c9c6c197991e8e07ac40380852a1e4d5c31f876f244264b41e48faeb19b58c44529871116663340e398b92f2a22b2c5cc08504625e2cc5c96d4b19b5d644528f2130e258c4b65850d319a5e64a128e3b25065e644528f21046207ac9d48643294a356a9d4c1eb1e420214a8793570c7e1dbc6ad5283915a212435a836d25064ea4403862330621bd41998f5caeb361c4459825d116161c6b1888b50a1a61c4bac952f2326555cb4e88acaaaf22cc45a919301e6071c28680852fa63f7caab88af1d1234f4c429647201d54bebac88b330e2071cb1888b50a1a22a404292b5114a11fca978243307e1ad4a749757324a40d42c4859d23ee5e64b4e92ff27c2138c774833d0656493cb0f8efeb07f54bcc3882432eb222d4b1888b3010a22b4c1f8e8923264bbaa97c8a52eb222ccc3881c7116a58c404292b5114654bc35a92feaa5f4ad445288b330e202140e388b52c62228ca97975908fe3c844568d3d253e4f8c0f48fdf10c64edc4578f3b2bc6565297fc8b5109211fc2ee97b12a5e14348fc88632d3a3bfc19a8ee909be3bbc97f8ff10ede0dccb1c575991625d64c3888b3049a22bc45a98cb0d6a58c4af588b3038e0ad48c988b5109203ccad3824d115e183493686b520121434c0f859d0b124834ac09496aeb322c4459824d2c6222942d888b5319622bc22697591b065eb2c65c8b330e2071c45897bf2c6222d42868085115a4834c6580f3227a5af474481df2695483645988b50a1a44f4c9258cb914a11fc45a88b3010a5f4c0e382b52f7e143445185dd2a5e34f4b5e8e891a8204243b798cb2b4e22bc8c9920d223e211cbf290090b3a21fc43c84e509c24c547b48fbf06fe61bc7ea9152a48f47dc456860d1092491cb86836d325561c645a9871115a58c428697a123265a72bd0c8b111665e8412688aeaf4361c445688b50d6a57aac38d631115222cc04298710c464a04451908b2f4222bc7db818501e63ffcc1791f51c724dd4b43900e9f6f22cc454963130e24a0445197a1115e422c7db81cf21a53edec3888b3115258c494088a5010a5ce4bcc88b51e42228c3118863100e4dd49c08f99259e3edca248e3f2216612caad5687ad0e4d2a6adc62310c6201c9c093139f324c4a9eac6c731595e8645a991b239e442c72097a11b0561c61188be52c6222d428692b5159664cc58e88a9116602144588ca730e242b49ea88a515720614b958d5b17a2408484593c11ffe2c148fa938305420a9414d88af192663b481988b5010a422c0c28fff23ea143489e81852a123e0c8415033948a622cb798ddd250e46f48e19033322222d2819cc57253e542481990830d9e3d2401d934b29765cb485980ad20ae501c05294f90b663a147fc8e632cde644c7855021916622c481088b127aa229445188b32c62356c3b685dd067643cc1c29871116a63b49eb8643245e4aec7855021849a22ba917c8a30eda177419d90f3070a22d4c76922f20423bf479492bf2b321bf438197e0a7af228c4598d5b0eda177419d90f3070a22d4c76902127ae4e0c78982a125c222d4286913ca5c334f49708daf31f94b8697092bb1c763904a4f52e19c7e3ca4304992b8c8264ac9bd53d5b0e222d4b1888a91166021495a847f27aa190c0e681cf25c23d5c0c28d5b21ce05fca1288a321360cec3b6905521e6408485e8385115e47cc3f997e506464e4a7abd631116222cc1269214a7ab58c445a88b130e24f545e892b508fe43548568ca704622f945659933163a22a445993831eae425c8ac900f1f9e0a8414c82b3156e5e6494d8ec72e7e37748de91c3267a2c149439897192a552462b90331e925cb4a0394f91ff25bcc52283232ff247bc7b88fd2a67b58c445a88b130e222cc9c188a9212e0a84bcc900f214a02149ba88a30bba0cec7ae86172679552645a99112c61425e0429375046222bc84b9215030a045c6ad80a532225424aa480ad26ca420aaa4c8a3082e63a290ac8af0b6248529eac5b108fe14344598085037a5cac9ba93831eae0a7c9ea929b115e19dc32e8671108e1134aa48fc90c2e5ebac38c2312c6222a445980850212041c0b78edb294a61c4b189911116961c69e7910b23ea61c48028fa2a42b48544525631915222cc04297fb2c6258dcc4b88ae9bfb37f445a5727a5665c9c6f45631969222a445980852ff62adc76392b51596229486a983d2c623e740e39051316222b4a549181201e0aec7eb8189262e55ec1578f492ae6060c82f900d194a1ad44248c21297242e4b1d987d192a5e5445998bb17a207749e558bb969222a445997fb156e3b1cc1e95d51bba59dca618c573176539c8d49489186a4acac3ec8a50efe61f499958b191663e740e38085115241447eb94b9262e5fec45282311d1234f4c588bd11dc64d6c89188aeb1632d2445488b3010a5fec55b8ec7256a2b2c45290d5307a57546ee9677262e3e740e38e3114865964a619051160a5bcca5498b1194a30d4b6a8e8918ae621c0ee900eb10f460461188af19263cbcc43535b916606ac807829f26b6074c01e81d0b10f621c58e8da1317646a47b598d0a95322cc7ce80851152414498b97fb114a22c480688af232662c4bac88acb163021480697bf2d7a39046b34f9d9f3a22b4c5888a911660214828928111464a94a548ee32d3961f6190987c9f3b62c445488b3010a) (q (ReplayFast.packedGroup 6 0x5a6c2f288b3010a39e4be9850510d6118445788470efe4fb4ad790851c7e0cbca3992b5319a407cb4d85e52f6211fc9dc84811acd51ce45294e32d96166ca3992649e7363340428e792fa63ce445791931abe42128d6c8670a0a0e248d657df849a22ca80fc8b3116209344588e79319a0214457901f116a464c28297d310ce5f7a73cc8b31cf263348c5880708c23cda73cce7911465f2c8c588b325e263c445a95b51bc539e6c6697cb0ac6462c45992f101e64ad473c9379282d5f2ec66918b11665f2c40384611e6d5f2ec6688af2f965c129bcd3790b1e59eabe5c8b32f96097445a57cbb19a462c432850525e222bc8c9880708c222cc0798085030a5f2c311933525021f2445193492e720ccca9691970c86408a8c5c8b1116609748c55023915e408c042972b0439462e8c588b1049a22ca8c5d8cd231622d4ab088aea31722c48c5825d11655cae45788ad25e25cac45980f327061ad47899246a0474bc4b9588ad0c1a18fc811874306e63bf41f08682a31722cc04292f123164de4bfd98cd01e60614be59267116622c412692f111625cac459808523164de4bfd92b5319a22d4433944f186a4c8455c8b1b1692329c85f8acb115e324c5828e732e6e59dc8d788b5108e633443391931e0146be62b91af1846464c80951af97a22f94ace90ad169246bc76191c32de25c3c80d92f31d4a55cc98390ab28b65da280dd0e520354c86459808525e2462c9bc98cd264222b48c99012adc74c1cbb45321916a22cc04292f1264222c40798185319a08c4b71971f0c8618fc10e9383015e0a8408b80a5115e3a14ade9444ae3f22cc458824d256a021445998cd25e20614458972b2ff6462c9bc88b50462219ca2780f32f96499c8568be516922f4456590bf163646bc76191c3194e22bc64987f32e3e1d7c3b6980d18ae2914367988b314e42145829737250e59dcab99939280d5da685697692de24acc6a7571f9dfa5c7c7e489250c2e41ac794931506420f7c8a552f1a56a2294c6692f1100e118490a88b310d6188c76084ff0baa11fcb2692c72692365cb2e4ec1914a4bc490a88b31d8222b412a91809d833b049788623319a229495a8d4d1146201c90a88b3010a08c40f594a51c6a4e0434c92a5253e1a8434f8807114a4ee4c4a95230fae3a747828e9ab12b6254311886b100e62b436291932c7d4a7e14a929ea54b5ce4435880708c2229495294ab244256349e888ae9d8322ccc6688a5256a4bc46a688a315962adc76390d5307a3b048988a452de6510c5a49677217e61c4a618c35242a2f9404285052af2315c9b488ad184242e48e395f925665224733939b1166021411981bd1bed4e6e5e890ad23024c1cb2f8c391f264e6c9528b0516363fe47dd964323be478c8e6917b194a3f3c96890af211a3b2c8658cbb23ce3f0464a539b915a4e6c35a886b100e118445293b90212041ca3a8ef327c241bc73283391bd94f8645693e1231253529b4d2f10c46633443588a5256a35344518807242a22cc042823103d6529494f8643039a073c34c93691cf6442ca419238aaf36254abc4e65914a3a6c732931ea5e322cc90a825d1161485695a88a5319a4854978847f0baa118474f84e5271e0ce44038f97258e22d4432976d2c9a61dc7cc92f9116a5db47cc85d50a0a5ccc91b887f214148de8ce83af246d5cce45a85052e663b542ce944d1dfd4be63ad92f8a42b4bc445888b3049a485445252f1b19a4ad45658ab71d8e229486a983d232a2d24978967723764a14b188d4d148a5bccc388f0f1dc63c3c62b8be516924ad45658ab7114a43549789677319a58c46a68a4530e25c9445a88651d8e60f48ca91bb250a141461a95ef0c46633495a8461277251d445981070212201c45a88650a0a0214ac893cb1dba1b3c3b788ad2542650480996b320dd57be5e890ad260e6454af7910b27493b8e62b8be52e4a633495a8d4d114630d47718bd1215a4c1cc8a95ef274a2f94b928ee3215a2f449839915186a57bc3118c57319a118445a88650a0a22cc04297391bd25224733902f16363a2cc299001192a501cc628ca52116212480993ef0f623bf471f8eef2c9d422e5a498cd217e2c14b30502f810a40bc84591f51f853b8ec668461116a22cc0de8ee32b224fc43679383210a47f29d2c8ad18424e9485c965f192a5faa885c623319a4ad423088a5277251d445981070212353445188070462442c76d980d1c6a513c91086992a461f443eb8e9d1d361a7c782c5e71e093c3e4529631319a22d47878f21100e118443285052fb2625497692db0c461b1c3af934d2b963c3499a88771fe64f5434c93150fa2384478288c120ce5ca2c38cacb156e5bcc5a48ec7114a4354c1e8b05320d58c645988b1049a58c2978cec7307a44c458292f0ac63625c45758cd91666334454963130e25d6479380f3038e5e3cac488af1ede071c09d8185010a03cc0bf8197031e07acb6a9357323608f46fe9536b19b5d64459987111523c9cada928111453c9ebac98711166229479388ad04aa4602793c8b31e4e071cc6692b52c62229423f975930e2021411896372f165b5445788a31e8e11342ee97b107865e643f9992d1c7e464c74b4f27b19a2294b18975930e222cc79388ad04aa4602793c8a92c6e22bc79381cf2c1e228c84596189e4f2294226847f0b62) (ReplayFast.packedGroup 6 0x7748994eb99fd2386490c982711663c7475c88ab313a613c7a396eb297e228ca9e96f50a1663bcc4e88a30bba3a0471f861b100e4decb6f5219a432457ca805219a64e22aaa80cfe911660954457515f8b6662748af9501091a1d2490c5501b13a24d42d987492a0248628afd15f23263fa4c4e953d100e575a8afd193313a38fc30d88b31fd2609c12a8f470b66457c6aa87492b9219e432d866f1e5a3e6cc328e951c82356476b822d228e06a4c855219863e3e6c7d7515fa2be3fa445188b32916095490c88a30756627470c98271fd21d8c43d88810bba5b64740953d11660a9c0db97d10b3616348c9913b2266466479f8f672bfe188471f9823096a17fc42e904324ca449c37d8e1d2681486690c91f92aa548669938fe9291654f4c778e1911460eacc138fe9309e22ccc4e948b2dea142c6119219272e09547a385dd1d02220443d953d30465a6c42e879f1bf65912b4dd89d11465a6c6a883ab0ec621ec44085dd2db23a0471f9823297a21746fd958f0bfe459c0f59046a72f4c9c70c98271fd2613cc4e88a3272e290c5178acb1d1a3a0c55c8ec91166220c12a948b1e8e0eac3b1887b11021774b6c8e810b6662a4c5e8e69168e5d34b7a95d52cee615c58e850b298648648938f2f089638fc70293709e5f4e5c5178e19304e3fa4c278acb1d1a3b24b3b88b3313a09546498f2f2a7a32948609125109a14b42938b051666442461a936b082a4d0472e985b0ffe6224b4495d72dde466cb2f972721ca474a8afd3271155387670e915eaaa76274aa98fae9bf7228c2ee989d1bf60cd49a08e1f1dd148667f488a32dea142cc4e948b2aa64862741c8b31fd20954c138e19309e62744518e8308fe1774248833b1dd13a0e7f488b31d06228c1d5989d0ec621ec440948b0bba5b64740932708fe62747a396f50a16572cc4e905d243261948928e3f0a4e532270ccfe9312e522ac85c1eb3215522e4598255115d608ec11989c9fd33fa499388aa9fd3627445a8863304e22cc0db850d1fd2522c9938e18a91722bca458fdf108e3fb40f786cd045a086caee971b1e7e228a6cacd952d7d386670c88a3116a16cc28683a92da2609c459829f313a218c0db90e329424a442ee88790c423d7c3c6955f2276383c8ae96a5096a499270cd327116a47447f49827116606dc9cf82591c313fa645a850d313a22b4b4e878f1fd15856b0a88a32502097445853e79b261fcc9f35615ac2a0954457825d2e095856b0a97daa03b22ac286988b148a40748ba5659914a22ac23f8b472cb25bd452257db915222bc7b78ea700f25f6c13398149d4f22cc12a98cd115622bc80b8ea71156228c2ee83c30c7e44541c2825d1162201c7d78623091a5b7a753cea704aa22ba753cf6f319a22ac03c90250c7e1d7c753848d09165414b1993f72e72188cc9384b509463f249bf888310f658dc82588af23e2483c6d8537f9156649cb19943b0c7e4dfc3a3866b0cd2199c825929d11561434bda98fb115d4a76b1b88af23e2483c94e550584ba22c2753d0250ebe18fc03c8ea7319a22aca8295472e72201c31199271cea220cb1b88af1e8e47c495184572cb9541675398cd115622c4a8285b3221d483e9078ebeb24f5b2c1e49637115e3ebe7a38fae9d4f3a9c12a88ae9d4f3dbc8128ea6a53722946228c4721ca1c84394929b06421fe4c934ea7b19a22ac2e685df1d4e201c9fb84c10c7e1d7c3118fc90d3e1a84c88919322ca3fd47165911915e633445599112c6d3a9e12e88b0a3a7474c61c91d71d4e4b12716ce2d2669355613388b2ac672204b1952c5ab9a500c857975f1d955946b288e3f258a1d446aa53138c461a3c19c8f2110c64c4a80fc76f0ebe4f2ac66d8cd203e11844598e79038e0214435949d0ac656340c280f31d2613fc83e931911464dbcada90e7116a04e4c4298f0ab1b527480f88b3319a2294ac688af1e76095445a4f3ba93a633480f958d115e22cc79d8255319a141473c91ad1146090ca4e92b52a46407c45981c7010a4ee40848107209a22b4424969d257a1ebca1e906f2136175419e90ff244a5dd279dd2b5203e3c84c6685051cf246b44518243293a563445784df10d6118445981c7010a3cec8068e61319a14148d6949d203e21ac23080852e2a228c80f88b31cf2071cc668e311e864fa40f497e6ae2b22b4424971527dd39867309775070e0cf47dc848109ad46b6a4e98cd203e563445788b3235a095445a549da93a22d4c6688b304ba5624b8288aea93b22cc73c81c7319a1414a4e90c726de464cbe9958931ba404ca8c57d3b19a22cc0428e7923265f4c45790852a7a56d4b1a50c7916639e4a4e90c7010a5f4cc668505203e21acbef88492f055f7e4598e79293a431c0e3901f2fbe633445698811c61546682688acafcf02140ca97e72a323f5a863c8a51166021473c97d3319a407c0e388af0efe421486391811159527645980851cf25f4cc66901f10d64ad423081c711461794b4d949d1e724fb4a7193ed319a4ad480f88a3293a5a6c28294170bca22cc0428e792fa621ac23081c7216a633495a901f293a5a6c2f288b3010a39e4be9886b277204240838d9f2f625af4ad750b59e7642d47c5832f1fe25dac456876f1d11538e45280f32b12464ca718f3b2466166ca3b55af9fe222b29f6c8a31e72633495a901f293a)))) (q (q (ReplayFast.packedGroup 6 0x5094bcc8f1d32424fccc6798672cb262fcbca85cd11465c9462b8079046230d474d94cb312e32549b9989f1e425ce47cc92b3215a3c745f299152dde4c1c61193cb17a14ace9599489318a3e4c61c965f114a3c847cc8ef7100e633445598bf1e3a01e492b9795324216c423f97991f425a749e58e6d2b56574c3ad91d106f6190cb28565f9846597c9838bd1203e0c8c6fc8d5b0cb63f32c4fc8b3296e093445854b7b12e22ba989d615313a22cc989876b312e52dcc6688ab114a405c55b90d508fe2c14c4f54b7a96e22bcc6688ab114a16c480b847f188a311c74d87250e561734a9993baa96f625c64a88af2626633445594b71e3a08c44529017116636e410f81ed22d230d462b8acb156e3b1c86a983d232a5c5cc3c9443168e59dca2c90ad17ca5c94a6593731f9e633445583b3075e3c7411888b3296e46748e881cf21a53f3e7e7948925666454983901f17a14c4ec4b88b3262622c412688ae9b73625c459876f262622c412688aea62763344559799114a201c790931326f636e49c08f72a6274c4c45a4fcf992a22bc4588ca71f9e44e2c3cd8792de544e68eb9139234d3a6e74d929ab0bb61741d797771169363e6c793e6acb3633480b9658a03b633480b901cac2b22ccb0a8f1ca34f469ca0191dcb00301d4c004d5b9ab622d2755ceab11695586ab088b4ac5358a445a54a1b19a528445a5327839e4c9ac67d8cd319d5cc6c66973111695c06c669700aaef6334abb53f3b19a4fcc45a51a7a34e3b2a8e8c76f0e6a0872c66d8cd1e395e7e58288a7202e2b2cbcf4e73960a229c80b8acb1ce5469e8d391d12ebd4f2e9e588b4b13f627c45a501da03a22d2a01d1d128053f8e7f188b49b0f361c45a54a3a94622d2b1bd1d12c6d63b6c7688b4b19f633c45a4fa99f5222d2736ce6d11695aeeb5d88b4a5774aec45a50258d6a22d2b9ad7351169536ea6d88b49ee73dcc45a4f219e4222d27cccf9911695b2e36588b4b0bb1b3445a4ebb908e22d292bc87911695e5643f88b49b3b253c45a502d8eda40b480f51d1a3a222ca9e5c07927961dbc6ce51d1a3a25e54b754fd591461774431837f1faa536c8209256a3a3474480b88a6a3a35bac8e888ad03d608c475d985d11565b2c0e39025044654f43b7934aad975bacb0a88a6aa7b6174455953d11623aecb6588a30bba22c4403877f10c65a14aa74d3f9a7e35040e791c0a3a3474445357778a465dda75dc255115d627ec4f8acb168e22ac75d9907148a1774ba751d19d4e3c729a5c8a3067663b4a954fb39f6622d2c00c0f7007660049a5589d9dfa627445a88a7319a4742c4ecefd1d4e229a993c0f701064d2ac2ecefd319a229a924cd971b32190c0de9248a02f405c78e4ebb9d762b2c86a985cadc72f945e891c32dc5521669e9484ae9f5bccba78a449dfb3c744535017b19a405c45556eb914e3c7678e88ad2dd63bf445a86b510924c9cc4e88b510c60ebc1d98efea64f4c9c4554eff9dfe402277ec8b304aa3c747b788ae9e3b3c744598efd049a22ba78ed32711565bac1d78f1d116a62741d98eff304e3bf445793f7116606f4a5f88630c464dd476c81ef1df26064403940d21ae3ccc19992ce9dfb3bf4c4e8f1d116a5baca5f93f71166609ca6c8fde9dfb4c9c4554f1dadd652fc9fb88b31e3a609ab75d6eb264e22aa86bc8b3313a201c86b56eb91666274b7588b510c6143477e950b0d6a2124bc188ae9dfb3bf445696eb2bba3bf4b7588b511464e147f488a30eda6274403833b301236529c2c8a5304e22cc15381bd27064e14be898d4abbb4fdcc13822d313a22cc0de95dd03de3f7c12688ae9dfb3bf44568f712dd622d4c4e8fe911463f9c3b6850d10c6188c8c9880727a6503419d98e9301221e4b3e4f71914a3fa4451876d27ee5bac45a850d0b6662747b888af2b0a201cbc991ef067655d4c048fe31c7d3bf6c4e96eb116a22b49fb9827045a22cc0de95dd03de3f7c45788071dfa0ccc86e4efdadd622b4c4e93f7304e08b445981bd2bba07bc7ef8efd115d43769fb9827045a22cc0de95dd03da07bc9cf825921ba528a967d89d1fd2188c9674efd9fd262749fb9827116606f49cf825921ba4dd46fc52cf8d224b3c77e4f71b04e22ccb7588b511463dc4c4e850d27ee3f7c36786cb1db25c6c79f56eb91660954b758f6f115d3656c4e880711463654b0185dd2ec13656451876d1b295bae7f4989d304e22cc9fb96eb2502228a9fbd3f7076e4c9c45553f7a7ee4c9ca4553f7916a4c9c8e8548ba9163fa49fb88ab0b6662744038f4720b6551ca1d88b30c463ebcc89850b221e59727d7cfe911566274aa38faea21f12d4260910ea7ef3fa49fb989c9fd33fa499388aa9fd322cc7f48d5504aa22ba6aacf6f11663fa46aa8dc5304e06dc957991d2dd6534c45190a72fa211fc45282a703ba44ca6aacfe91166355412a88ae9aab3dbc6aa93271fd263ec457989d091a0edc6e291192c4d35569938dc5076e3fa485388a3304e22cc6aa8265321537166e29327115537167f488b31b8a38647f48dd31fde3dba6e2c255115d3fbe4599827255e5baca69876f1fdd374e70c89350b660dbcc4e872f0e6a1ce41f78dd31b8a3c5a70ccfe91c3263ec457579391460ea4bc94e199ede22cc7f48e1904aa22ba70cce19304e3fa4459921929a60a9c0db8eb92fa2) (q (ReplayFast.packedGroup 5 0x1fc81456159166585478e88ad28fa42b49048f1d2bd5482612688aea15b3c7445698cd115622c4c9091932d3952de4598d3d21a53c764598f1d313a08c462b98cd11565854c9094b7168e42b480b8acb241255dcb9c8e7325e6473cc769561203a52846538b1d326637744518a452cee01e47478c351c7e36646cb86170d3a4394b148fc91846474481692492dc62ae4b79967e9c7f5854b9c98ed319a22ac90492f3319a22ac2d999211c7e3aecc6692bb115538fe71f985d06de38ec73188b4a5774aec8868e3aa5e7405c56592f32e7263344558d8f15723b1cc1e86a3063e0ccc6c98d911ce65854abb92572f2a4824c4e8c57324252dc5a38f1d239e63b4ab094a11d0e4b7cb018ca71bba575452290a52cee5bcc61a98e7273e5b34be783df318d5f3e85696cd2dc61d4c61158c7b18e5f3a9cfc8b3037a4e7ca424e73ac2a5ce475d9017319a22ac90488b31e3a62741188c57324252dc5a390ad15962f94321863d1a7a39cc03c8e35186a3aac0f491cf2ac24074a50823f048e48b44588ca711522c74c998ddd148a4e0c7fb967728b20a9414d82a117a23d24649959d23924dcc72288b3296e190cc4e8f1d1a7a08c47398e3503d248b4c6688ab2c2a5ce480b9209239e22c49c182a11926315c8568c3515965584c998b470c7a40746ee967728b22f947fb8bd12b3a47249b980791d5608fc12382a511520a6c7a499212942291458e8ca71ac259246c78ab92de63754622990903f622fc0c698009c8b4f3c722937b160a4434c24985d250e2ae4ab996f3260e64546f4948928ca598485c8dd52c515926b2491d7234e42bcae69489314a4c1cab98b05250d3756c668b47202e2b2cb0a88ab2e723c74c4e8e732ac264cc31e901d1bba59dc74794b70c8634f41188e3503d248248e788b11fee22cc9169383194e30d462b90ad25e60c7cc7396e31baa308a739c63d319a22acb0a99212942228ab9cd7391ce63c74c6688ab116622bcb0a912900f2482485e96371c763e64721824d29455ce678e88b3115e44a403c9739049a22c2739ce73160a22cc4578f1d225201e4bcf824d2c2a5b2c31e8d8b1b1a30d4abb9017319a22ac90485b31166627462b9921168e42b478e88b1194a361c7f197392502574cb9a935d1ab62c748728a451846508c816986331162f44b3b91bd250e55ccb715577b19a585445988ab24126484abb83af1b6a5aec45758a5b22a37a2b5dd193049a22c4b5d98a4a3934724b8790b92dd158de457824d2d7559fe582967ea96f22cca5b9637319a22ac80b88a508fe16c49899701116642b45f28b4715962adc76390d5307a57548e1989b2cee) (ReplayFast.packedGroup 4 0x42a43b78fdf239e5bacb6c504191565a74c9088aeadb35b648205921b2423aec882555f84be22cac66d8cd114d5a76b4e955f11615a76b4e93e311555a76453969d115a434cc4e8efd046245f445288b3038e087469e8d41245a52dc99381db201d434e77e88b300fe020c869569da3266484b4e517d9a8e17748be88ad114e6484c6783bf0776574a8becd470bba11fc8be8fa9202e351c77b847f114e5cc47908f6f2df1405e80b88a6add73bdc1bf96eb2082536c7d956d9adb260eaae9d5d32d39351e77e88a3048601e46a388af1166071c75588a69a8f229c6a393cf11665a34c90947d1dee5e0a9e7c8b1049a22ca6a3d89d1dfa228c45688b30462071cad64eabb13a3aaa9f1d8cd114d3dbe77e8f6f27c5350677e8d411a8e07349e756ebadd63f5445a4ef7add63bda755d6eb1d55473eb7591ce9fbf5bac7ef569dadd65a72c76d6eb31d9633eb7598ce9f535bac7d45105add64412b98d6eb2e614096b759024a9b75baca6d4f21add63c827d9d6eb1f65574eb7595d2ad1b5bacb46547dadd651f275dd6eb1d75495eb759256af2b5bacbca4d9dadd636727b7d6eb12ce22d2c90d9212dd722ccb758255115e3dbc4534f1b900e228c3b685dd06763c6ca7b952b2a9d5baeb758d3f1d4e229a69fc1eb2dd634fc45396152daa))) (q (ReplayFast.packedGroup 2 0x229469e955f2f7e38e40ef93269fbf22c47ef88a6ab5b3bf4c4e88b3038e557c11895ad319a464c92197bf11565a7445788b11dee405cc7688072d0a3c6ac90d193319a22acb4e88af3242229aaafd8cd2326557c4538efd313a22c445981e92b52391c0e388ab1a8e1774b4e88af1e8e53dc82092572f2a) (q (ReplayFast.packedGroup 1 0x6336c6688ab2b5a64846ce91932d3a22bc4538ebb0b6211346c787f3281156b6c9098cd11565a7445795ad1ede3f7cc4e8efd046222cc0e395ad043a) (ReplayFast.packedGroup 0 0x114e5854c6688a7115a5a7445790252bd5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000080a000000080002000000004000008084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000080a000000080002000000004000008084000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000080a000000080002000000004000008084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 99, 122, 157, 175, 205, 207, 215, 234] 0x4000080a000000080002000000004000008084000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
