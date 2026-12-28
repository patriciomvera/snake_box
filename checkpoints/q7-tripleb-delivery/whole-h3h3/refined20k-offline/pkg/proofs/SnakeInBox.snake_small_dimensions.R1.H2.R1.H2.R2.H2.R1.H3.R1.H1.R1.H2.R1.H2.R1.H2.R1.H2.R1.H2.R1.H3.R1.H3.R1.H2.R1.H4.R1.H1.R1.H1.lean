import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762b45582b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c23827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba1540e815)) (.fork (leaf 0x17e2844f81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x11f80e)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0xd219431845) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5602c)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1da3a472865)) (.fork (leaf 0x1ea1d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19426845)) (.fork (leaf 0x1c22844e821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e638c69873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346584d)) (.fork (leaf 0xce19431843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x111197) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1922a444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbdd742e6)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x11218f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdbdb024a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4781f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x120810)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xee19c2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x102145) (leaf 0x1a233c2884f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b857)) (.fork (leaf 0xde1b43582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c48821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x1ce1a433863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10a17b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11e80c)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3582f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d22c454889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12681c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce33c63847)) (.fork (leaf 0xc217c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x108a0f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b45588d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ca1d432863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea39452865)) (.fork (leaf 0xee1cc33837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb6d66234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1141a1) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431823) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023fc78881)) (.fork (leaf 0x1b22644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x116a2b)) (.fork (leaf 0xea1cc32855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c678af)) (.fork (leaf 0x13623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbfd782ee)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43282d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x10aa13) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x10ea1b)) (.fork (leaf 0x13e2644b893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x115623444))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1d21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3945686d)) (.fork (leaf 0x13224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcad8e240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2744d81d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbbd702de)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd219c32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xe619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3182b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844e891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd259d338)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43a83d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc357f2fc)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdf5b736c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742681d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc5588b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1be27c4d897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca1a432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21dc2b837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb5d64234)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd55a3246)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba344668c5)) (.fork (leaf 0xe61ac32863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1101df)) (.fork (leaf 0xf21d439855) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c66851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11518f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439863) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da394668c5)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1a432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb9d6c236)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3746684d)) (.fork (leaf 0x1c61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61b43582b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1c22844e899) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1161ef)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021f43d85d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc2d7e23c)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e334658c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc7d8830e)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ca19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb7d68236)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15629c51883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x124818)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1da3446688d)) (.fork (leaf 0xe619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc728e3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822844f891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122814)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a23346584d)) (.fork (leaf 0xd619c32863) (leaf 0x128820))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21a433829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c71867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbcd722e2)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde1ac33863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12589a)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe61ac31823) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1942a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11a804)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x14227448821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2844f88f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4581300)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1181f7)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0xd219431825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5702e)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xf21dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10e18d) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd4da2246)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a32c4684d)) (.fork (leaf 0xce19431823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x117197) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c66891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11d80a)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x11318f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdbdb035e)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x120890)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1a432845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb956b236)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1b235464859)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19a3144684d)) (.fork (leaf 0xd619c31823) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d432855) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844e899) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x114a27)) (.fork (leaf 0x19a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba1340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f43d875) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11e88c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12689c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2781f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c437869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1622b45582d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e841) (leaf 0x13d84a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de37c6788f)) (.fork (leaf 0xca18c22825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x6d05a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11b806)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd65a5348)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1c61ac32863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc70881)) (.fork (leaf 0x1422644a889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0xea1cc32835) (leaf 0x118629450))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1d239c728e3)) (.fork (leaf 0x1de2c45782f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c6786f)) (.fork (leaf 0x15623c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc05792f0)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1942682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021842f859) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc29833) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21a433849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1a432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744681d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e42c839) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba36c698cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xe61ac31843) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf61bc3584b) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be2844f897) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc3d802fe)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x112a23)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2b84f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa25449815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762bc5582b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be33c6388f)) (.fork (leaf 0xea19431845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6704e)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3b472865)) (.fork (leaf 0xee1cc33857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde19c27847)) (.fork (leaf 0x1101a1) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd5da4246)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346284d)) (.fork (leaf 0xd619431843) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1141df)) (.fork (leaf 0xfa1d439855) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344678c9)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3983b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbf57723a)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10f195) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2c45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c62855)) (.fork (leaf 0xd219c32829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x18628c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xca58d240)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61bc35863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdf5b724c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc8589310)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x73066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8569236)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e23c4580f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124898)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023e478881)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc738e3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xf61bc3686b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de33c5786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122894)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd219c31847) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10817b) (leaf 0x13b846))) (.fork (.fork (leaf 0x102151) (leaf 0xc157b2f4)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c6284d)) (.fork (leaf 0xe619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be36c678cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1941a825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1131ed)) (.fork (leaf 0x19226444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e81d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbd5732e4)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10d18f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1a432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x4f01e)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ea1d432855) (leaf 0x138840))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4561234)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac3184b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1822844e821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x123896)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4d82302)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x155477942a590262382122cee91dd609144f28a4885471d1c577874483c32a840f042a186a6291a14ecca919790a6e677824f19e104860908a3e852f28fc14b8122851f1bf4146c6d90da10a2e52884c515b61322077ced501de3b5a141ce1307ca3852140cea51d4e26044c180d284f7048c51f411d947e2a1c08e4275938e2c444e642739bce37ea076ce5d01da397a135cef504d509c652384ff06a503ce0798efe84d703cc77e425384a62922134c97512e6297a133c9210822291a10ac6f50dd60852132c9f113da297a12fca0f13e21f44512425b949e25a4597896c84af291c27f835484ab1dc4368425387622b0c1d94251948613fc0f342478e9a1d4452f42459dd214fc775424390b62bcc42c40f39df203cc77d423f8efa1dec067423b8f422c443d342399496203c11341e583ca290a11bc91911c508ae42f886114bd04de09b8a4e845327bc4f98a5e82a7293c0df8152844f292c445891311d108763e587a08433224c067415f82be1b8c5264217860a0c0406641b7861206da10ac0e10eee1b5c368421394a61ddc102c9e31389080652186eb0e7d07fe1f183df01a106d637a81b483cf077c52141e3940e276c4cd8a1c83b3002450689a513e228920ebca5313aa27b40e841d590aa2c6442c41d393c6279c1d641d194a6272c59489c6839f28f4048827701f906fe49d893d019d06ee4fa8a52837323d44768a5e836f0c1c06641b58dd624f436841b394861d2458287428363049c09480d0835f215c523414b949621d40a541ab86ba0d8406841a59e363caa098c1311ab106860988d56833b04c46aa41978262354a0c9c1311aa1040e0818c6a831f040c634418b8206319a0c4c10318c9061e0818c628223044462e41858222316a0c1c11118b106060888c5682ff044462a4115822a30fa0bec115187905ee08a8c3a82f3045461c4177822a30da0bac13b17ad05ce09d8bd482e304ec5e9416f82762f420b6c117176904ce0998ba482d704cc5d14135826a2e5a0a1c1351729044e5c3814302262de20b4c14316e9059e47c8a4a82cb0b343fc8a4c82c7292c4708b1f11c9054e52789f5100e259a0a8ca3f0146103c08c414d9496222c0a5c91311bd052651e804901f1051e3748746828b047451f41419ade35c409bc80905ca291a098cd4d0002353a092c1db148500ae198802b0671045661980e1186904466288c53021f043c3768a4e821f05bc521410d98822a74621410998da31bc083c197034a290437d8a428207317c0748c608157301c0838c088017002c60c8c071812040c0058139027630640558bc717ae2fa40058c1b17fe2fca081cbdb15262f72055cc09180e2ef45458bbe80170514055813b17b204e45e58137177604cc5d5810d0212043c08881150206002c7948f271675002e0058b488207040c5ab4115824a2d82088c11516dd043e0888b7e821304245c7410d82622e72055c13b0272045c099813517da2fbc5ed8bdd17ae2f1c5e48bbd177e2edc5d28b97021e044c0868b7716f22dcc5b380ab16c9043e5c38b811706043c0a0414598062fca0a1c14316c603545b24143821a2d9a0a0c683147d04ee5e680e7179d04e608b81371771045e09c813b022e044c0868b8917162e0c5bb8b7916e62d9c0548b64827704d45cc413982662e9a09bc137026a04c45cd413782662ea209acb9100062e4a099cb9f01ae2e82098c109022e2e32084c11102122df2088c11502222db208ac125022a2d7a092c12502623c9c7928b388263002c5a3412582062d5208bc10902262dea084c11102122daa088c11502222d7208ac115022e3c947918b36822f002c5a2411582062d4a089c109021a2da2084c11102122d6a088c11102263c8c7908b348227002c5a1411182062d42086c10916b204340888f1f1e3a2cc2088c00b167d04360818b4c821304240868f211e3e2cca086c00b168104265a7810394722d2a005ca35167900260048ae7001503d60048ae5001503ce0048ae3001503be0048ae1001503b60048ad70015001e0048abd001500160028a6f000d03a60028a6d000d039e0028a6b000d000e0028a69000d00060008a67000503860008a650005035e0008a63000503560008a610005034e51d8a3714b5034651c8a3514b1033e51b8a3b14ad033651a8a3914a9032e0058a2f001103264ff800a818f1bbc00340b78c52001a05ac625000d02ce2fc8002816316b400140af8b56000a056c5a9000502ae2d280028153168c00140a7800e167400240a1800e166c002409f800e1664002409d8006165c00040958006165400040898006164c00040838006164400040818006163c000407f80061634000407d8b0e002203dc585001101e62bc800880ef142c004407585fa0012039c2fb000901c617a800480df0bc4002406d85de0012035c2ed000901a6156800080cf0604002406582fa0012029c17b0009013e0bb8004809b05d4002404b82e6001201fc0b3000900de0588004806702ac002403181520012017c077000900b60398004805701c4002402980de0012013c06d000900960198000804700c40004021805a000200fc027000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e0028017000d004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x5ac0c581351892060a0b5c10918e905a60b48189030205e46234169821231ca0a1c16f05fe066c0b5814302d20c6220bc04914791056527842b12662932208cecb02be3b32205ce411c7e102c71f83ff1c81102e0b38a4884cf099c20a8a3e880b000440b88030fd105ce52287cb02e50a365228a1302e50a1e07a82870af9097e070828c8013002412f430b86060c2c0a68a468807294c4ef8935138906d607081b487f70f6454483d2838f292c4708aff11d1071652081c51532071a08ec11d0241085649e82148487090c523423b8476291205cc0e701710fe63a18a4287ef1d1452143f58e4629021d6c3ad14910fce00087e887e3253c52643ef90a2291a1f5c0f50af903f607e8a3c87cf1e8c52243e18f3e29121eec8a71491076648b81d8856f000415b43db915229221ebc0030bed07560ea8a46879b216c52343cb90aa291a1e4c8e914950f164708a4a8787238c52543c188c629321d5c3ab14910ebe1d78a4887630ec452443b5876a29221d9c3b3149103de07b8a3c8203040451e40f981f228f207dc0fb147903fe07f8a3c877f035401a43bb88d629321dcc46114990ea62338a4c874f119452643a588d229320eec1dd1485072e0e58a408747071452041c1838229021d0c1c7148107260e48a40873f131c528439d899629421ccc4c914a10e5607086d08723237c525438f899e29421c6c95114990e2e4a98a4c870f1c7c52043858e4229021c1c71b14810e064aa8a4c86ff03d450e435986b2291a1a7c34f148d0df64e58a5286f7270c52943798f4a29121b7c94b14990db64e68a5286cf27245294365938a294a08dc11b147d046608c8a3e86c71a7451f435f81ae17ea1adc697147d0d5e3d38a4486ab1a6c51f417b8f4229120b8c79d148904d60bd8171184e30a460f8c1d17e628f40978a3f180e30345fb813517b62f7419ec64f149505c60b88c07067a28f45f98bf7026a2f6c0608bdc86a729143cf8b0b0f45070e0e18a40861b0c3418780cc86a3292c46f8b1d05b10d26521816103d207921a3cca30ea632920d9c4290199047e08f8a3e828f290c3a58146818f290c0d980c70e9e034a18cc319170905c60b88c10848b0914777433f848a3bb219ec1711825066e0cd8bb085ff0bfc5e04339808a00bc19943379b860d8c6e2432d9c26232470a4071866201c4199432b8ec2081c069800501a10ca669981171a610c8667f8cdb19c50c7e6e188651b890c7651e80f9151e03da14fc8f911e60c0c19842958f961e720b9c64b0f3905b63d8879e82bf140452389ab149d057619c8a730669051602f85d7147d04ee4ed89d514bd04e652682c90a7a118a091ca3d020229cc07e4117822e048c14f87cf1485048e3e98a3e822f0a54522411586aa291a088c0d50b5d04360ae815f14810416440887d019d040e51f81451512048a06cc3e107ba2972055ca4b11c62c8446f400b821a0c7408181110266313c08a817302da002c08b8139027630bc60e8c3117b62fcc0558bdb183a2eb406c8a3c81572ed45e480ab17ba2f6c60f8c1d177a2efc0828677147d02ae5eb8bc517aa2fac5ff80ab182905b60b68be517e62fea0b9cbf302e62ffc60b800b18610c760848c78821b3234645831d18f6043463e431d8266312c0c2818f02fb042463b413382fa0c740b88c17026605cc600431d985a05c46088c07181230ac60f8a97183905c60998bfb17e504d60898be08267044c0b68be6822705c418e831f026604d418c8112863f066c5d9431d85fe2f0a18cc31d063228fc5c085d717050c76523831d063228fc5c185d517010c765218b8300c62e0218ccb8100be2e0a003cd3f000e350218bcd7d000a35fa18aca4b1b160b8c6c642f185e228fc72884151c9d0bc672782671ca10ad617882b5149a3b044cc8ec285e3290476084ed1d850ad676082b51d8509161228eeb05ce3ba2122ca4d048a3bac1788ee8848b091452943139e1603d478641759e26002478a417382da2fac0ba82ff02722f1a0b6c1730626066c0b6431385fe2f120cdcbad147a024c5d7410998da066c6368109148a1c04637419b948231bc0cd8a50828305045274311811628f2182ca4b0432033c40b88de8603290c0f6805103cd0bfe5de80a5177d077e6de8dd11ba6370c6e28db715a236b20edca4906e20af41da404d9486076c02681de85fb034c17dc0e701a1031e52182b1018e1d0a17cc36b06d2034217bc09b01a10bd652982bf057a293452489dd110e2712179ca5313862c8c4e542f18a5a0bbe1738a4c85db1c7452042eb948e103c02c834e820f041c3808a4485d3220c52542e793c214c4529406184160834066402b867200ac526846b08c601cc03280d080bf018402f8a42818b293426e842708c5030e06180c501990b9621e843b01990b8e528881b0622291a05aca3f0d3602d434b42e183560cca16fc8a514910b6e4a68a4c85b3239452542d5849a0342169c7bd147a0ff4168c09101f10b3e13b82850f3d0b36752897b1d4d0aee46988d901a50ae652588e7160223a215ac4df14a10ace18884ca85631cfc52142af94a2133456784c680c301842ec8a46855b292c50988950ca2237a155c76b0ece297a138c7690ede297a036ca43148e09c427f8251069e076c036804d01a1086644a82188553204c06742a59496224c15242a79de2)) (q (ReplayFast.packedGroup 6 0xe4c1c480f88a1b26344c580d2898313d426080d0825f307c0978c1c8a17016401c83be8a133a7c23e84cd0a0f3abc7488e988a0b1fac1f941fd994607f46524503868e1406648836a87d714dc1f544fb9be6381c70e411397e6044a27ccda11b6d13de65187651949009e07e802701f113d6524808d07c6094a0f8cca303e232921f6ce1307da3852279ca4101a2122c02081ca89df3a1474c44ed825228fa15dce1305763852273c15b0749138e3f683f28797291c1e58b17035d1386369839489bf174c51f44d9983e307426bc13d027e034226ac395019d134e7058e2089a3356c0b28d5c899f3a7475644cd888a10fc079833f02fa09ac0c744cb999e338a1cfc39f14a10abe52884dd055d132630e835e85df150417742cb90da21ac52f416582ca0b2c52444c789ca011c19844c5819e12d408844c38f621bdc3d442e78a520b9a0e5ca4107462a6c0e544c194920b1c1ef83b4897f1c1c0ca8170897705c458483e6896f2904272815b096e06640e144b7948213940ad82bf0322070a25ac7050e06033a0c8c191019912ce37f86fd019d12be2da81108877292430289eb0875129637e825e887729243fb843a894723bc47d826889431fbc1f944978346063452087b1020e0d5a0fcc7ed080900b64978496805300a401680fe83e707cc0fc81fe893f25dc4bc80d2893b045c14883e6893729040f680450389079e54283b283c3290c0f081e6893314bc173c2e706c9125e3f88404873f0e7c555838e8367109c0d942d1947a09fc168423b8f921eb411d4495841e294a249c2c1056d124608b829102e1123e3e487ab07cd12360f481ed03fd070652084eb02b6070455381c2891707a40f680d0891302441d64487859213ac19842db906220d416d42e785ce14fc526414f948209fc0a781c2890b00ec0d383be8907190c1af4481926a24dc06743ff91f20ffc524447f91f223cc51e84e5008e0cca21ece211c460a0c7038de91be510ee52488f305bd078e52286f70f620de207ac8fb01ea1f0c0f1443989b60c0c1ce44379d023a6a0cdce711c8a066a21acdef1c1110ce6f78e02886337246ef442f800e36ca216cd9d1b650c566ce8db88327064c18a442b99ea342a210ccf51a21085e10b8cde883f332c66f441d999633920c3c187197904260848c9a8837320464d4419821232521b5cc8119290da6178843d1d2d0bc61788369087639ca178c2f11d050da6195819b0872391a195c183086e38c20c1c183086a386a0c1c183086638120c1c183086237c20c1c16f085e37820b7c141085a372a0a0c007085636d2003c14102de060c0038d62828305046cf416f863205bc2108d2286330c4c20f8d0c86270bf420e8cf685fb085c20d8ce0842f085c20c8ccc842f061c18c8cbe830f05fc0c38caa82ff04240bf8c96821305dc0848c8282db068c522818d035205b45204035801e003406a8059042e00d215ac36b10d221bc1b482fc851f1d64101832a84ab291438287cb0c8e1e72122c7031262038437586db04a905a607089370ef60a3a089c113181a05a41898c2482ef044c0bb82b5181d03be0778244888b1114122447d9d463aca23dcea11d6511e67518eb088ef3a8475844759cf23a3a239ce791d1911c671d81a088df3844713446d9c1e389a235ce111c4911a67078e2488cf379c6fe44659b7e3752231cdc11ba911866e08dd688b7065c6d44317862e36a2098cd170261116668c813088473464211445799d6340222acced1a05114e6628cd68017002c65b4451801632d2089c45102262f8a228cbdf17f105d67818174831f3c040ba41859e063c1a0becf011e0d04ce0998c9e82d704cc64e400b8266002c650413582d63212099c45102fa063c0c2813502663132228c16b1911113e0b58c8682eb3c140ba40f39dee03ca122cee504890cfe770833e81df3afc07744459d7a03ba17fcebb05fd10fe75c82fe887b39fc178c43b1cdd068672681a0833b392c0ce40ed9c9203b41788e5681db03b4732443b887210ec72182f11ca510ee0768e60887338b421bce17086b3804219cded08633774217cdc7085b36c4215c1411b35065e6b58196862f35b40cb418b9ad2062a0c4cd6503110c566b081828283001c18a83171abe05046b94317862e360218ac3151b1d04c66968130884734bc09841819a560602194cd29030105e66928178832734840b740078842064c0038d1f065234d2003c0071a851086684841f99e6107666e841b9992106665d8319994e061e649817f821231fa0bbcc2302d104261898109030e05fc6228c2102ed04260848c708627302c15acbdf17e9050e5b98142834b2dc40a14175834a05d41898f1082eb05d478c41a5834a0ad41898f0e856b05d478b40ef81de3b4c15a8ec881df03bc76e42ff85fe3b4415a8ec685ff03bc76d41a183420bc472d41a181da39a20cec19d05e239620cec0ed1ccd066e0cd82f11ca9066e0768e62832f065c0cd81411af5066e18b8d88832f0c546cb418b8316065c0a08d78832f0c5c6c3418b862a36520c4c189031605046bb418b862e36120c4c3151b25060e0c18189028235d20c4c3171b05060e18a8d90826304c40c183291a79060e0038d4a830306840c083291a7506060038d4882f306740bc83291a7105e60038d4682df065c0b783291a6d05be0038d4482d7) (ReplayFast.packedGroup 6 0x38d20cbc19b09a2050c208832a8317062c26881971b5515260c58da6850b062c6d240ed81da15220cece39033901b61428a3c805f00bc03645a9814216a22c1cb110b0516fe18680cd0366124a2bfc57f14a11226524853d091115be177856e8b7b294c3ba8402899b133452545118df21442293c27f0a4d142e05e850a89c72034271448f891e291211dc23b1489121652989dd125a27120fcc87d03f110e621c8a5086130c242424207911a081a2ddc86905f221bc0744567895a159a2a0c541149107760ee8a42871f0e3c52844bb89762912016c87d0059106e227841a8b7315a452845b793ea0db22dac9e306cd16ce3ba83648b63277452945af82b629022d6ce3703390ac62e982b08b5316a452645ab90f2294a2d4c49f0dbe0fc22d3c6db072904863a783f68183030451e411f947e047c53c812088e311c423945a5859a293a2d1c17f030e0a740f88c8e80c7018c2ea8a428b4328fc08f8a7b04f5167e51e808b0245167670e859b8a9238cc07645738ae6292a2cccca304e232922cbc01b0032136451e453b949a39ec7428e9f08fa1114079851504d60cfc29d843e8b2b370c5688dc48b23220c2c84593815616461b98a4885532054154435b947e24641ad40fd81fa28f22c7cce319f105de51e8bf302ed077e0ef8522839b01040f681cc85ab092c16a458d947a011c13f80f6818706b400683090076030a2c5c03b066114c65228a13019e08fc32881708543292c32582a0854b292c479887f0a620a9406742a19496222c48a8350822b291c08a8ac50541124e16e8371092514b6525887f0a59030e06680c3077d087610e8a448aeb292c2ba82d8817702ec05e80cc8acf12ac52780d11302159a2b7c9e30add0ce6038833901a116262a38e888b0f028c2bb45858f6a264c1bf458394960a941e28815047d160655f83b08aff13fc21c4575878a058c13385748afb194c32880ce8af72924163857082370464547811a8af32914329856286df04341b7457787aa2b141e9457585c600ba2b9c817099915c652483b515020eba2b7ca4907fa02441d84563810601fc2b78a4484a3290c2b1802f948e290c02a84ff054200bc1284093812628f22b5ca4109ca15aa2b7c7b109660f822b6c00307d203422b5c04703850b8618182e08acf000c0694565949a0b2401544c9949605344898819060903fe32a84c901fd158e02e806c8ac30ff426340ff947a010c1fe80fe8abf0ff41aa455d820e0e722adca450eea1ec41a94559808603422abc64b147d13b649689f5139d132632584ed14790cf632982188183030419e8a3e898736b45238dcd1b9e0c7c6cc842c840f1914264420399463294101820701a1079e20780a3079d076e1b882bd03ce076a0e9c9df03a60b2452643558592136c19840538386014c1d1412d8ba60d52095c12b025a29720a2c7cb0985018e0318145148d154e52684db027105de0898177025e301a2a8c5cd095d14265248509075514fe52480910a7e14f4284cad30759133648c864b0721105e08e80fb07fe099c1e4421d8c960872074c0e901a506960d28508826b10446488a43148231f40f88135193232b2205c1a509990da6205841702861344208836888e3102c238419b882e102c0cd42f18822105c205814309a20bc474d40ed881603b2227c411089d064e2688192800f10442688143000e36e20c4c4d103110c4e2088143062634420c5c4d10315116e268845a82d710440b5454f882204d2084c14308220422099c4110265050620884d102860502217c1430822134421742178822050c10b42fd8822050c17e416f82861044268816f1bbd10660a1841108310c662088143063115360a184110626342a0c3c4110286061a0bfc411028605fa0bbc411028605da089c4110286044a229c00b08a511160d2844481df069407742ff834a0bfa21fc1a5087d11d620b847488e7105c239419d881606720d0c40b1c7a06822a4c4171ce9151e20b8e768a8b292c322889507210a5614a8a44871f0e74556838e8a870a6c67e40fd81fe29c407e44e39006138a2a0c3dd16260f6a176c885110e033a0f2ca4107ea2c0c17641dd83ba2aac0f241c19482011c13f81c0856b370c15a8dc48847291c2e989a907dd0c5e677826319e10606268840b082e069466d829b083e33e42108d150302108c0c583171b4a11946dd82731ba211a46f284711bee11cc70584771c42111471b80f3033a145473b826b1d120cfc74e8ead087d14fe52480910a7a0eaa27dca491bd60a0c27d453b9d5a3abc1668e931d311436752850d1d4d14e60a1841102fe0a740c38347192114d648988ea85bf024404982de8a632054296c8f3078903ee51e80fb14fe03fa293c15b0a4d0b4651e804707fa0b42293c04709d60732292ca4502f60de4323823e8a47291c19b8dd08a3f105c2058e7d1b5e291c6d18db71ba637946fb8e0b1c4238dc0ce8e771d12141c7428e7501da38cc70e8e071be6378c28dc3371b99141e0d28e9f0a0e11f4077843f0a3303cc19f826b0a29144e4bd8a4e88a3024451e400b8822114428c8c8f0a2e144c005451982d6002a28bc1f118f5105e5288e6b082a39b2208cc41021a310a0d2c41114a1050e0a184170349145678481748a2704d409945118c92172c2574393868e31f201cca41007213740ad81c28713))) (q (q (ReplayFast.packedGroup 6 0x108a334c1370285199e63e8a41148632440f88566898718942ca84c28ccb36dc32d4663853633e2307ca41008e183a330cd130651144e75285131d4d197e65686208cbb16b470e85890b3614ea32dcdcd0c49190e52588f30afa058a2b3c36b05390b8e1718a4a8a4737cc703451b9cfa148c30f8df71bfe382c23784711d22293c28d851f0c4a384c70a83ed0c8623642b346599566092231bc6371d4d151e2d68e1d0a8d195e14e8cd08a8f166c2a342b18f960ac232ac29d083d0bde0ff82f681d3384c70a83ed01d10ed621683b50861193e6d18db681d32364074464d9b9a18946f946478a361892322c03d0385190e6ff8df90c7d0f66703859c85ef0f641ea82d705ed19066878178866b0a746688ce2808b01141b083348c7f382c237843d08e218f62d6863b88ee162474e86399d5a10fc28c42b785ba0ada18cc3190325133e23b85890817133c2054637895612b40684635822e2acc051824887f30fe4521433f9bea381c031833f1c3909f613e83a28c67015c05e8308806b00ec01a46318146046a0bdc7cb052a2c340bd442f885e0cdc218462f885a10c22f7c8690bdd189e3138a4c8c5b046c51f45b394a6278c2d940df81be036c198425d99de0974678436d93da0db2315c24707ed17166e182cb1b8914163fd850487530ea452640c7828e290c06985c5018d0e4e6478a4308320e4a088c5d102210bfe17f85188c530fb406883e99c260fa470a4393853a0e4c174451b9b5e291c6d18db70a3507ee70385ad1c3a16242cd8e9d1d0a3ab474c81fb0a3115b67098e1507da15b415d426199de0984678462782b61452306c42f086117e64be897f14bd17be52381af15e20f322d1c86901a50cfe1418de884d70cfc135451585de27741e042a7854e14522a3c2a70bf10ba630685ef0b4503b6174860d0bde03b20cbc2e90bde18340cb453b854e14ea0c0c2e9054e06020d2c2a70349141e15385068a3f0a9c174851e8a7318342f7853888170a9c20543698c1a17bc174854706d10bc6174860d0bde151c178443185d210c2003c60d0bde151c00343138bde1834189446785d2119a139c2e904e504262f78108828317bc3068140885f17bc306842e842f17bc306821685fb17bc30682fc883317bc20c43198bde183418c454d8bde18342a641878bde18340c341138bde044a14ec60d0539114e3068452801718340058cc519b103ce15380f284d70a9c135462585d2378a311c60d198518863068cc08c3f0ba46f2461b85de14ac1b2416f8c1a0ba42f7814108620b9c0b74519854e03bc28c461785de185c284461983fe292230bc9dd0122292230ac60d0bde106414e8517030d108621081788c2724642f6461194a6277c2d9460f89d6070a1bbc37710fe0eca2f2c367165a1792096ca3f123204b22dac4eb065d0c86529887f0b690b9e6d685951b5d07d6674832083e707cc0fa80d884c714a452982ef05ce2cbc1b3426184c60984068460d842232e21cfca5109ca0e7a305ccdb19ce150a304c2bf07530eec54f83a88a4b1f2c29242e1808a0b82303c5891d39181640b8819019d162e1fe858a832306640c846038856064a12cccef04b233c2300ccc70536333c2c7441187fa10420bfc5ef147e3024097817e8bff0bb4524417782ee17be5ed8bdd018116ee6688ce30bdd14fe1428dba89cf293426e84e68a231dc43b980ce89a32054288439989ca0e62208ca49059214fa074c3e911a603a21e8ca450eea0d4a17ccdc305f237121e7c17919f2343a1dacdc30b7637120c1c3710199050e1e78ad307a1040651e80fb02020ffc16f4037875a00dc1da40ed8a8e03b420884d10286060c71a41798a8e05e20cbc547032d064e2a381928653151c19444598a8e1162098c547026105062a38140885f151c217416f8a8e05ba2feca4901a207fc16183b281d303a406845fb87fa29222fcce91149e0cac74e81a508fa3a142058e7d059a3ab21bbc377110629222fbca450e0605ca150c2a1149517d626e839c83bf36f40ef420594a621fc10245f394a6284c445837a8a2b37cc706846f08e211dc22280f30a2a09ac19f843f1d5a3a742c485ad1c4210f42e4c32d1bfd105620a8a508243290c2e481208be3370c4378dc48bdf0a6c67c45ed949623cc40782b88acf3a9475389830acd17ae3d687bb14bd0fe62e4874f07f1051650987750289019603283ba84bf24dc12f4257948e06ac12b42a194260a822f4c7ab0f8e0de22f3ca3d024e167a2f2ca530b9e0dea2a3cd1d00da346a099c5470266178c64c4133826632c22f1cca3194a32445588c8e85d3376c6ec837705d229222b3cea50ace3a9a2f0c48109a9143e177850f06f9177e048827f00df2acc120406b80d601bc1d945dd89b60afc198450b8332142a2edca3d07fa011c18e45d98c86191c06741ef83de07ac52e45d798fa106c5208cad195e07c4647836a87b729240b383da87e71fb408283f28bab166c031ce1d1c3e0cb46ff843280bf018c02f8a3e8b9f0ddc524887f14950d3e2e785cd069d07ee75482fe83eb07d40fd81fe8b97292c44589150721170e677826119e1170652483b3150a0ed222ac45519b6339a23ac37706a111ce479887f11d506860d0847483130684239417982f206220b5c16b1961151e0998cb288eb151c23a432b8a8e3a2a0cdc0ed1c32) (ReplayFast.packedGroup 6 0x331c22984ff0882083c525864b149e336c22b8d99041234140c2846514a608ec748820b10fe38a476f848509560a340b98e7d13b2274c1ad85150fa232445f98c7b02b208340bb854f0c52140c0998cd50c1618043308641050a36840ef84df08ce188423584711d6a10e415581a705b216fc48a89110d2a37a46ff8599180e11f2155ca5310fe3b7c24284ab051a39f41d489d3113e1f440dc8de912fa3a9c153419f949e292c325820f14a621fc66384531dbe16cc220806909fe111c29688f306a20d646ff8eb50bea160c1338911123636bc63d84850956153c73e89d913a604cc2cc8cd308aa0cdc26d843905ae1a6c4118821071e0ea428a81a7033e341414681730d3a0fd4086815917e6336c34a8c9112fa182c300838709b218a460382fd1d4e198432082ab041a368c0c585490cf216fc0ef84650c4237a474884671c1611ac34d84df01d237cc21e8e070c750e7675286370886022c1ce46bb89020d9235bca53037e1ada032c06507811abe08b86ae8d4b02f41df461382c21a920a5c14b149517ae4968a4e8b67083c526850194a611041088a4b10fe121452742d786ba0b5a226c27308d10a7666d85bb0c020a740bd850083f7044c28187b117e6331c30085390c82107c6d0860303be0c542f7865b1c1637cc71081fa8897142c066444790ea1ac21bfc7bb06fd11065258a13041e294a1acc61314950b5e16b835887eb140c0bb439d80da01ba102c5eb07e901a618180690d5228f20c0ca530eea284c1024069841228f4108820f073a105435d82c91bd2113473e84411d4a3a4452782c50896111c6828cdb0536294c5258a1310fe16cc663845308ae192c71480691dbe0bcc1b284bb019227d44f889d90f9637fc6488181099a058c40788ed11323ad40bb8d990b323854227818502d6326466986ad0d79060664884bb022e0cdc66d829b198e114c22b84ff1b5e1a6c16a820d00c21a6402d8035009a0454603862901a2136418d81130116366422782410266326413f8cd30d5a31ec5f98ccf0c163ad429c81808d7b182c30086610c820a1431e418199c6060235dca531496284c43f8a4d13ba08441b246b994a61dd435ac9e309550e7610886b5149613fc527820f14a621fc2428a4d15820afc106869907391ade4fa82f28d6b083c5298a1314951ace0fb80d086ff24141bf463d9b42077c6de85ef08c2382c233846f0c790dfe50489d906fd199648c86050155125e0d18665092d17d60c685f4829718140a546b19496245432583508517041c1454699834e1a62357c10f0e6a0492192c325064e03ea356c5030d57145c32f46a9947e017414c869e8d4f3ad421f46a583ee07721ccc18d07311a8e03680f88a231ec428883e08b1f333c2c786408a07106c32f85030bc91a8637384e08d3f28fc20786308d3b292c325887f142623cc1a885831222246c2f583e08d3701541b081148d33067c06646978eea1ec434944e3942e292a256c93b09c512ae1b38b2f06c911f62f78e0b1c4216b42c485071d3a3a1423e859b088a38740798e0704d637cc21f865b1d5a36dc7528ea71b4612ac25684d90a991a4e1f08afd06f11a4667c83288c7738740c4819d0c750c5e20f85bb0c8215246dd8dd10bde382c71085ad0b12141c74e8e8508fa166c2228e1d01e6381c1358df3087e196c7568db70c6e368c18b86028cbb0a1432e432194a6284c190415f82be29420bfca3d17e605fa279c0150026005c279468d9ba2119a343cde908651a1618f8d988a37146c526456b948209fc2b5466596020de2313c09f0575116673d85ef1c1611b4238845889bf291c6d783370cc90d6e4ee862682eb137c1ad40f381e605d20bcccdb02f11a0e70e819c8703263c4b983808d0315246dd467d9c3e067233dc245019d135625a84d48cf336bc5238da31b6e0cdc32d418f80a603420bec17d031d0fde02f83f68cc7044c1b5465d9b7618fe6e885ee8bab10d42ea46238c4218fa30fccc7199e1074331423d948209fc11e856a87773834710419b886a10cc70e819b033a0eea22dc6510cf10bf666382fd0536180a22ccdf30cb90fce409809d07e5030e008800f0185062e22c818a826304c40c541858262116a079c0f3030905f6079817c88cf187c23346218c3e37e22f7c61f1bed05ae0b58622826704cc31143299a2a0ca22f2ccaf0c4116a62f78a4682f705ec52244a98bca294a0a2c64b02890e8605385a883b7076c5244035817a00d219fc33f09f5064e1d08192894f129c25481b08a8f37cc7068e21086a151a33cc8f30a6919de08b81188bf317e4753467580da09e41f0454d8a9a064a32ece211c0e1972339c08f017118de31b8ea48c7b11c4710863c8ce3045c14981708c6b33e4210462599b616ea189c10f0c6905e61898178899f11a470584711c4216b47488a4f149a39ec16684ce881711dc205442b853a10721d0c217053610aa0e4c1c914e20e8209ac1350c41175e2eb86208be3373c31243bb9d0a0cac28343a7949a0eec54d83a685f717c40c942819d4a3a9c14084ad09560bea08dc11b147d18c63188a3e8bdf1ffc2f7411b81460a6408d466f9b5a36da31cce9d0a0e11f47428e7d059a18e2336ce0b0b3611bc21e8e8508e209f62d685890a0d07ae0f5827c8cd70cac74e45f18caa10aa2d1cdc31b8a17c42d144239006)) (q (ReplayFast.packedGroup 6 0x294c43f803a8bd3139402380708b83155c15a44c98992284c1048a4489931704040807f0991179e4fa8567161e0dea2e0c65303f516de1418e1c8b671bfc25740e3813619ca06dc0db01c60eb2100ca430ba626a41004009934a00221c7c919071d03f651e81b101fa03422a1ca451496284c26685f70431002648f800887e7086452941579482055c0f481c8826f04dc2a183f2872705dc1c945398a720ba452040198032004c2e7887f0c3215da2ccca3d0176179a1edc3db02ca0cc222dca41007a014a0b5c16b194604cc2a78c7d18f62abc652430990f6116a0c3c187061110ee0c3843a833f067c52545839496284c296426f84de290a101c92f0405160634b8a448aff184c5214399873229422bac4e514a10e061c08a4c8513294c1be8b2706c909d613a8a528133023404c425b8512096a1bfc99b06fd142e3498a44895b2214256430f861e142a1f9c08307e5112e2258358811f023c1b045678b6e294a2abc01d003207f20a7c047029d153652482c307be170224ec2990aae12722a1c93b149d140609d836689d717a45224139949a056c27581388957294c2558a4e888f140452442df82ca0b7a1c9c393088d14962558a528a330b8c1cf45118a4a291217fceaf05fd140e3ba89df06f9122652482c909110e1636c81690e4e0e12280c2bd075913b602480fa8157292c3258919015513a61f183b0824b043c09242d181820b421acc3590bad13565228a130eea15e428844bf8902294a16bc9dd05ad010e52483fd008617f2250c4e3148910fe706846f08e211dc22280f304d610fc7568e9d0b1216b4248c2831c4111f636c81b486e329241b882bd076511ce177852f06f9112e32f83470bad06560ca87071489111e6478a43148231ec1a3856687a704dc40383d2888724b45264441948a1dd40f1443b8612190220cce1f0b3510061ff8162804f009c0ff4057947e02ec066805702050b862728013002a0b821f7c1bf019e086420240fd811a03f2186c30d089500de36d8218805700dc01543eb949624642a283ae87af063425f8a42878f277c1e343c98eea033c24086db09a90f1e44584ec876f012418e43af948a12d40b9439d9486063427f826e818b29340ad80c4871f203c239438780da1ec42ed8a4084b7100412d4361949216041d74359889e290c6488c990d5902661f18099024e02e2194c2c9076d0c5e3328a4a861305dc2278c990cbe18920f5c1eb14810bf67568247887e091a16bca53142621fc1b242cf99b6153215bc5f91d4907260e48a40855728fc604812f0831091e077851904d6138c0be420594821bdc1238204853f2924440843a8407200c25041fd994632941018a41068e290c0fe86b2853b294c4fa85f2851707fc2b8427187aa099c1f74039948209fc01c426f83da01540f0425b89d20faa0fdc209148906e651e809104fe176a0cfc1630792205c2be40df97e628f451f8c09025e0bf2017c303041e294c0178441149e1ae443f8a4a80d312cc34b402f805e28fc02e82990d3e28f201dca5313ba1aea017c5b309fe00bc145826f0422110406f820f0b662b6c01786fd0dfe292c3258a5310fe01a40cf816312320c1414f8a3d01ae00ec0d9419f9a0a1104525864b0976083c0178eb50b66037c5278e91082a0bcc529887f06ca27640dc8337041e294c2d980df149e110420a82f313ea37fc525887f090a39f41b289d913da27c4325802f1612127414d8cc708a6336c22b8e910dee324475a86fd020e38a476f84ff0a5a23cc1a8835910462074152857512221a5433f86890d1e36bc06b8599180e307c24181b302d6044c5f988a100b6334c22784190c2a37a40f08ce71932179430f841f04e2150c19486410c060f5c0c585491b4619e4140819e837327d46ff84851cfa27b44f88b09093a2b6c21386f7020e3b7c0348a3d0536331c2298cdb08ae36640c283371b5e119427f869b192238a4525815d06ba018402d86330076162c0268c07053e37a431484d902260b64139844f12222fcc23481331932166430a847119a6197c30f83170c160ca20cfc46503be09cc31140df805e16cc083857e805f28f406f8441033e105410785b3149e109c525864b14a621fc27f852d11e60d441ac88231042160c51e82671222246c16b869b06fe12ac16784910c360b544e98209041a01840b9869900b607840178271011606e412040df9b320cdc220819f082a083c2d98a4f0536331c2298cdb08ae3a4456d84271496192c529887f1c523b7c03484ff02ba0d841ae820905aa084410680611a0a1a4c1468173090a12ac167849105e6186c34c805b0c660c2401d858b030a1eec1ce87d11922013473e89d313ea301c06f829f1bd205dc26c86291bfe09040b182d9089e056c6d789110266326463d84650b32334c356829d04e6182c1948469050a11c423b81fa837304340ad8386833f28f45278a4b0c96083c529887f1c52331c2298edf0b66110403484ff033e366426d815d06c20d741308cdb05aa115c74882091a0a08ec0c28211041a14042558491051a0aac73e83a913a60d6c28a87d1099a058c421883f18f605640bb8eb50872227c0dc854f01a218a428186991bd225f4099809b19aa182c30082b71d4e096c3308641021e0a14124863d078e37fa155cdaf033e0cdc03485b309b605741b0835d04c2) (q (ReplayFast.packedGroup 6 0xa6c22b45998016335422a4591947e3024097810887470bbc295827484f30e8c2f541ef80da09e428541c983de0722100ca430e0608022c6c7030529080652187cb04010f36523822b14be26841e6411f84ce047a2c5c6eb02d115c627d859a86d30da452443df82ae06c21b4c3df0af50bc617883691d55018e21a8062871725641c54291822e0a4425d4569805e292222dca4b1426116a1c7c64b14260e3a145ca4906e60a2a27dcdff09f5063e52082c309ca063a1abc37916020d5a26fcdeb149210d42db44c389be130c32d40e3849a0f8c0714203901e224c10145538b2214ee2e78a52885b196c2f882e70859122652483fd0911069673d8e850a76138c0d2432189fe29420c0ca5303022cbc190454b837e294a287c17d0ad203ca274cdaf148e0cdc232413d8b1204f2241c77d09051356522823f075d13465218c8f068e1302266c60b0cc10ac61588a42898f099c48c862c811f07fc04780d087270e4c20f446392320452230c46108c60b9c6dd436b82ee0daa211c423148d130664c865e8953292406c8570893f24b414e448793be293c49683a288fb0ff4210445b949615f40a6445999ce33f20a1c14314910dbe1b78a4c8843277430b43f18b9e0dcc2544319998e0a6c18c42d994960ff452483ff10fe0b621d6c4d1047e11f410c438d871a294200cc09b00310e3627f830307310dbe086836f165a0e321d1c5550a960df21b1ca4b1426172a1b0c55506f504fe09f80f686a7294c3bd829c86470f0c59283c48623085c14d8420824b169c122812485fb155428742f5949207fc1b042e985de14ac292428f87fa011c243425d837e179a11bca4b101e08da11ac11705220a641468a3e846702940518175947e1f2c3258174846332946518cef19e209743c8828e845b14a426042079492023427441399126225452284b309a9048e0b282c9149a127c49683f082170a74527406980d2291201ec211041e00f45218123149a042c5248de9040e39f4648816b0016290c14d8a450c96284c6828d99097600bc3e887c919b6291c22b818502ee08c43308285148a05dc509887f099a2064325816311da23d475a89191dbe34145278e910a4a1ae415b889d113208cc09c8e150c8237fc71485ed0b65081e0e08a3c8273081c35b410b821621fc0918a4d0592136c01e8a43041608340db8a450c96284c09c81b30b1628f209cc20f148a084409c8a41005e291c0b1889f0a4a293a085c123149a0b2411a84270aa608b408542358246293416484db041608340db80610b1628f2116c3fd1479077e52084e503d2071209ece9d08f20bf2091ca4f027a08445228a13041e070c52482cd007a32440b5817706b233546ff8e290246002c76f829b1a0a366466d8457030a182c3308285045a0b2473d8e9103be22544498eb50bfe190430085bb00d2199a0efce911cf638a476f8d05148a3664308860103bd08b6107822d1d223664682829b007a32440b5800b19b6115c0c2813d041e05dc1ac8dff198e334c6738cfd0cc20a143008641059a38a41088a451426070c6cc8edf1d6a17fc73d8411147908ce1ac8cdb0c0108c6648816b06b23354305422d8422291450981c304a2173c524823504660eb41fe8a3c83bf190475a85fe838721fc242413d8246083c5228211053a293a091c92d149d00f6105820d036e083c522864b142608440b983530dee1c1c0368a4102460c8c01e80cd00020ebc51e84c705ea24b4527410b845a08bc284403d862208445228a13041e082c10682550bee048c0b986f70e0e192c1a9806d0646189452084e50f9606dc682803d038608b41188a3d18fa01b452084e5074600446ff8e290432042c60381130bae3664663854f0266334c3058661050a301c0058455030a165c1f68eb51dbe2fcc2c682e9027a187c0968641148e36bc6d0833708b6077c26f846506ca119c22c89dd1bd50c461088a451426083c105820d024605cc37b87070c960d4c0368323148213943e581b7122a0c445228a1302e61bdc5208001075e28f426382f508b50c4603083a3062228f42cc858d027a0d8c45f845b0be5189652281730dee2904325835300da1c1c0ad860f14790c8e5208a4d02b6183c51e41239c522914509821102e61bdc52084e50c960d4c03682550bee0864383820d07fe058c16c89150246291c52084e51d6a0864105820d041e2914509821108b60d9419189dd02b6292431281c2864737fc52383371b5e31f42a781330016086476f8a45142634141088d9906ca18444ee8cc7149237ac669828308aa06140bb84650bae09cc3058661050a36ec6e8845909be36843208cdb0c01048e526815b0246070c19183c10492293a312c03d0b7d116e4968a4e818b293415f80c48747290401e845b06720e8a091ca4109ca06cc0ad8644821701b401e8a3d01761a9408581228bff29246f582830c7916ce6cc863c8823104452444a78f96045c0a8414f829e2902082ca4b020a190a05aca3f0c96246405a425194a624b4308424985de14f42958a4910fe1492078c07f055216ca075c251148d00fe07880eb0a1100c6018803f04910d7e04980910bfe0d7a095c4a70255188e520818d0ad50a261448a528c3306fc14e461586e60d92309ca53110a00ea144c48113be0a22081c051020517e627884fd14b9009e01383b08beb) (ReplayFast.packedGroup 6 0x3a1413e411981aa007c0118199148206b45228a53034e0654095807d1b5a37a443f8c7b00423ad408c82670bd904665278a53148a284c5218173147e04642c88089012a14c40518676823329145298a13148605cc51f8a3d023a04a443f852513a626a468287b1198e153c2688ccf068e323c5f9836b0c2614e4305866101be368c2dd8db70a9239f426684610b6604bc60487ad0f763b7c6ff80a31c160464237811703b20fe42e280e90cb6388466d8df303120a6c306819a825728f422883fd0d45042e328859080fb06b46828a45033229043d88cc7034e31ec2a784d1199e290c1a38c8f17e60dac3098a53142606540b980df1b4601f429c860b0cc216ec26684610b6628f401180211d6a29145298a1302e628fc207811d024e294c5248a45142629346d18daf1b6e191c2338de91cfa18e40b98a3f1dbe047409486371d2211dc1238ead1d3a146c2c4407d94a629246f48e7d035a34140cc8c7b0a9e29040d384d10a7229143d88cc70c1619842668ccf14860d1c6478bf306d6184c2308a13032a05cc06f8da30b7616cc51e8a3f025e302476f80230042165431f807d1bfe129c2078e0b1d6a293c4d48147023a0fe40948cdb057618ec14d8e21000e196c6f98e071c3a06742c485071d0a38a42cd407d949a136c0d68a45034e290c5298a13032a05cc5248a3f147a008400f802501aa293c2c88089012a14c405182d9022e0d04316407b882a042a03bc1ad1a0a066463d854f1482069c2688539148a1ec4663860b0cc213346678a43068e323c1b5861308c2294c509819502e6037c6d185bb0b6628fc51e80230042007c01280d502be12e425884bd1d6a01dc1698a4480ef29246f4807714a6292443f8a451426121452740779cfa01dc527807b0c7216541a1834d0c7e047409482d90c7501ee5228a4314a6284c0b98a3f00f63a445278e7d149a294c0af8d050a9e134429c8a450f62331c3058661099a333c5218347191e2fcc1b5861308c2284c0b980df1b4616ec2d98a3d147e04bc6048edf0252049c31b840b0b120cdc31f851b06860b646ff84a71c160fe4074829b1c42336c0ce80071c3a130c291407b881e047203bc7b1198e153c2688ccf14860d1c6478bf306d6184c29c860b0cc2037c6d185bb1bd236b46db8549148e39f45298a4910fe3ad40af84cd08c216cc51e8a3f025e30243d687bb14263b7c2618df31c1a11bc03b83ff1c52058c238879307f2293c292814703b20a6c4e98cdb05760ea42a34077949a292443f8a3f147a284c07d833b0362293c1748287149a28fc51e8159074a01dc095807b00fa189231dca431bfe129c70583f908de03a471081888c73368c6d786471b6e37cc2338e0d08de06247108e2306130cb46ff8e0685b3294c509859112260c2432882d90665146e5228a53142605cc51f812f18123b7c6828daf0c8e37cc706851b065a388414d819d19b610bc031451b9c52146a184ca5314260c242c843a98b8a183219dca4d058a0ea4039833a8c4b028c08c4621948a294c50985910ca20f820bdca450c9605ea30fc5531495165e107852482af290426e815683fb165c0fe45a79b42169a0e6c27f02b613740c681cc8c3328f451f812f17e630246828a41068e31ec66d8192845b290452484dd02ae08b21bacda30629018e03184de83070dd40c141a9925a293a0cac107035229040ca8a42893729040c684e509350cfe6ff833e8b47168c19b8a468b671a342d984308bcb05dc2688c7c8baf323c2eb42a79d2610fc15345e38c7e15242d9c2e71b6d14b66f4889f1bd50d8e525864b06c50d761ae85b2818f290c3e586f7018d050e5258a13101e14b40a68142820728fc094810282ef05dc32f85e50bc60daa153cde914923a4c15346178c0607f432a461388560a6c1e746118cbe145c089432b865618e2132c91111de23aa09dc13b04ca0df2300c6550a2e107a2ffc53d0bbd17de29c860a8be70dac32a45f19226223446045ef9496244c44683908bd7336c14d85e799c61a42089c1130cbe17942f186628baf16dc64c85e509a231f433144cd88a613322e5c44f0a72115430585ca824b24c409241098b6e04222a4cdd30bdd119e6e986208863374c2334141828210c2230c54908c116ee2a48dbc850b0a1423045a7850a36f20b5c16b19a516660b58cd4801705ac00541338266334a29cc13319a9113e099800a883b14e420e441f8a72107a20dc53919a105de0bb841a875b05dc22741138226106a188c8930759023e0478a48830f061c188435f80fe0d7a24bc1a9092d097612e8a528b2318645294179830e05e2184c80f0611163637b87c70f5a1ea22c2c58d1489127e24f8a5285af0b5c529401991160062281c50314a514d64f48584892b025430940f1810203c20e1c1c314a50c8e1918a4a889704c424a4383906e20d41c14359901e14d2098c13102ee32440b583590b3216ec0c5866104123412098c209148a04c437b8177089e04cc6828bf3089608245228a131495112e2c085910b4e112c2f341318262175c0bb413198fa153c09982091a0a166409885bb0cc1133622a84cc8bcf04c42dd86608b97198409844cd899a04c22ddccd50c1506160c28133089e05da0c2c209030916de089844e849b093404c41859a0a169c0c2445999b60a6c22c45b3858a05722d3ccdb0016))))) (q (q (q (ReplayFast.packedGroup 6 0x6f40ee419b8bf214cc254413794920a0c6ff84691d22293c6f58edf1b4205046db82d9026e13d40cd42e994a6292c50984aa85cb1cdc2e883c88353294c525877503520b5a16cce7b1bfe0a0c2674127824e2942169c6ab02ed0a9e528863305ca049a144c8fb0a69051e6d682f90c5d034e2ba814706620ccc0388165074216a406980e709160712143c04707fa0b241478acb0b6909f65098580839311740e4427b949619442f742398b06148428c421d885a37ca0f1cc990c21077602f810f0e6e07720d6c77514a5009666d8024834f174433d41a58eea284c1e3419f8cae17aa03ac075074d067632d846683370be432d4199818209b41f04129907204a203ec68100f905066d08140804b195c01241978cae10aa0a8cccf0bcd051e0c68a50828316ec2f1413d9a0a008a09bcedf1bd629246f98e0d092210fc2d68e7d03420cac14485708257294c17686b881d705b40754129908a37146d6865c824f06dc1cf411d94a624b4281411994a6140c1b388950901042e49884a4812f28fc04b812704f500e652080cd032200e2076c41f0c06366431785c102dd037e3e581e318fa05da064ccdb05360bea03ec3370c7d01de14d858e80c70d1c32b8d0519b60096671802385360f3a010c0630b35007e0d38a43035a29140118021032a294c509807704220de400f84a7148d007e0d68d05033229040d38c7b0a9e134429c8a4314a6291450980770c1619842e58c8f032a0874604834704222fcc51f8a3d025e10ec23086191b4616ec2d983e10ca20de476f801f004a035403e857d1c5203242fa858b01be29246f58d990abe0c542168e7b08ce37cc75a810a819338a40d68a45032a01dc5298a1304220f8403e857d1a0a066452081a718f6153c26885391486182c33085cb191e0874604834717e628fc51e812f0876118430c8da30b7616cc0118021003e009406a8a4d1cfa032473e8e29035a29140ca807714a6284c10883e100fa15f468281991482069c63d854f09a214e4521860b0cc2172c647821d18120d1c5f98a3f147a04bc21d84610c32368c2dd85b306f2045c66d8edf0046008406a831f1d6a293c31082151bfe331c0a8829b1b5a001c306865b08ce0cfc33640c99b32157c18a842d149237a42338df31c1a11bc2388a4f1be6294c43f8a451426290c10e8a3f147a04bc1f0865106f21f1c3e6811717e6336c6048edf068e34146478621037e26a410a86eb0a4a028c6ff86a105e6048466380c913b209ec0a8843d1c0e0aec14d85c50252049c6d685ad1c3a065c07686370b123a1c21b84791d3e0bc417f410b8a260a9a06fca41132a0e1203eca5300fa24ec527407d835a069c5218077032a084451e80230042046403e8a4f102e294c449809d148a284c1bc8117043a28fc20288030146131c1218825033d01f60d38a43191e06b45228a531426065403b821d03322904108861918f630241a38bf31a0a28fc51e812f0876368c06a80250042008c2a784d10a72182c33085bb0b9611842d981191b5a36dc449837b06ca032440b809d06f21f1c3e6811719b63b7c00f8d990986119c06f8d9914a6224c5228a13043a28fc51e812f06f21f1c3e68bf319b6302476f83471a0a16f424a89d7198e29246f58eb50b8a0a6c0a0855f1be6137c73d8e0d0922144c0ce846f031201f42c48e93034a18846ff80ec81bf293406f855f13c627646f48cc70b8a37cc14d841702823834094812708de042c20280a31136131c0cf411994a6291450984a706f1042e52686371cfa3a4c75a807c81bf2934524855f147901f621a80631c4606740c4813c80ef08440d681991482008c00f8077148a294c509807d05a6291203eca4910fe12145274077803e008c03681ad148a294c50981a7148606540b98a3f00ee28f4010802501aa293408c8a4700fa11442af86a301be37ac43f8389072e042c1758137081e129c5278531014624f41b083d481bf066452081ad148a0464523807d004638a43d88a531426069c521819502e604746828cc718f6153c2688ccf068e323c1b586130a72182c33080df1b4616ec6d78db708ce39f426684610b663b7c01080d51be638342378471021637fc1418eb50a3d042e5238a4514a6284c2538a4f021605c208cc11d1cfa293400f8023033229040d68a450f62294c50981a7148606540b98d0518f6153c2688539198e182c33084cd199e0d1c647836b0c26118406f8da30b7616cc51e8edf004a04645248deb08a2157c6f986a3063e0ffc31f8e29047238346ff84fb08de10f42cd8471033a3a142c48eb50a0d04760d68d05148a066452087b1198e069c63d854f09a2333c5218347191e0dac3098a53142606540b980df1b46008c00f82d3098601f43374119835a3414522819914821ec466381a718f6153c2688ccf14860d1c647836b0c2614e4305866114a6284c0ca817301be368c2dd8023003e04ac6f4807d1b5a36dc2618549003e008c0cc8a41035a29145298a13034e290c0ca8173025637a43d88d0518f6153c2688539198e182c33084cd199e0d1c647836b0c26118406f8da30b7616cc6f98e0d08de04646cc801f0046066452081ad148a294c50981a7148606540b98a3f025637a43d8829b1cfa28f40978c0917e6331c76f83471a0a323c63d8e2908e2336c0b78eb51cfa018c21a859b1c46) (ReplayFast.packedGroup 6 0xd7427f8a3f00ba292416483fd00ca15942ae81b1011a0664019415f911629245098a4d0eea098c16483fd14a2132403d84db02be0c2c2b2808d0a11057e4458a130ca2057a09ec6a9041204f20b4c27b02bf083c12e41498dae090c400845a827b292c523880f0032244c07687751116284c2bc8a4f041e0ab412e413b8a2e1302019c033075503ae70380790c9901ae089851700d500ce01985a1052e045c075413981220f94129413788f63a42094ce850251041e0d181070a1504d66d68a4708ca1a14142412b8b1211e2094c5891d3d049e7068e22824b382c23641239c16388a08dc45308ad002e00584548233114c22a41099dbe1112077cedf01dd040e76f826a81fb284c5294027804e2922057c3cb015d02c62bb80b081e302241af407b884a01ea076c20f14a503ae1ab8a4481cf036420e40df8106125206dc65301e101f603e80c281b305dc20d40d385960cba03ac0750af501ae084865e80d309cc2354037949e006452581a5041e294a012c4f701d9006610480df0032284c525401980d6037c00c8a4f0b021bf437f8025041e094410c8a4a804b009451e84111499009600c80df00d6160437f86fd149e083c095401981be00645098a4a8033037c528801900d600f4525401994960094523810300d6293c3258919101e006406f877500d6192c2478025148e203c48c810301b6293c004892d13be147412881d70456034c11b81d504d220c441a85cd006e255a00cc237105600640ea4025949629041c6810301b6037c3ba806b14a228f406c8a4901fa123c4ef8a4f125a02b413c851d1dbe074412889f1112a224c1d780e71c523ad4012880f046e034c4188381027500965288a3d0206037c4ef8775149e24b406c8a49015a09e40738e7b19223414035806918fa153c29c860b0cc202ec07e8303050637ac1668a4103e2112c7488dff1b5e13a4139846908e211dc1238ead1d3a16242d68e211c1601f40128663180e0a6420780ea81b3292c06f80d914a200f403540d9949e037c520806b01b2292a081ca3d0382293207ec64b1495039e52084dd031a055c52484ff017609bc06882f706d2103420385330a6e072206cc64b0eea060428e823880d7292c06c8a3f01460a6452780df01ce083c03540e7949a28f406f8775149e083c0c0841080d7284c3ba8579090e1b841288895112601aa06cca4b149e039c5288a41031a28f451f80df0eea284c06c8a4101be284c3ba80e7149e24b44ef8a51031a28f4056804707fa03f411e849b0a9a040a06cca490386147427280d88207077c04740fd9426083c0e140e7949a070451e40578446089402b40e581fe058a06fc20f14a503765f982aa80af28fc14c805681b7282c144406981be04d202bca4906e628fc520818d09ba055c294836907be015c160828b09e607b408180e500d10366520821b029e0a9a069ca4b122223bc1e140c39b5a291c34080288177026c1f185768163291c1e98270815f07540d782670cd102b630f86148153368c6db84c2813f1a14306409799e2093c6774087803a006c17c4079813e02842d140158026005417c40698a12036c06e81ca8033083c00c806914a2292c0c6819514821ec452986e10346277c3ba84971426224c44a827d022e15e451f81190aaa028c0354069841e00645258a5114a6277c3ba8a1302da0d9420189370af900a631f868502810066525820f14a61dd45098487147a017c0348a410f62127403c86a90c960514527818104a20c845248553003204e40f0804d012209b41fe80290bf901e6525820f14a61dd4509806914821ec424e86e113be28f402f8a47035229445248091010e192c2e68119149e0ba44de85531126225409c8219096609b410f80e1072a04940ee84fd149228f41fe80c3005203341b8844703e607fc03c81f702920792043c0691482083c5298a3d035229240488a5114961dd450987b1093a1b84243805f147e046c0518267149e09442a98893112a12cc172806b016202a405685630786079413683ff0afe025c08185fc80d712cc2f0810f0cb101a61c6806b1496083c5298a13149e09444498895035229243ba8a3d008e0ff40438091096601a40f7826d01f1021e1078a53148e293c5258a1304a2224c0358a5100be28f44ef81a90aa622540d385c70b9a086407086db1492021c27e84f102be13940238eb50c960eb46488c9905a617dc3ba83c7125a37ac66d81f11dbe31f40f5836b033e195c67180bb015e0b6c11b40af87fa011c2258a470b8e293c7148d99050a09cc16c8141025204f4069821f036d021e52483fd03c20e640f681e9091a06dc04385fd015e0eca05dca4907fa154c12d82c9095203641bb8449010e049a057c0e7024501ae1078a5314961dd450981a9149228fc51e806b015e02b433a80910bb501ae51e820f148e06a452483fd008e017c5298a4b0eea284c2438a4f04a228fc14c811b112622540d383491d6a29445f983ad1922326416985f7089e14e422a81f10556067c0c58409082604bc6048553078e0b346d68cdb1c520864070806b017602440b481bd063902ee2788a3d14920ff427280471bd607c476f8bf318fa07ac0c384610d0209cc09b8d99063e18fc16c825b0592066a035ca3d14920ff45288299069207841808399091a0c1c0db83fb0176021c03580fc837b)) (q (ReplayFast.packedGroup 6 0x5420d0ca4907fa0b0c2a684210159063e5258a130c9608da0c3cdff034e381c09385ad0342086c20c82250d0d05f614d869081f7331c2db81330bae182c6478a43148231ec1a3866301f504fe0bb84cb066a331c0be836a8083010409f414f8dee1c1c2b54053948209fc02384e5029e014c11481c482fb323c009c209002629120b3ca4104fe011c25b415783d607920a2c1f9020904f632780f2823b01f4173863e81e70cdc0ce40ed866e0742015ca4b041e294c0158209148a1dd40c08a4e805700ac2088a4c80570824522820f14a600ac52585cf043a293a050c17b0141034e525891310ea0ae2015c02b149500fe0be815701e500ae015820f14a500ae1048a450056284c01f8a4e81770dd430c40a189f237fc05040b182ce058a057ca45142600fe5228775041e0882015ca51149603b41048a45149e004c52180af149200fc1438a4d048a0c0c2b0802b0eea284c4ef8487017602c451f858707360e1c1e8833d0b2d00fe52080ed0412291452780af060629241fe801314861dd450982150882156c0a2820f0af2086408b80c1147e04f412880a305de074c2b78a4d0b420e6c01f8354805708245228a4f14920ff4057830301da29243ba8a13034a222c52682c909b601ec131802a81630824522864b0026290c3e5830307fa1dd45098145051a0f44520870700da011c170818f0ac102be52580af0412291450980ec815f29440768a4b09120824522801314861dd45238a4f135229241fe8a4d125a0f1c12284870466083c08e8251030e075c4f8889504320cf425a83af0c0a15e42e8811107a213ac51f8a41016202bc024806d0f6a176c272839b01a5052632780eb866e1932074ca4b1426291c113891314821ec437b838310560522050c0eb014203a209ec21504321492091c937042503a66ff8de91492134c091813d01d1085e51f8c09025e085a115c1e103ca0b3474984ee845306dc19c40eb9bd2050427c8de91492134c09180eb057508966ff828307b101762d68a5108e20172093c3bb0612049a0dfc4c9037d088e6f580ee8443294c43f86b480bb181c095805c81df0a0c6ff819d02f616b40d0864d01dd087e6d686810395025e0a081d508e211dc08480f30206078404b8606843b294c509825081df381c2ce821d02ae086a02ec1e101de017210dc66b08f6042410d80f2843b19ac23d810902fa086e08181f783c207940fb84ee811b37a40548e070119011602280e8840316b40fec60703c107de2d28e7c801707c400541f582d6002a0f9c599001507c601b859883df078c2cc4023832e008a0d7c087002a0982014c1dd005105860b08659042209e2046cde90119025e2d684d30246025c0d741cb9b5a291c0e581d103db1a1427c41a99b5a291c32781a883930a8c521412586ea0872053c1c90b920492046c1ed014e0232054cdad015107b66f48a490b3a189c046cdad011a291a0f5ce9109dd06be1ba821d1c0d06a60ce8685035d069e0d38685035107a63268685043903ee0cb80fa800f05e41678da3000d00de1d6803700e9078e2eb85b703c5079675786a681df3ab407741e19d5a1a9a0eecda30b75042675a8108824b10c409241d584e604920e8c68d08d1072e2188468839310c423540d981b207d20dec65703e906be2168466835310b46fa41a78cb637d20d1c06d04ee0f820cdc42f013d064e2a08192827304e45294019902a00620ccc18b0269065633084cd026900966d68a47004a027a0c9c3db07b9015602a825680d701ac03a418794a6284c03241538992054a0bdcdff0506134a0b6ca5306f62cb41b341698c0608c40c9415f85060eea019ccc719b60a6c019860281cf331c63d80e705360f3a0abc5b9094104f670380150c9904ee66d829b01ea18d209cc9d306d903d664780f51485025e66383ed07d2025c30b410784020c5a07dc29b0d2103d65208c7b068e17ca054c0a91be5027e6d68a47013e05ba065c12b08f60b34749408d8b3a10641f683b5086501d61d685e480cb294c449840280bb040c287405781f6167c2ac4037827605da019c65503fa180200cc6490aa1004e5258019002621d4527820f14a6284c35c4013949600dc52680190026294403d84250359004e0198a41149600dc526801900ae01d4325891514a2063426e84ff00ca0acc046859300ba0c8c00983ff04590176528803314820634525805709fe292401b8a4d050e1374159806502ae006403a89150c9614a411085930d620174446888901a20e7425a817a811b0d8c52940758d52015a032c4e3055d01765248a4d058e01d202bc033148229245258037149a0064523805d00ae0d8c1078a5280af00dc5268a4b149200cc5208a4700ba293c00c80571426222c264816880af00cc01b8a4d14a2015c529405d85c6203c1474033949600dc526801901da1dd4019807b14a100ce525803301da1dd450987b1006e2934528810700ba13fc21c405d803203b452789f5149600cc48a864b0eea222c5098a49006e293452383fd100e13240af805d091e088412e861d0be211d409c405d803200dc52580ed149e291c0af80330c96222c509835911de03d44078807122a00243ba83cd0196083c44580f504ca08a4280403381da1dd452580191116284c3d88a49006e293409e8a4f04c6057c5238a51149a01ec526830309b6) (ReplayFast.packedGroup 6 0x83c29d4227841e093a111c20f0475087610784be8437083c1f941eb841e07aa10ac20f04850816107823e8403083c2a541af841e06ba0fec20f047107de107823683bf083c11841d5841e08b20e6c20f0451071e1078226837f083c2d841bb841e0df20d2c20f01f90666107821a831b104451e40a7814e0a9a0c0ccc719b60a6c0cb40dd81ba28f20bfc4d3030105f674981fc82bf19ac23d81f7007d048637b83f9062604820abca41031a28f45248091008e077c24d82f482530084065c129019608ac01f41079496291451f864b148602cc083411f823e049e093815f1491047e2d680c6821b01dc0cc409580fe02540f581b480b328fc02c862c81a7291c52580fd01a600940df40d3837616ac13a826f053e069413586051136034a082c14f0dee16ba063ce7d025204dc0ab803e8047031c01140f79bfe18a4269406f82b609fc03740a9811603da034c1d50b9201a2039c1c7078a0ae4060811e806728f40e68a4c804b083c04a8a47011201fc0828d991b5a018c6638bf3075a04cc0558a3d025e0804604806b0c16292c52882091a0a198429f82150b62293426d804f0ca207ac44081631132385473e84bb0a5a08f417788ed11ea074c06b8e290536336c03b84f90186029c238817d0c66082c1468061036606dc2ee82bf018a01240ae826118f601cc086817f006602a40e4862f004a3714648886d03b208120bece2900c6331c1d68133009e36b427c860b0cc214fc06180a708e2292c5238a43072607643e386030b8a18bc0be4201948e292c328888102c6025403f80ab041e085410481eb113a12ec34582868157083c05540b3947e1bdc0ba80b302e502ae5258a47147e02ac407803d14a106f65218c8f0c3105de63d81771a0a018c6638076835b39ec2d681891d22293c5268e7b059a08020cccdff1b5a030c05081d50301020e0098c8f006d018e0318a490412291452781091495018e52582090026290c522820f035a020c523802b101e09c451f81b900c5048e1048a4501fa06b4032802b045a048c32140838332004c521802b148e203c1078209148a03f40d68063147a020403f80830ca61c142e88255098a19d451f804901220c720ccc3fd147903a61048a450026290c10e824507e502be1048a450026290c0158245040615f2031c209148a004c5218a4100c6083c14b80fd1495018e1078209148a018c3258a4a80c700ac52380131486082452280631496203c0748a5280c70a0c6ff802b148e29040098a430412323c63d854f068e13040f9853906d606f4682866103320c7c6d68a4b00c61864714868101da193c5278e91015e088a153cdeb14920a0c034414d901e0532152cc7b06d501de66d8076832f132c0cb427b88be09ea0cbc3cf0412341209dca4118f6153c2688a43068e323c1b5819702750a8e03f84c5076d04565238303022903de26b80f6848f020c04a809d01fa091a0c0c4710301080623b8200830311dc0c0420183fa00fa0f2c19d032a13e46f5802f1b590606100803e80ab291c1818054815f082410780af14a504260f2820f030100fe01f820f0211074e2008a4a828b0514525405780ae28f2019c0130065072e52281d314a501060208a3c81db03b40e542a1841e121c529403d841200f2124c52b0492294a0d2c0fd03490876107821c80cb083c032429f84420d4a14bc2090ab6294a075c0eb015104f609e81a8829305240544295853e00aa098ca3d0262294a147c3070bb90a3652684db03661824030417d81520722081ccc702f900fe081803e805700ac51e4103841e040a0dac1b514a507660ec8a5283430684529418f831e294a091c12314a506fe0df8a528517160c52941438286294a144c58b14a5080e1018a52850f120c529427d89aa294a13dc36f14a509e62108a5284ef11f45294273871e294a11ac23514a503c60788a528013002452942718a86294a137c4c914a509ae1f78a5284d30fac529426786fe294a132c4ad14a5098e1ad8a5284c31454529425f8542294a12ec25f14a5096e17e8a5284af0cf45294253854a294a127c54514a508ee11d8a52848f0c1452942439126294a11fc93b14a505360a68a52847b274c5294239912a294a11bc9d914a508c63be8a52845b21fc5294229925a294a113c93714a5088649e8a5284371dec5294219875a17dc22c80750266004c663421594a61df444385248427064429341c9886a1754093868304363a420daca430dee144414a81b50bb1042e526810b0db20e2a0dac1b50dd61c4c0e441f9841234120ecc7cd03b104b651f87cb025907b623f82df02b9008e1fa8c8f1a0a008c1b54115835604520f5c23f14a5079610781ac82f329045218347191e31ec0f28d070c9628fc6048bf3025e05e20f2ca4114860d1c63d854f09a2323c011836a83af055410884990bbd074e3bd858483a308441078524807b00f452941c5947e3024097806a835f222c5294151835e294c524815107e20ec20d7ca490a5e0dcc1d840c7868e290a05aca43135228fc2e987cb016a031a0d3c1410c7e06bc31a405580aa03420bec19702f9069652988950efa0dea089c29b19b6331c2db813308b2044a0cac63f0a920b9c0f6405d9bfe05ec141844d00b9013e30581948097013c02582408027004c51e41518a7a110c239406d80da09dc1f341138226))) (q (q (ReplayFast.packedGroup 6 0x192c0d2801d041212ec3e58a51007a0834009829109fe0734030869901aa016c02681150d5e2464101880f094a089c0674013947a293c00a826b00121aa43258a5109fe0c0c0d281c314920ff404881cd051a026c0ed81510aaa15dc030803d015a016c23a801304dd007651e8a4f002a09ac00486a90c96294427f8303034a070c52483fd0122005c52086230936055406881ff0136076c0a885550aee0184117803d00b6142423a80138636118a004ca3d14a200740198a3d034a293c00a81c31492073400e8499042a07f411b83fd096608d4004828d01c6076c0188061021e035411c821a801328f400981a5149e00540e18a49039a007424c81fd042a12cc1778cdb04d602b400b800909b238a41fe80911bd60a5c14d8cc701a2010c07f81a3063a301c2db813308b2009a019c22f0c45009e2db81331b5a0a0c6ff8bf301f201ac13684cb1a0a1a441e7804f00fa087c017401d947a005c00484d914a2293c00a826b1c5236b40d281c314920a0c1fe8013012237fc6f58297198e007411481fd042a081c047804302ae12cc07f81a3063a301c2db813317e6009c035826d0c163414330804f0065007651e81a5149e00540e18a4907fa024428481cd14a200740d28a51148e192c48c83510079007651f8633006900265288a4f002a09ac52381a5038637ac52481cd052e007451f8c070c9624640048013198e16dc0998119148e246432582471c5236b41418dff034a12640fe845904120ebc6828c910cc2078c0c58135006500260288a3d034a293c00a81c314920ff400980910a1205940e6801d147e2464528864b048e0024125822903fa055c2598209007a068c111818f132a0904251827880a30d4401e403380ee113403e802f82f606b200eca3d034a294414c86330146006c1778160803728f452483fd012200d42844015947a293c00b81a514a229340e0801b03aa00bc121801d015618cc00a807909b607ec0ac827d04920a5c1e0820d0365005651e8013198e06940ea8a4d038229440178a47075a04cc52780ab0532028c7148dff1b5a08246828e7d1d2201cc00a803300a205dc26385ed0c16013c6cc866109f214fc0ce81e508e202842d6860702be11ec01f81e11d4a3a9c4c1856d0b3a381c3268de90a5a02440724079857e0182039ca3d00260b5466381a503aa291c1d68133149e028c7148dad1a0a3a4431481b101a202641458de902ee182c0278661089a01f423884d30b5a181c0af847b0b3a00fc70381e1050201e432684f91b3223cc4078072803b28f452681c114a2006c01780d2803728f42088a4c802f293c7488199149a082c0c68a3d002e006c0cc8a4d0c6e070473e817f034a041c12182ef010e007452883e9005e030c51e8a4d0382294401780d28187030c6f480ab012207fc31981830651030e528802f1b5a291c1048d050026331c0d28dff1c522fcc1d681330186058c4798d99030a1194226847108ee00fc0f086070b5a03dc31f853f08b21982061ca3d198e0eb40998dad0c960714061417f947a004c083801b002e331c0d28a5107fa38a45248de907d2070c5268e7d038218dc104802f1a0a291c6d680d303a637fc5f9864b075a071409980c38c1601dc027866101861a04076817e820f28f40ea85fb020d066651e81a5038607340d0411b947a0694528839106a20b8c2f44107845207542a640bd810201fc05e4105841202ac1438106817b069418b409d857e294400f8060811328f415f8089017a0182044ca3d058a06c4528810502ca075452781a503be28f414d81a503aa293c1228cc714a2041416281b1053e082466d811b04323414330818b059237a40408089013a098c110819904ea1bac27082731bfe39f415a856d17e60c9412d82bf14a2007c030425b826a07146cc8dad089a01dc0a084f9014219340c48e070d06031c714859c83bf0a74058825b03be068c02b425b947a096c30284ed02210a7e51e8a51041a059a14ec6530ca2096a149c29304fa045c10884ba852f0734133818c851b073413383e314910a2e51e808b00de08441244289851229345238a51003e0afc0304289948e294400f81fb039a00d6108806104ce0af4524401f947a007c01a4287947a0b242b481c084fb06940fd411d83d2077408e8126833b0674053427b84121bdc108817281fb083c52182090dee292c07e821102e50256107809481a7083c0694247841e091a0a6c20f029904c6107813084cb083c13241d9841e0762057c20f015d03a610780e88393083c0e44279841e09ea110c20f044106d610781b480bb083c02e41cb841e072a0c3c20f030d068610781a0831f083c0c74097841e025a077c20f01dd0586107816114a5054e107815314a505b6107816c8273083c09c401f841e007a13bc20f051509d610782888407083c1014273841e09f2138c20f04f109be107827684d7083c24f4269841e09ca133c20f05ad098e107829e84c3083c1888a52807b083c01e4235841e08d2078c20f01e10946107825081bf083c06f425f841e17d2004c20f0011070e10781c284bb083c2b3425b841e09aa12bc20f04d1094e107829c849f083c133403b841e00ea122c20f0d71090e1078524847f083c131423d841e098211dc20f04bd08e6107825c846f083c12d4231841e095a116c20f04a508ae10782968453) (ReplayFast.packedGroup 6 0x28fc604825f043a00dc0cf8181025e37ac0eb818b08c231ec18c820903ba34140ca8007054e04740f484710b5a032c0958225007e09ac0be4017947a002410881a514862944104801702e229040aa814e8017000452680091486069400e87030e0a086c0058251149d002e00e800b0002293410881a50386293a005cdeb0042006c0058a3f0012290c37b823b0506323c60381ef03c600043058dff18fa38a40f98daf022606040c584e90d0203b403e817b035900760d2800b147e00245218211041205ca009ca3d0012290c52886f714820c3c030400b947a293c097801f004200045268211149e09ac14181a5038637ac00482cd1d22291c19b8daf1cf6323c325865305a238a45f98c0901d231ec00581f10026036407d818b09d201f400e805d0379007e51e802101220004526821107fa006c5238009148606940dc8a410dee09d40d1831d064e09c412182610436036c338805f0d3d006e5278a3d0036009401083fd0422000452681a5051209c4121401b94a2291c012801f004608440008a4d034a08a40d7820d149e0734105801b019a08dc16e81e6804b294401e8a3e804708440d28001149a070c52740218422000452681a51492070c5274019800229341088a4904ce071c0d280df0afa00ac14a822c802b331c004813a8023002400280b5149d003e0108a3c801b28f427281d5011606ac0f64001949e28f40138cc70012323c0b581a5003207545288015001e00dc305815b1c5207d414d85ff051637a40088cdb09961a440c58023000209940168573080a366473e8a3f01ba05941428181028201a42388025001a0182012ca3d1b3237a452189a902b609fc26e8e290322084c3078347041234140648125024e16b406385d5004a0bbc1d1825d0aaa37fc0908e07011a16741818044804b28f426e83c1077210a4033830d028d008e51e8019034a0754008800f0012290c4d48a51002a009c10881c30c3601bc0428023018219442be84b501c21bac51e8a43008e03140db81910426033401c83bf0ea60fda011ca3d004e005400881a500320754108861b00de02141298dff048607dc0e18e7d0012323c66381f502d6294400780370c160a6c66d84cb0d22062c0ad85ff1bd20a2c52181d9135238a40b181d311e623b46cc80c5050a06440298209036a163468280dd056e01dc04b8e90802328f400a81a500320754528800f044208142be864303a6011c147801103d603540304011947a2944007801903aa088400a81a5040a190c2be81d3008e0a3c0e68415004e002452184dd0486092411f806f09ce0214109816700ce0414044400f94a2003c21381a5002a293c0ad84dd0032075415f823d03a1003e004801514a2291c0308a3d001a003c008830f007203f451f402189ae015a00aca4f042228f401a8a3f004a291c20780091486028c0978c09004e331c647816b18f629041a3860b0032082468286610dee008c0d2803103ba13342308daf0c9e04f40538a5100420c0c14d8cdb006639f43388bf300b2066c00a832d00f600ec6f48149024e062471481c8802b37fc73e820d041616fc6f48e29029210cc21a84710baa049c00a403b8926018201ac009148629040d2827a804b00645208209004207540048a43034a010c51e80350012290c52081a514a20094181827b0d3e0d1401d880f147a29440108019034a00245218a41004a0c0c13d80350d3e0d1413b803a808728fc05980b5039602f413986050402141201dca3d14a2136c04e815c804b002452189a9003229041048021034a010c3758025012a02f448c82730c0a108a012ca3d0012290c02186eb034a290400c82091d22009c6638c8f02d631ec1a3860b1a0a1984011803103ba13342308dad0c9e06a4053812f0536336c0108c09041234147148025029600ea021ca3d034a00245218a410dee00641048e91004e331c647816b18f60d1c3058d050cc2008c01881dd099a11846d6864f0352029c09789a90536336c1588c091c5200940a9803b97e6027c0c34035948200841494033803207540d281bf03a2293a018ca41068e331c68282a50191008600c80210ca2194c0ea81a5042200ea010ca3d0012323c0138cc703ea05ac63d854f148629041a384c10c160dac081818b02f211843258a3f025e30245f98e291cfa293c1048d05037a336c0ee829b000e00c405384710066008451e8e7d1c5200245218a41068e009c6638c8f02d631ec2a784c10c160dac08181790c96293c10481bd03ba07d40c584611a0a336c6048a3f025e2fcc14d80070062029c2388a3d0ca2194c100864b147e38a404880ff006a08441294035947a39f40bd85ad1d22181c09b803f03c2093431b40219bd203ac010811e806728f401381a50012290c52086f7003208240ea829b0ca2194c100813919b634143258a3f025e30245f9834718f6331c647819b013e05bc6d78d991352076412781450bda1bac487884f0c5500c607981a8804f00640848a4e803b37fc230844d0d02193c0774019882228f200bc211041212ea00ac67d018d004e0fc80e68013084451e8013034a293c00a80090d52192c00e829114a213fc18181c314920ff404881cd052e005c01e8995004e000416e8371057a09c412181bb03fa042c15484b3043612bc00c834f00aa0ef40b04027947a293c00a80090d52)) (q (ReplayFast.packedGroup 5 0x1434682810c802328f400581a5000a29240ea812f0012323c0098cc703ea05ac22c829b19b608440008a4d17e600dc26586910316099c0e380df1bd239ec00a80f508c238a43218d990b4e069c0348471041208440008a4d034a037c13381c7001607543218d991c5200245218a410dee0d1c63d8013198e39ec6478d05006205cc05d81251812047400c400f947e04b43e5891904d201b400d80091486002c00381a5016609b400780108037290402383d7023602a4029401982de16b40944005800a336c009829b198e00246478019180e078c0cb4005800a00045268211034a070c52740058026005c0048c8f1486006c00281b9041200c200cc013002a06e2002c2110012290c0d28a3f000a290400c820902e5001651e800b0012290c09681a5147e0ff43e580070422001200dcdeb002600246478cc702d6116466d829b03ea002c01b84cb0d22062c0ee8461032a0a9c0058deb03ba06541088001149a293c135817b1c5206b2002c4bb04da073c26b8005016a293a00cca3d001628fc48c8211034a002452187cb00da02441fe812d008205d405280070e06086c08d81ff09ae034416a80b8802f28f40048c8f0026331c0b5845919b60a6c0fa800b0422000452681a50c9619447148bf3147e302412f8037025e065c5248deb09960e4c348818b08c2005c0ee8a4f032a09ac153802e802f180c1048d048027002c0008a4d002602bc5274013947a002c10481a50012290c015880f00022934108806504ae28fc031840f054208cc00b82dd0696004c3388630802f083c0a14007947a002c1088001149a00246478a43034a155c003802b041238a403280190106203c6828bf319b61664305866104b204c400b80070016000452680af149d005e1158a4118fa053409f8017041e048a00bc2571bfe0f3c6f58a3f1812085c1418461025e05a422681dd035a06540bd4007947a001c0ea8a49012206bc14182150012290c0fe84b51bd637fc6478cc702d6155c00582110002069400b800703aa29240048a430002293411882d1148209d452740178346005c3e5820908b228fc6048d0500ea16dc33085cb00ee293c230844d003628f40ea8a49042a07f40058001149a00245218275043618142e883fd0545006e63e8e290cc606b4064802902f5005e0038009148608540fe84b5042206941048170800f00045268211034a006c51e8001149a08440d2816d0aaa00245218091000e005c08b87cb161628fc0d18a4f039a028c24c804b0cb1006e52481c3149d001e51e8009191e331c0b58001149a08440d2845919b607d42e185130aae002c73d864b0ca619447148bf301ba) (q (ReplayFast.packedGroup 3 0x28f404880030ca606940048a430e0a0844002800b1032044402481a307fa0c72002ca3d0012290c3828653001620640888049042206940d18a3f04aa09b4002809107fa03e2002c00b147e0694329807f01020c5c5244003947a001c0058211000229340048a43034a294400b80051492075412f80d70162003c51e8009191e004c66381f502d6116414d8cdb002e00140d2821100022934524825f006e132c348818b01ae099c0e381c31d2607540b680df037e37a4003800b1cf6294405880111c5209fc105804709ca190c0db831d066201c46cc80930116003407881650362034414281930202000c05b88b5017e) (ReplayFast.packedGroup 0 0xa4b000208245224001800229340d28003149208440e18a4e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400000000000040000010000000000000400480200000a8000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000000000040000010000000000000400480200000a8000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400000000000040000010000000000000400480200000a8000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 53, 55, 77, 87, 90, 102, 156, 182, 234] 0x400000000000040000010000000000000400480200000a8000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
