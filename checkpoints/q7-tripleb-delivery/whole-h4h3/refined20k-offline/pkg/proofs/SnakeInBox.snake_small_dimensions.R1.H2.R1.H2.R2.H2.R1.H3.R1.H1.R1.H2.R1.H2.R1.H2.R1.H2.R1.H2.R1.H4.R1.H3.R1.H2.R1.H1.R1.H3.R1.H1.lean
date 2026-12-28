import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xf61cc1d833)) (.fork (leaf 0x15623c45883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10ae0e41a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd95ab248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e675282)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x124e42274)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf25dd256)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x1566a5290)) (leaf 0x2023e4748d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da394668c5)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x115623444)) (leaf 0x1ea3746a8c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x128820)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x14968b288)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xca58d240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x133e6027c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xffdf825e)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x1626bd578)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(prev h 50 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023c440871)) (.fork (leaf 0x1a224447889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110619430)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdf5b736c)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x144681286)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xc357f23c)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12c651278)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12e8ac)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15d6b3564)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xb255d2b8)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x138840)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xeadce252)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14ee9628c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd1d9c336)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x140850)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x20220438861) (leaf 0x16c6d129c)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x11518d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10de14266)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdc5b1360)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x14167b4f4)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xbf57723a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x128649276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12d82a)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x159eac556)) (leaf 0x2023f47d8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac6d8cb)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x118e2a26c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe75c738c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14c69128a)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xce595242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x136e6627e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x102dfe260)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x165ec4586)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 48 4 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1a625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1358ba)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x146685508)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc6d8623e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13065927a)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xfcdf23e2)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14b8e6)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xb6565234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1398c2)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee5d53a8)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x15269d28e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13b66f4dc)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1328b4)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1736df2a0)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xea1942a845)) (.fork (leaf 0x19a2b44688b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ce12266)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdb5af24a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x142854)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x126645274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf45e1258)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x149862)) (leaf 0x1f63cc758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee39c6b8c7)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11762726c)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe65c5388)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14585a)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x121812)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x134e6227c)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1308b0)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2582)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3345688d)) (.fork (leaf 0x16228448889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11161b434)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x145683504)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13d84a)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xfbdf025c)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5568)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xb4561234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11ee36270)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x15069928c)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x123896)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13a66d4d8)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x106e06262)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x16fed829e)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xee1cc2b853)) (.fork (leaf 0x19e27c4780f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x134838)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdd5b3364)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xd219422825) (leaf 0x14267d4f8)) (leaf 0x1f63b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc157b2f4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12a64d276)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf85e925a)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14a864)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc758e3)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1298a2)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x14d69328a)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x122894)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x103e00260)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1696cb29a)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x2bf))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11462126a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe3dc024e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x148689288)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xc8589310)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e8cc)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xfedf625e)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x1616bb574)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xb8569236)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122e3e272)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf05d9256)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1546a128e)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x124898)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1418d2)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x109e0c264)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1776e72a2)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x20230440841)) (.fork (leaf 0x15a2444688b) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1338b6)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12581a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13f677282)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbc5712e0)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x125643484)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12c8a8)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1576a7290)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c678c7)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1368bc)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x149e8c288)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xcb58f240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13466127c)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1005f93f0)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14c8e8)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023f44087d)) (.fork (leaf 0x16224446889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110e1a432)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe05b924c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x144e82502)) (leaf 0x1f63ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xc3d802fe)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d653278)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfb5ef25c)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15deb4566)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb355f2bc)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11de34270)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12a824)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14f69752c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd2d9e33a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x139e6c280)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x105e04406)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14f86e)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb215c2a853)) (.fork (leaf 0x19e27c4888f) (leaf 0x15587a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10e615266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x141e7c4f6)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xc05792f0)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12964b276)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x15aeae292)) (leaf 0x2023f460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728e3)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xe7dc838e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14ce9228a)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xcf597242)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13766727e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1035ff260)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x102a03) (leaf 0x168eca29a)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 44 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da394568a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x113e2026a)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1448d8)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc758730c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13165b27a)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x12f8ae)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x160eba572)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11b806)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x121e3c272)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x12b826)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x15369f28e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1518f2)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 50 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xa213c2684b)) (.fork (leaf 0x19a2b44680d) (leaf 0x154878))) (.fork (.fork (leaf 0xda13425845) (leaf 0x10d613266)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x140e7a284)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11d80a)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13b846)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf55e3258)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x1596ab292)) (leaf 0x1f63ac6d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac668cb)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe6dc638a)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14be9028a)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcd593242)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13f84e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1025fd260)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1656c3584)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1a22c448889) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x111e1c436)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12789e)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x145e84506)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11f88e)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12f65727a)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xfc5f13e0)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15eeb656a)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb5563234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11fe38270)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14785e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13ae6e4da)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x10760740c)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x150870)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xea1cc32863)) (.fork (leaf 0x14224447889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10fe18268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea19422825) (leaf 0x142e7e4fa)) (leaf 0x1f63b47586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11e88c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13c8c8)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf95eb25a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15ceb2294)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb155b2b4)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11be3026e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xe9dcc252)) (leaf 0x3783f0600bd1742b04e03c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14685c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd159b244)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13866927e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x131832)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x14e86c)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 16 4 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc5a8b3)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e2226a)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xe45c124e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x148e8a288)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x120890)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13365f27c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xff5f725e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x161ebc576)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xb956b236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13a844)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf15db256)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1488e0)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd85a9248)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13de74282)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10a60d264)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x13623445883) (leaf 0x152874)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 50 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc1c837)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x133836)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd9dac248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13ee76282)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x125643274)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12c828)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x156ea6290)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3946a8c5)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13683c)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1288a0)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14968b514)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e604be)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xffdf83ee)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14c868)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 47 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023e440879)) (.fork (leaf 0x14224446889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x144e82286)) (leaf 0x1f63ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xc357f2fc)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12ce52278)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfadee25c)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15deb4294)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb2d5e2ba)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1388c0)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14f69728c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd259d338)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1408d0)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x16ced229c)) (leaf 0xbe15c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2444788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10de14426)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdcdb224a)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x141e7c284)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xbfd782ee)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x128e4a276)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12d8aa)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x15a6ad292)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a8d3)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe7dc8250)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14c691520)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xced96242)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x136e664ca)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x102dfe3fa)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x14d86a)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 48 5 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16626c49883) (leaf 0x2b9))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11361f26a)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe2dbe37a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x144858)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc758723e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130e5a27a)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x12f82e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x160eba296)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb6d66234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12163b272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x152e9e28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd5da4346)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13be70280)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x108e0a264)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x19224444809) (leaf 0x173ee02a0)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x10ce12422)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdbdb024a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xda19431845) (leaf 0x1428d4)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbdd742e6)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x126e46274)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf4de2258)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1498e2)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c668cb)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762744c)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe6dc6250)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14b68f28a)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x121892)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134e624c2)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x101dfc260)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x1656c3298)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1a228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x111e1c268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12781e)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x145e84286)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x11f80e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13d8ca)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xfbdf03de)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15eeb6294)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb4d62234)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f637270)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xed5d3254)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x150e9a28c)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd45a1246)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13ae6e280)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x107607262)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1706d929e)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x20238440861)) (.fork (leaf 0x12223c46889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x142e7e284)) (leaf 0x1f63b4758ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11e80c)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13c848)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf8dea25a)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a8e4)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xb0d5a2b2)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b62f26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe95cb252)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x14d693524)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd0d9a244)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x137e684ce)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1696cb594)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(prev h 0 2 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x63e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x114621440)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0xe3dc037e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x148689510)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x120810)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x132e5e27c)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xfedf63ea)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x161ebc296)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xb8d6a236)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12363f272)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf0dda256)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x148860)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13d673282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x109e0c416)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1776e75cc)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 50 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xba15426845)) (.fork (leaf 0x19a2444688b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10c611266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12589a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13f6774ec)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbcd722e2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x125e44274)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf3de0258)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x157ea8290)) (leaf 0x1fe3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c678c7)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x116e2626c)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe65c5250)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x149e8c516)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xcbd9031e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1346614c0)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x130830)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x164ec2298)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1a224446889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11161b268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe05b9370)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x145683286)) (leaf 0x1f63ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xc4581300)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12de54278)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15e6b5294)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x11a804)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11e635270)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x123816)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13a66d280)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x106605262)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14f8ee)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xea1cc2a853)) (.fork (leaf 0x19e27c4788b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10e615428)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xdd5b324a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x14267d284)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc0d7a2f2)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129e4c276)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf7de825a)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15b6af292)) (leaf 0x2023e470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3ac728e3)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1ae31c4b857))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x129822)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14ce92522)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x122814)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x168eca592)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2644a893) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2043e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x147e88288)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xc7d8830e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13e84c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfe5f525e)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1616bb296)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xb7d68236)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12263d272)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x12b8a6)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x10c16f) (leaf 0x153ea028e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x124818)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd619431843) (leaf 0x141852)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x19226444809) (leaf 0x176ee62a2)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xda1ac2684b)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x10d613424)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdc5b124a)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14167b284)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x11d88a)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13b8c6)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf5de4258)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x159eac292)) (leaf 0x1f636c5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c678cb)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11862926c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe75c7250)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x14be9051e)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xcdd94242)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13666527e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1025fd3f8)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x165ec4298)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x13583a)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe25bd24e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x146685286)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc658523e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12fe5827a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0xfcdf225c)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14b866)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb5d64234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x139842)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee5d5254)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1478de)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xd55a3246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13b66f280)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x132834)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1508f0)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 36 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf61cc35863)) (.fork (leaf 0x16224447889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110619268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdf5b724c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1438d6)) (leaf 0x1f63bc758ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xc2d7e23c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12be50278)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12e82c)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15d6b3294)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xb1d5c2b6)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11c63126e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xea5cd252)) (leaf 0x1161bd)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1468dc)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xd1d9c244)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1386694d0)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1318b2)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14e8ec)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba354668c5)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11562326a)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe45c1380)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x148e8a512)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xc9d8c240)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f4bc)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xff5f73ec)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1626bd296)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13a8c4)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf1ddc256)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x155ea4290)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xd8daa248)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13de744e6)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x10a60d418)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x15623445883) (leaf 0x1528f4)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 50 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 47 3 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x176a2bdcbed07022fba2bbc7ff02f915c617a83a08adf16c4343456b96660a9c59a455f97862f14385870d06a115761a885810ca901ae126839c80d301a403587a48ab32c1458d454b96f60dfc5be454598121512060c7a5034203022a4c817073d14e629c87ac8a8f0bd41cc44bf897e304a2a2c4bf182109ce13987b28a470eac1d045218de21eda0b6c7ad02da144c3d541d983b21ed2289c53d0a7114461d5839a84e709c4404827289ff216439444cf97fa0ec45ff44c18cce1f1225fcc0d0776303a25ec7af02ca05ea0a3c1470f5112ee2fd85fd0f8912e62cf87b6893717b442585ea82ff05fc3d7443d89361eca0bdc17b0f5d06160c287ae83db07cc0f6833680bf017c21e87b2892f07f424b44b782d605940b4816d0f5a0cdc3bc852f000212cc1a344b586f21284262849c895f0614400817e89570a9415083488953155c2ac87c4894f17bc42385f2894717fc2fc835082471ebc1e48169024605ea24cc5cb0e9617aa131c65d093109861308263066d126e12b8653093319841a8449783ee0cda249c0cb019a0d22248c76f0ebe0e7a244c3b7072d0a3e12f825d066d095e3d9864f051e194a12ac25704aa0cda23fc23304720d2223dcc2b18750fe61fc8a7a88b70fe453c445987f229da22bc3f914e911561fc8a72817702ec4c7445381762632228c0bb1315113e05d8988889b02ec4c343db87b62602225c3db12fd10ce1ed897c88630f6c4bd442d87b625e21f0c3e112c510ae1f0896088530f844af442787c22572212c3e112b5108e1f8890088430fc447f441f87e223f220ec3f111f5106e1f188de87d30fa4467441187d223321f5c3eb11810fd61f588be87bb22c41fa83dd1145103e1fa889e83af075c3da44078b3a1baa200c2e901790ffe24884930f890ff606087a487f72a342cf8a8e87f329bc0008a7087ef2594256896687e714ec29e853f0a820d4430b86190f890fb609f87a887cf016402a40258f620874012822487cb1d2c37a406b889601ac3d643e192ae0de44ac43db92ea25dc07ac7a901ea1eb425a87b687af25943f9896687ab26444c983bf823e1ea205dc98306fa261205cc92b017224b2005c00b127a24ac49683bf00160fbc1f8893d017623c44808913001624fc48d8924877f24143f68906817724b449588e70fca23a2005c3f701760fc448183ef11ea0fb447283e911aa0f5c1ea83db07c20f941df800b187230dc432400b801621ca1dfc3bf11010f961f2888a87c30f8444c43db87b622a21eac3d511710f5e1f388c681770fc41f783e307d20fac48b8919120a241c48088f111e6239c47488e1119e230405d83dd07ae2284451889d112206d444740bb916222ac45680bb07e50fde48d892887eb0fd44468353111d0fd61eb889087e711cc3d243f191ee0dec47c43ef87c60fb447143e387de0fc41f183dd07ae22cc45a88ad1142228c44e88910366223a1f8c3eb11850fbe1f488d087db0fb41f583e711890fb61f488d287d722ec00188bc87d323241b388ca87cf0f541f188b687ab0f6c1ea88a687b70f841ed889687c30f941f0888887cb0f941f38c37186a218a1f3c00b10e10f961df887e87c70f541ee88a487ab0f6c1ea889487b70f841ed888687c30f841f18c35186621821f1c00b10dd0f861df887c87bb0f541eb889287ab0f6c1ea888487b70f6c1ee8c331862217a1eec00b10d90f6e1df887a87af0f5444183d707b630bc616885a87b7002c43443d7877e21da1eac3d507ae30c4617885c87af002c43543d590f20efe3cf887480171e6c43340098012209c00543bd8012209400543bb8012208c005438180122084005437f8012206c0054007801220140054005800a1f54003437d800a1f4c003437b800a1f440034003800a1f3c003400180021f34001437980021f2c001436780021f24001435380021f1c00143518f421e743e043498f3e1e6c3df43478f3a1e843de43378f361e7c3dd432380161e5c00443218f22002a18fc78100150c6e3bf800a86271d4c00543118ea2002a186c6b100150bc62d5800685df16a4003429b8b4e001a147c5a5000d0a2e2d1800684d716840034269897e001a133c4bd000d099625d8006847f12dc003422f8936000a114c45b000d087e22c8006842f115c003420d88aa001a0f4c44f000d079e219800283cb10b400341e38856001a0eac427000d072e21280068383108400341bb883e001a0dcc41d000d06de20d8006836b0ff400141b387f6000a0c4c00707f200120b1c00707ee00120a1c00707ea001208cc00707e60012081c00707e20012080c00707de001207fc00307da000207ec00307d6000207dc00307d2000207cc00307ce000207bc00307ca0002078c00307c60002077c00907c2002a071c3dd001103861ed800881bf0eec00440b586fa0022056c37b001102ae1bc800881330bc4004407785de002203ac1e9000901ce0f3800480e30794002406f836a0022036c1b30011016e081800480a703fc002404f81fa001201fc075000900f60398004806b01c4002402980a60002012c04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29b2213c45b084e14bc52e44278cce29aa20ec459083a14bc52d441d8cce29a2208c457082214bc52c44118cce299a207c40f08a20fac4b68432881f0f544cc43f587ea113c218842712d50fd61ea8996828310740a084cb08220fd420786708bab00e43d145c996be2d742e48b5d059a2d7a2e4c6910f650bb635682ed0f4915ce29d853f0a8214f42f9859506a210542f785c90c2d10865998b3509e210822b8c7b70b2a175228fc0010b8216642b945118002191a1d0c7b9075615c2127c7b9049a0eac2888801074101561b38059049e01520b6c16502d90f963db81e107c906b60cf81ac83031ebc2c287fb030114763d5851f105a14721cdc7b9074220041cd407986f601e21cfc39f0f710e5e1cb87b88ca70e843dc45378a6e1eb2299c5330f59146e28d87aa8a3314643d5456d8a3e1eaa29ac5350f5914c629887ac800f001c2b6426d84da1eca328c0010ae5178637687b68bbf1bd43db43bb87761e0a2d6c0050b590f6637587b6877b0ef41ec40b381661e8a22ec37b08b9177632887b2837b00040de45d98ca61eca217c003085d0dfe1bf86b28baf17843d843798bbe1ec2193c3270f6903961bc80e484df09bc3d9427184e21eca13ac2750f650bce1bf82f289870df4261438386ce0152057c0af0f4502c605887a2843b08743d8402786a6009a10dc21b0f6107ae00281ea86570cac3da4325864a1ed2194c3290f690e061c08382826304c43d3412b82561e9a028c00300a1049e09387a6825b04b43d3412f825e1e9a24ec3790939088e11187b089e713cc3d344ed89da1e9a27ac4f50f4d145e2eb87b089df13bc3d344af8bb21ec2242c5dd0f61120e3ad87b88903145c3d540bf817e1e9205ec0bd0f490e661cc87b888fb06043d7418383061eba21ac4af0f5d10a624187a4883f0d9c21a440d88fa1e921efc4850f4900ee24087a4801300241ef4039807600e43d8840d0f4d0fae214841f129625344a1894112361e8c06987a5125624c448f83eb0cbf24142318906883f107c495865f0f46246c48f83eb120a020c48342a3853212ac151829f02b205743e1412982521e9a100c201040a0cda17cc2f9066d0f1e00483c707bd030e06187a48cef19a433787c48ce319c4457441f883e24d21d6c3ad1805198e1d68c008cbf107c49b44cb8996236a0a0c14111d5196e3d5843b0cb5176e2ed87b08cb71eac29f851a8c672f943a68be684772b8411d8ae28ad328642a18a1a8acb2ccc3318b348a5f29540cf8a52898b289c5148a19143628344018a0488d32b843008ae2884319ac3e2441b8a5e1eb2110c2210f6110663a787b6844b1ec411287d90441013602684190f490af63d98249057a09d2201c4a30c660d420a2c1450f510fc632f865b0f890fbe3da81d307560c9a084c37102120d0a0d5c4090bb1069e26284c9068d067e0cf81a703561ea20d3c5650f49067e3d7819f034e1eb42b487a487c71ebc0c6858482fb1ebc0c6817d07c305ac0b4833687b70d4c20143d785262c7a063c7ad096214f429940bb8c4a18841a340b98f4a0ff43f180c6816f0a8c14f87c280170f5c33b80bb07b60fa44b983e10842106c00583e307de0fc44a9894112aa241448d80b7120a250446b80970f4502de46f88f30172241c48289431282239c47480b708d21e9205cc90111de23fc48a8925017224e220dc41b121e246c491442192361084492893b0016255233bc3d513390f5e4d889af0cee267c1eb89a08cef0fa44b7844b08a610ae1ea899a87d310ac33b841f12760fa421089268cef254420f8935125624b44a789430fde250220fc3e91236248a1f5c3dd12150fa61ee841b12210f7620f86770cfe0fa41f5867107b919fe26588dc8cef050447646718ce21e944558419115919c6455804d1159199e530800714c5197654d80051539174655485d11555195e32b87a516de0bb45b6465796da1ab45b744cf8f6a2f741b18bde875b1ed42678bff075a2ff2267c4cf0f71195660d83bd1839108e61180091849108620d8915084605041f788f08837108432a84cb083519560a088ee8997235c3d588d900be1e8a1eac99107aa1ebc265899287f70fec3db414191ce01a4474413f95b62bbc5788ae115c62b544098acc809f1ea409f804f0281193e1a8864d86f60d22323c1df040206f2319c5810bc118c61d687570741186629f853d0945179e00081f50bcd185e30687c48be717ac2fa84150b920d4430287c48b93180c2e445e98e8e1cac39445e7838e06f22f2c51d0f55175638586f48b972f0c1968bc48b9318241a84245848a170e30087b08b6f19343d945158a2a1eaa2d5c24704820d22278cb33166a15ac33887b2875b0eb43da439d873a1ee2263c4f10f4d01ce1df84c70f5d00963d88225004a1ed4195832700e6016c1a445a98b8617241a3404d809a1ea2180c085010e0cda17fc30105fe0cda0f4c7a5090207a423e45a78e6a1ce43da81d304391696336867306a1168e418868686c70d8c39b87b08b431ebc0d0859f820a12ba1c3c38b070e05ea288c24d0a21140634e86a70f8913f628084fd0f89165e2db83468b1f30141dc8c06899f2ff45ff84cf0ec21eca2c6c6c30d820d1a2c5c9cd13c5161e2208534890f20ac24340c5818a1e922c2c17d0f5d160e4178532865f0cbc3e1457f8dde211c379457d8976)) (q (ReplayFast.packedGroup 6 0xebc1de479796262c9c59e46198f561464419851a8b0f1eb425186190b0d0f7648d83dc88f7017434f414188f600e40a044fb938e13ec4e447958f4e04142ae475b8f66017415282728e63271c0a889c885672ccc1598b348abb1e9c1a4869f006204c2133c40b0aba1cc20c9c7ab0f4e064c3ad84a504ce13d23c9c42b08451e464f889f88b4b17fc39842299666169459a420d845208342ec47838af219423c0c20303fe0cda3bfc5ef108a17c23bec4150bdd1dbe3d7818d020a05fa3b6ca7d03b229fa168cb5d05a22d7a3b5ca7d03ae29fa3b3c19103161f0a241c85909051d0e36b869d0db22d5437084590e851d5629d87548ec70d4420185810ec320a41bc47118f5a14f4388475d80be02ba3adc7ab032606342f284a50f4d035e4a1894101ae03641a447578eae1e922c9c35104c6164c32c4757834202f23aac5410f891d4e5958b4080af015c1c1475196822d523a7c7af03421d3608e817a8e8f012408344ed8f4e1d1c3d384ed0f5d02ae05587c28e93128c1a885930be9072e27781cb09e91d1e41984c68e871bb45ca873b0e832e9c39fcbbb17951cf62ce874b0be91cee35886af097e198c2158545084516863d7818d0b411ce629f83508e6f068c3e144f3840607fc1f044ed89da13cc0c9807308691cc63d8840b0e6a1cbe2ed883f09091cb621c841e8e571ebc0bd87f908f915760f284c6887b1ecc21e826308761572084c34f02110da61b483428e3f1ebc0c5819b08690ec63b783b10f651c56307860b0f8914e629c87ac883310641b885ea8e271ec41aa803704391c46258853682b305940ac41318f4e04ac3f881308e1f1ecc0e882a104e9036e06e80db0f85043e08783368aff15fc3db4511843e08a400341e1837a14440f085ea8dff10241ed46fd8d8a1eda37dc41906e21be2289c7ad0962144a37cc351094616542fa46f78f5a14e43db440388061ec229cc4410a7e0be629c88390a69061e2bc851e82b3022c0c3415382a6056425542f785ee0be20e2c1c50379041e0158089020e009a37ac0eb025d1ab60e481bc8d4f05240a684aa824f049c3fb81288d3f05240a683488d37025417182b8830f06740c68105030d0ec61d887b48d2b00b4090802685a30b4434d87b28b13081c1048336859b162434882cd0f65162634a87b083af075c2c487b08d3b2d045a1856b164e2c245894699973e2ee234bcb9f1765115e5c78b6308ad1a4e59c8b4c8d1f10c45944681961e2ca233fcb0f164519c65738afc87f70fec5684667957a2b422e8cabd15ad14be29785d08cbb287c51a4657943e28ea32ac9f51411193e4fa8a0e87eb0fd44f143d587aa26fa323c9a5137d185e1ea89b88be726944dc457b899e1ab45da44cf8af6133c3538b908af7195c5d044cf899e115c34f8b64899f115434e8b4e88ab113434c8b3a889b10c434b8b24886310c43498b10886310b43478afe885b10443338ae888230fec32e8ad287f70fec208843108aa2a121fdc3fb157d104621684110d02292a216c42d0cfe28da216c42d0ce22882216c42d0caa282a216c42d0c8e27da216c3f50c2e27921fac3e7089a273a1f3c3d5085a26ea1b3c367002609541f343d5884a0f544d341b1848e181c30882410c9d06be0d881ae87bb0f7449883f50be62522212c3dd084a15ec49943ad899e0eb2359c4cf0d651ac635886b28de72f045e846f1977e2f42377cbc1179d1bb65df8bce8dd72e5c5d646e1972e2eaa36ccb5908b51b5e5988b468dab2cbc5a346d396622d12368cb2f16891b3e5828b1c8d9b2b7457946cb95be2bca364cadf15e91b1e2288ac887f328fc1fc46bd94820fe235dca1714551ae650a8a2a8d6f285c516445393da2802005c00b13b5112e00589d887bb112c1ee890c889724244904423982a108a215cc1518310fa61f489c2881f0fa44e0400b87d2002c4e243eb881e26a21f4c6b70856114c22583eb07d225c235bc40f13591ad620789aa8847305c21144bf981612fa1d6cbfb07591ace5fc83ac8cc72fdc33144cf97b6133a358cbd9099d132e5eb84ca8d5f2f5426546ad973a195e3538b8c88b72dac22d445996d211622a5cb670a96195c5ba454b8a962e0a353c69f0d4e2d8432b8b708d4f152c5bf469f96961a7659b869996421a5e586869395f61a3e5728667959e19761fd8aba88a32a2c228444f9512113a219ca8708651746541843087f711542e8865d15020fec548465d8cba2a7a2e8c5d115590fe652883f8884f293c213441d949a1072297ca490821115634084550cce291c2978a568ccf199c5324681946619fe50e8671940e19564f9864793c2185e4e5844d936e10b61ea89a2884b251c1fa43d58be60f54226842d12d2251421243d587aa26522f9c92f0af7242448e4141913a050223dc89b0281108e23d84230caa3082211c423185111ee23d857b0caa307a2bdc423184d133e2bd8beb099e2f8a2bdc57b17e5132e2658be9099e2f82265c57b17e1116e22d865716f1116e2a58b8688b3116432b8b7688b3152c5c2445788ae195c5b944578a962e02228c45108ae0fec54c44578cba2a9a228c5d11569113e227845107f62a5a228c65d1549113e2e88ab2886710cc22783fb1529113e32e8aa2886717445584431886210cc1fd8a928867197455044318ba22aba1fcc3f9086214bc52f44318cce) (q (ReplayFast.packedGroup 6 0x209c1d5839a8cbf1e94495865f07b90f7e0f181c107bd076636c81d888b7116c0ec443388b61b8220ec41d0865103e20789d487d30fa44eb41d983b21baa232c1d9175111462328b3916a5113e22785c908a22b2a2adc44f158d152e2278ac488cb152c402445996ae11620ccc46503321e8a232c7a70ab61eaa046c4650f5e02340bf81a10fa51e0e100833705ee203a0c9c18d0325101e20387b68deb1bd43d346c58fda1eb22d7c5af0f0505661e58158830f18840c3469583fa1a52291c6bf0f721b1429187b486cf00341b3409381fe024a432c6070b5618443a147e786661f9a40dc81b0f5d1f9604387e48e5f141c21b843f083d154e39787b0877f059c1df855302f5191e35a864690c7067c2b1843490c3007c00c84aa8fbb141c3ee45318a621eb22e6c5cf0b9a0d1a1aec35d06ae1f0a42fc0ad0f85217617f81bc8b471a1c2d1817f011a1e8a42dcb5508b1216637e86bf0731215e08d88558092009a3bbc3650779187e3dc861f0ebe14243bb448389061ee2425c7790f6d21260498346904f0bec17e833690431eac41384808fbb10e441040fb85ca0ae2049c0fb01ee141425a408f811e024c19b408381061e8a062c7a501861f7406248478db21b8241bcab9158120d641a88370f85210e59e8841900a2d442a54161938e05844e440c18f4a012c060483f84d20d4241ec021003e035c3d1475196561d4422c483795c20914571483595c62b84121883388d21ec2409cae110262b8a349c69308ad165e2de85968f1f1ee41cc8819073d0f361e6878f0f5d12662ce84989063034c3d143b187621eaa203c74b080d20a60868111066d209e41e8514904b1eb45018569141a288a212c7a312361092411c6af0e8307643a0462b8d521e92314c6290c560d1a410c62b088e107a092c125001a07f4016880a903f00b410e47bf86961efa262ca29098a280c506481b83061fa40bd480f83be092c356480b866e0c040134383811e0e0a197cbc3178a172c197454f9432153c50d44ad8f4e063409540ed81da12b43d3438380ca0e0a03dc07b00fa0cda3f3c3310f6e0d24385880e8fc30b1c3e1446783b22e9a232c46708ca0d1a0e8c7b303a209ba05fc0bd0fce02fa14cc2cd0d1a09c214bc29910160a5a137c7b304ea1f84137405f80be1e8a40ac7a706aa205240bc003055e0d2240ac0370251203e0018350901b1ec43da81d300491f562cd865088c70b34346826c81db03b43da40838106118c3d2450b959a2bac57684691572199a0b3c50b02ce1eb2057c7a50196018c061403d815e00f405847c78f5e0f3c04587c686d30d141b444898f72059424442498492022c17087d480a704a4029812a90131e9401d882f07bd201e06780d10f8501d603a83488a8f1ee41d585468f7b0444094442587ba10943ed892a8ed7105c37f42238f62086c40782228e870df41a845b583ae16d432846338c661ef2168c63305a21dac5788b0315d61d0a39dc6330e7515ee168876b028217241fb857a8db30b4436c44578ed60b4422b44cf87ee1dac16881410b92133c5dc454b85a2152a35ac3f70d6914be2e4852e88671724219444f8b92113a363c5c90d8d103e1fb840e87d70fdc1f543d582820fdc1ea43e987ee0fa2218c1410b920fdc2188b2288230fdc2e4814108210fee0a083f70b920fea226c1410b920fdc226442d82820fdc2e4842d15f9185e0a083f70c2d0f9e1fb814107cd10961fb814108490f761fb814107b9114e00584528d1f0fdc2e481410d1d1ac631986b0875b18cc1d646b38c661aca265c63309951abe31986ae8dd71dac37546e18ed61b8222cc2d108b1116e1688b5b08b520163b58b9283b31dac5ca41d783ae07643d947ff822e046c19b4551898a27bc4fc454f8aa2153c1a841138f4e063408981288f0716643c147fb95c206c4571405f80be1eaa3fcc1f503f60cda3fbc7b3057e09ca3fac7b3161615ac3cb47f38f5e0474209c19d03050fd60a083f7136a0fd211bc2cd05821a1a11ac235046e1f0a202c413080a0f6a0c2c5090a1a1eb40b3819d03091fc611d8ad50fdf2adc56045318a6220f420d45b58b5e16d41a3450b8a161eaa3f6c53f088214ca225c5b30e51002e1fb844b0fde26cc3b687ed00151fbe207800a8edb1cc44cf476b97121bf45c543f78f6a25944b3876b07ee1eaa3b5c0ed0f4d18ce31987b6828305043d145c98ed61ecc3b642d18f46172416887b08fdb0fac1f4444588be111420f47eb8f5e01fc0d0876e8f9f1ebc08d87a7031a1f3c3b747e5822206d2162c2c5059e1f0a37ac1490de91f8e16b82b88b431ebc03f85a08e1f1d6c38783488fb7250c06989408fb3011435487a48fab0afc15c47d38f4a1f4622f8461068d1f3e3d381b5005604dc09844b5868e163425984b48f9b029c050826c836b00ac01341b3836a06cc20641b9885206e420647778f721ddc24147cb86c61ed23a2c7b70e8a0c442ef442f8bb60a2c257402f805e009a030c4fd085d015e03080568f93123424587c48f8f1ebc0c6811302fd1f0620a87a903421e923b1c7b109461d8a3a1cb0116322cac3a147618ec2175a3dfc3450f851d363d7819d0e991ef65de86f30e761eee5e68baf176d15d62ba865082bf271c0af89c88f4326d42f9479f827204c23cec7ab0a7e10ec30c479b8f56155c29d851c8f33) (ReplayFast.packedGroup 6 0x12d2055c7a500fe05943d6848f01da0ca43da832701560e2c06882dd017202bc02287e7114918461b886fb082a129c30884a304491bee1a886fb0b2a089422bc6070d2d0b5645b87230e4a1e243d788b10f6e1e8c19c833d0676123c16a83b10f52067409e81a10f5a1e943c786a9117205a43d5882d088a200c25a8353082e07841f042d581c61e1c3c288b70e461c9c39287890f5e22c43db87a306720cd419e833b091e1ea41b58371033a04f40d0819b0f5a1e94354845702d205cc0bb87ab012615cc30c84390f6a0ad4401873911721f444548687074e0b541de44578f5e1ea40d087a506e21aa40ce87ad0f6e066c1b580e30f0e1e1445b87230e4e1c943c488b10f460ce419a833d0676123c3c787ab012615cc30c843908ad22e60b48001030e0f8409287b0900709741478353024a12d40c387b0856b096c39c82bb056a0b5c40187c2916f0cfc3d1833b02ce206c07187230e4e1c943c487af11621edc19c8335067a123c3d588b70f5a1414283878f0f520dac1b881a103361e9422bc6a90f6a0e9c1d187c31152061c2cc87b108ae0892454c3470fa2105c37f88a907b522de3d1833b02ce1d343d448b58a0a141c1a348b38f620b0410e48b18f121ee2457c0bf0f4922562d4889482e328640b88a1a898b2ebc5d2847b176e131238acae10e2a2b8a2c8c5910ae913165e684c481bf0cac19483b101bd22b60cf881a9157201c05c48a98baa01da452c8a507c1229e20b80ba914b0f940de48a38b8a1aa43434897912e1eda44cc2b306920abe59982af1669205e5998b350566205c114426b84d61a5a44bc779080d095e1bd8350841b095c1068350890714243ba848290d322641a843fb87f619c242fcb3305562cd2415c7050e121f1240fc7b7112e0d1a3e0c4a30f81200e1d383bc8f271b040c346978be220ac2fa4663962a2c9a302c60706a1050634981410b9315ac58443e589721edc290883907c9151629f853d0eaa18141a844c589961acc33184bf0a8a1e4a23dcbaf176e1a5a110c6630a8901de10e822100ee217a22bc2430be911561d183a70f8510961d8832687ef21a42124251898a11ea0a0c25110d2207c40184570b9205041fb845516990b4612884c505a10fd640f886907e91cee262873a8af7207c4348251100615ea267c251103e21a440184ce8ce3094433846cf84a21b3a2acc2510ab10f5643483d488630944434881f100610c21fdc869103e0fea226c251103e21a4401844c8c2f21a430b43e790d20f9a1eec86907b9162e40f858a8017207c00589eb14011a3e128881f10d2200c34744bf898a12fa2a2c4c50a8922861288b00913f207c4f4489d903e279a44dc251160522662ca86f9105617c2237c46d08de17aa243c4870851225e2c684b307b122563558867882e17aa39cc7b907460ecc329451b8a7a1ce2072c0e901c910b628d851d0762219a06fc0ed090102ae19480ab064e037c1944411903e094443484110ce2163c2164893944a27c432a489182a6051232bc6550cae1072447c7a7006e1e9c074888d86c204a2173c4970c650026173800891171ec41b0821a8b1f204c56644c5898a1edc602877b180d13162c787ac88a7207c4f4845282ab284c262415382a6055405b41718a8605c43d6410b82161ea240fc9dd02ce277a2a8c7ad140a28442a845dd8f7217741cb45c788ce2eea2e0c5c10b8e0d1a08ac2cb103d043e08a810e9113199c286c65d0a5d05be50c816f1435061628687af011604140c68184910f03ac09648858b8a17da328c3470c521942441c42510d3241404189068a1f27ec506886882cf059c28787ae80d70edc03545f78d5217da440c54b15b121fe42d88228b7f16e42df83468bbb20741ce45b78f6616dc42985dc90fb112432c487b90a21ca23dec7a700561ef23a1c2af0cda1d0a43cc039006e0de22b6c0ed0ad916ae57085ab15c521de577813f15c22b8c4358ac10c0e153c43ac41d144628e2439cae110ca2b8a11dc5d1047500fe136803f04e91076401841c8a5f200c29744279006109a35ec8030d790fe640183f88823200c20843fb90060fea216c803085921c602685f08e871d0c1a4486f8f4a01fc06980c290db076c0de463385ee0d341a1447b88ca18cc5d18b9a875309d413881cd08f50a561d483bc806b0a7401a82948f83129c3e086f882271e9c01b81128f23289c26285690f211fce3d2804b0171100e3d884a30806102c2a9474d8f5e1fcc3f4874c8a07271c28189c890d72b843088ae290d328944f78654907f072c41f84f48d2f2f245cd8696892b2f0c5e2870d0929219e19380ed81da1eaa407c68d0add1c4e166868d0e252016002835080b7016c195456f8d4615ba3f0c2d30fc11276259849c808f1e941728047004e028c1fe4803948a066452143e987d226d44de425195f22bdc12886270f6512565e187e71789123e3a587b6845f123c24a835083cf079c117834685770ae416182bb0f85143e28787aa8fdb053c0a587c28fa70f8441380e48dd72f2c5958bbb1682216c23346e19342191c3d389d113a61cc44d985f28aef1ebc045818d0f5e15dc0bf46918f661a442ec46bb8ef60f6229ac19f033a14d2332cb3d167e159458f867e89831994260415582aa0574255423b95d608ec28546b78d761adc50c8a1b142228144018a028db3)))) (q (q (ReplayFast.packedGroup 6 0x1edc08886bf0f5e1bf405a87b90796096c24487ad00a61e8c2dd87b50d861b043d3818d01161ea43f581810ede05cc3d280390e261f442c684170e420f6a088c7a70f461ebc0c680b501161eac088816702aa1e9c3d783cb0f7206143d4415583021ea2088c9a107d60fa4229889f13de27f435b8a3107f20fdc370889d13f2055451e8427089e1e9c3d187af031a02d40458053175e1edc3d58b1f07a61ea408287eb03021dbc09c813d0aee1e940cf86990f5a280c41285390caa15a40f78a390cba107429785bb0ab62b0c09f8adb11361b243678107159a11a456a82d111422c6459586d70d3a1ed40b9803700722adc3338671098a116422d86850e260ad45e9878917ea04443e5871b025e03b424e833e8223154c2ff855f173615e2083c4f3020e21143da406d8f4e1ebc0c68111005604c4036817e85a311a4575426b8a721c441a841f5905e031a0f7c7b90ebe120a0f3c77b0eea06520b9c7a7020a05cc3cf41958f72096c2ee40b58f161e9c3d787890f720f3405a83b702ca1ed42ee825f04ba20a43d1881b033a1ea20c1c569140902d63c487b9079a1ebc02985bb0d1a1edc3d587a7091e1eb405a87a3031a1ea43f581050f4a0ad445186a9011a168c3618505093a04e422580ed0f9604ba085cbc3178a157c19983310c9902d64d083eb07d2114c44f89ef13fa1adc51883f9140628443d587ad0ad2289c51e8427089e1e243dc83cd17ea1ebc02985bb0d1a2d245d787b7163e1e9c5e9810b0e361e8c0c68469056a1ea43f587a50cbe228c3548461084a1b840f385a310c6227434c8539027202d432a8a390cba1074297855b15861b2c09f8adb11361b3c3da8b9b026200dc01c8ab70aa617442ff855f05a10016002822e82971ebc40d8435010e0f82033c0670f4903863db859504d6177a05fc59508ad014e3c4878b0f72014c3d687af02ca1e9c3d183cd017e04143d440bf8f5e06340c1819d0f5102c63cb884080a71e2c02940ad8296065204cc465177501be17081ef017d014e3c48052806b12e401a40538f5e1ec43d387b900a6096c1e587b506c21e8c04582c1006e063439f80b1111607ec0fa80ad01320f842ee872b01c20ecc03784550eee1f0a11dc08b006e1dbc09c84ac84572b843058ae280a71ee43d387a300a616843d440538f722c7c3d589ef0ad22fd43da87a30f4e1ec41b0822b159a0f343d7818d006e17145a48ab913420fac1f48453113e27f435b8a3107f21b1c5e987a51256197c35487a911261b8448d8731020a059444e813100a6280c4fc8139029a22640aa88250b4626d434c8a3d14720b3432a8427083a222c32e854b158214bc56c813f0476199c364889b11421b3c58c86d116562d0442d845b04a22104262867108222b8c12080d6908b05ac0b483e1104e2112449c7af0f4e1ea43d18665820a00dc0c68665103522365e5873a91132f0c5e2870d06661fea302cae115c621ac3024845851e16b211dcab904761ec2036c13900d91a664d087a70f5226d43988698905b1e9c0c6874c90071ebc18083e28a172284409850a8fcf1ebc04583e28fab2b5438540dd928603744a0476991561e92155cb33166a0aac15887c2835b2b3423481ac8e9b1e9c01b888c84d70bc41354743947a109a39fc7b1006e22ca392c9d111391a6e34d821c8e2710e4222470b95d6228237dc03709591bde1be822e8d37089c10d422b845608b411246998be6162a34ac039006e12ba332c139025511162838444846708cc0f546118aea2f122e4c53d098516be2c589fa86ef162c32a41af96662cd415981ae86eb2224338429d8cba14bc33388730ce106be339874281c71954286406d81c6123c03641ad95aa0b4205ac9fb053901b605a806d06ea06b40d78376853b280c4128a0d112501d651c841c806b0a7401a80748b5b077c0de45798dda119c39f873a8aeb0cc419983488ae3098c3a48351094621142c085ac8a4b132c277c699178d131658a8b270cca172459e40778f1601da0cac195025512d603180c48903011403e8694867f0d1c20b83da856b1b042d741e18f6e12c438685e08397129428e40bf84b60b0404582b880cf019c05f41b58ed21d943e240af97761bcc262407791621edc3d18339066a0cf419f833b091e1ebc3c480770f4e06343d4836b06de02bc3f587ad0f4a1c4c2e286a9084a1c7c3b783e310c61eac09e816702d21bdc0da81cb07c20a3c28981e108e61ed415a88a2884b022c04188a28657199c33842d58af21f520e5c6a90c2102be3d781650e9902ae12d82c10d3501de3d788b10f6e1e8c19c8335067e0cec24787270e3a1c8c45b82d5103605943d687ab00ee0ec4212832b01da1ea405587a311621c9445b87850f0e0b543d7833f0676206c3d58077105a0cd419c87a906e205943d681690f6e0cf424786a9088a15cc2168199015d02ae3d2807f0fd610d40cc851d0396146c38585950ae21494290407791621ebc19f87a306760b5440d87ab02ca1eb40b487870f0a22dc391871d0e4e1c943c487b706720cd419e848f0f3a1ea41b7837100ee1aa42b986110c32064c21c80ae80ef1ebc40d81650f5a1e743d581690f6e1e9403f87eb086a1c7c0cc8191032602ac24081cb09de10e41a887b50baa16542ba84b506a61024147873900ed02be21a808706020a3c00081e1082e) (ReplayFast.packedGroup 6 0x268432387250f5a280c1f583e913fe28443c887430f5627bc4fc882500ea156c5668ad90fd61e943d7810506c208ec32f8b49029a1a6432781ac81b71fbc0d640af8f622ae443b8ac109321a6407181ee814b006c2ae4077866a1e9c3d487af020a1e8c0c686f50f6e1eb41b887eb0aba22644958a310e62268419d88830c8e1c9450183eb07d227fc50887910e861eac4f789f9104a01d42ad800b0d6e113c5668ad90d92246c19e833906de0dac0298627141a15a45d7813f0c46186c5fa8739163e044c3d88ab708d221dc560849915aa1b44385848316561a7403b87af016a1f1c045819b02220aea03bcb4910b6116c0ed89b5033604e434c813101c6180c203884100ee250406e80db014a082203bc46500ee02ba0edc13f0f6e0cec02981130f621e9c3d487a30fd61e941b886a90b8a1eb419a87af020a063437a833d0672189c40d814b02ce06f439184b903b60f9420c833104ca105c24e80ba841311541de41138f4e1ea43d187eb0f4a1aa42e287af031a0cd419e83390c4e04143d68665022600dc0b3817301da052c0de8723097212744538418840f0824103455d803200742ae450f95de126219dc7b90c46014a0a0cb090cfd01de218814080a701dc02943318f5e1e9c2d087950f4a0dec3548458827f04fc19d8623079a1ee2128c469157104fe51887a70f521cc44d088830c8e1c943d68a0307d60fa44ff8a110f221d0c34d86990a1e01d42ad80e3158604fc00586b7089e2b6c3648499136a1c9c5e982510d361a0c30f42518f6a2e6c1288683169109463d88ab70112120c30d8b1f16561b5c34e8433175e188c5fa87a914061eb442d846704a22eec42086f3111a186c58f84070f5615a44f787a317862f141998331156e1e9c518873113421fac06b892b1236104230fc7ad14061ea4393869b14621e9c441869901c62f4c39889a10c8e1c94287807515860fac1f489ff14221e443a1855b027e2b6c00586b7089e1b2424c81ee87ff10541ff880883df2d2431187b90f5207bc3d487b50d4a1e8a0f7c7a70f6a0d843118bf50c362c7c3d78105159a171456a81ef0cce2ae430f86a9035a1e8c0a6865e8d4b1f7c3d383610f5e0614332816b03da197230fc7a70f4a1fac3d141ef97361ed45d787b703de120c59586d70d3a187a0d6cb9b0f6a2ebc3db81ad17862f14085870d0202116234dc72700a51a1e3d7808b0edd19c604a867084771e9c3d78105047519c60d083be8ccb1e9c33287ae8cbf1bec3d3465d8fca2112327c0e3158507fe0ff85ac8c072b34234832a8a8b180c2a2464d80ea18ae4fc88248c3f211c42d846704a22eec42086f3080e1cec33888891795038e50180e30f5910ae03f842a840f081c30546118e4a27e2305c7af07c21f9a22cc4a30df2105425340fb967a1162040c08101f516fe2ad8ad88b6b2cfc22c442b810618ac343406d8c9e01b2211c42b0845162e41280748aef250c11789408aa70f742f9454d95b214be577845688271ebc082841281b7250c06d89408a2f1c2c0f7886b0cce153c28640e38f5627bc2b480e286770cec0294505956e0222262c10b17950ea65968b4081131744234870a808f1ecc16583a8802f022410180468027005c00987d2824b00440078124889f1af422743f987f2113a25fc6bd0d8d12de1fc86c6885712fc215449991361b3a241c89b1631115e44d8b16881f103c44f43e987d2227a229c9d311390ee63db877b07721eb2055c3cb0155107636c87b8822b04543d8406b80d61ee220dc0fd01fe16d21e0c6250e2502d61e080b4880f13143fa43f187e2153438383ba800b250c4a0800501ad0ff64158bc48307124c1fe40538f16014a0acc7b70966225a09ecbcb020f18445e1408d8e0a2f12036c1830a1d014e02987a70f5202343d1806d027a1ebc0ce818d020a05642d08107086904f63c487b880db014c3d6806d0c3e1eaa083c7a501060cfa036c7b700a61e9c3d787a3031a02343d481050b421e9403687ad08921de4230808308be163443183cd083a06042598167083501b63da808d00a61eb43d387a30f5216843d284490f5e041419f83cb0f561f9c0b3872d0f6e1de40c6808b10c614c4259876f027a123c03684b7020e087219fc68d0d4a0cfa1bcc379109a145a1efc7ad096614142994263904e0e62046c08d0f121ee2046c08d0f621e9c3d787a9020a0f2c3d1818d011600dc3f3843502e61ed211bc6a30e7908762ce8894811b08743d387a30f5e1ea4046819d020a05941e6881a843b1e243dc408d8f121eb43d887a70f5e1ea408287b700a61ee43d1818d006e16843d286a508a608dc36186c10f6a02341e987ab06c21f74166869b043a163420b8498846f114c3d387a90f461ec401b87af031a041411b80830ede16140b987b4846f1e9c3dc87a90f4616843d287ad10a2014c22486a50f6e1de43d8823704c61ec401b869b06c21ed2131c73d0b3a101c1ef86590962098a229c3cd0f71109e1d5878e884b1ed41d5825510b110762df82d5068d0fde2c5864e87a71a943e8833f90a21a1a096c12f0fae04b2168c0390aa50b0e370889c83df2bb4450406f879601ba0c2c7a7031a043444741838306288a0bfc7a9136a1cc4208402f8ff200ba0aac94312821bdc06b411185ae1f0a029c78b00a502d61af83a70586065c1de40538f56)) (q (ReplayFast.packedGroup 6 0xb0e2ad82c28943156c56d44878a960b0a03aca2500e90fa61f489fc88870fa44ff400b87d2002a1fac3f50ca90f76441864686330f743234031820a00c207fc0ff063107c60f885ce873f01242a442eb83da1282103c811040d09a613487ae825303b409441a5834a0baa072c2fd01c907ce3b9839e835306840d4414783e6051a1fcc4870f490b26221850a831f0b240c742d58b720b52009c0f70025003e08b800e8497184c518824b13fe0fe43a189ef079d0f963a183f881bb03744da83e481bb002c4f789fd0d6e12fc1e7888301b915ee1ee86b48adb1eb450185690c21092e00589ff0d6d03ae1b080ea838b092c0e2437f8bf60dfa0fac1f50b0d057e0af87b0899f2b3456a82d288eb017c2b6437986f21ec2150c47508e617aa0e8c7b305420742231c4cf0af62f2217bc7b1090a176c0eb8462821f043c17b4501897614042fa461d8aae001a17cc7b3049a0be20e0c1c10bd5142e21d853f0cc21172169c50b0e15065e16981970eed18563bc887c8c270fa444186b48be706642aa847c87a30f4421145bd928620c44a0459b966619ac59a44af83ae12ba1b2c48d08b90bb617686a9115d038e1b980e2852b166c328418f831e0f0c1b282948957093419b83e109550b0e36486cb0b1e2b62036c88305861a6403643198d5216642e085ea862b220c2f940c9862a0c6409640638196018c064459f8f5e28c42de80748aff26f4392406d8f5627bc03680750b3e0594517430797860c1c3da44138f6602dc13741f783ee06f2111c033044507f63d881fd022909a60b28412847f08fc134857e8a2f174428b46119422289a2d6cacd08d21f5228bc5ad0a2d180e041861b101d095e28182568a431ee424488190a4107160ef81c48bab16cc22c455d882a15720e0c1c10be9109e21387b88b9f0d341b88342825317542728128857b074c15e44b5829204c21edc5cf07b5090630082410f6112b63d983ab0e1d04ae3d9805d096900c61a4869f006212b201dc1e90076078c1a84047808e04aa2d6c58f0e1505c656a809d8e160274571400382e2000a236c46d094d153e3d486a7028912864138337051e071c2d6416f81da12843a640038ad2153c3d6800302de0d221fec3fd115a14c22e4c4a50b91178621d845c85ab1b0416a439f8f720ee43bc839f02ca1eb22efc4430cc219622c3c5390e22161c434421d8f6e1de42ce85e0828f021c016821c828b1ea40a287df028d175e0d3858d10f5095e27d825701e5036e06d87b68b531d2c2d487288b7b05943d589ef0c550ef60c883bc81cb05a4072459f8f5a280c2b486568b2f1ee41f085468083010405c43c783f2055a175c2eb078d15f61b5836f0f8515762ff84a685ef0cdc17b80e481d7052407581328aa317fc3be454d8f5e20a41f1440d803e1fea0d4c7a5033e06740d4840c813b1c2c28b860715c1026e04d809d04d9152602687d90bd5044e1d981128a6f1e9c07581490259126e0b181430fb615dc3d2440f8dc61b7c24d43e5881e271c1f483eb1342267c3fe89c8843b00441f2401381e20872007c00f002510ae045842a85ab187416a45218f7215241cb407980ba01e202bc25f02d6021402b4259832e0962198c19f0661080e1018746803b007400c80f2803f008c00f80f2824f049c3d34505877218c2271c5050f6113560b383b90eb20e5a0dfc1bf10d9134e0eb8182843b1d2c10e448f8dfa0bd4247844a896b0a9413844ab80b20e0a1aac7a706aa197a047c7af07c2023c3a7449d90ba0cda23cc7a501a20b740614419967e2102203c153028d01ee3d2807b066e011405c40478d4e011a012c03f00490ff63d685630a610966167825887e71ec42d88402846308c430983f287db1ebc0c6859e87cb1ffc42a40dd8d6a1ea44da89bd01b90f3e4fc855114261e421b1c6a30b8a16742f54079854a018c065807884ef074c13b435f86c61cd4097433b81da066401c84e3025102b605687a686731e9406584b4866b0ff45e1412d825a1e9a0afcab70c0503ce4e389c90f52057c079433180d211e405e42f9895609ba132c7a709561a9c443425986be1e6211dc4d509a612ba118c7550c2a0fca02dc05b064d08263d885b30af905360cf814c80fb01f401341ff84b207fa0f7c4fb0a060d420edc19b0e6d06b63aa8536835726f430841a988921eb20abc11d079e0d0a079c1570691039e3d885bd0355004e07380f30025060e3b087b0829b03d41f640dd81ba1db439240678f4a012c0d48066827f1ec411885b10c02175a09dc405068d044e1da87c282231ec442986250176165c0d540e3876a002206ec6470f42114a027c7a5009e060a033c7a505d2019a046c08d178501b64f789f900da1eaa06dc5df10721482057c54b0a9901de17c87ac80a7123c3c5833b079a1ed43d180530676189c3d387a90f5e041403b87df045a1f9432e83e31036021409d882701ca16b440140778f52014c03b868316921e9c2e2861b163e188c5fa8bd314621cc44d088830c8e1c943d68a0307d60fa44ff8a110f221d0c3d589ef13f2209403a855b141a002c35b844f159a2b6436480af14621e9c39889a10c8e1c943d68a0307d60fa44ff8a110f221d0c3d589ef13f2209403a855b00161adc2278acd15b21b243f587a50d521ebc082818d014a2f4c2348aef0932036c51887a70e62) (q (ReplayFast.packedGroup 6 0x72420e80f704de0be414083b5018a0a7c00f8401019e2b3412889b50ab2154c3688b9b00b616bc03a835d08121ec455b87530f1a2b0421985ad13de2c4c1bb8b270a1a03ec0af865f075909563c487b3049a1e2c3d787a5034201fc12a84350a46012c05c8401014e028414282728a471e2c3d787a5034201fc12a84350f6e0d8c02680b9014e0284139828504f61d5a12ac78b0f4a168433287af0f6e1e9c3d88735023e0f343d9811b022e09541d583c710b2148c1f081c9050609ba332c78b0f5e1e940d08665028e012c3d9824d0f66184c317841c8ccb1ecc12687b706c601343d981d305960eac3c587a50f5e068403f82750c26199408d82830839199621a87cd01710b4e18c89f90f5a280c2c5856907ea0b4a330c91b07e9197e33f845083b3216c42181d9013217b637685ec875b2e6c1d6465d92361e943ed892d162a27bc1ba43f1836a0fc43e242958b1a0a5232bc45101f610cc1d6425385820eac129805d10c209da123c2470be919563da83ab101919460eb82948c3f051c3d982550c3d08f611e82f289a32ebc3a0442f9392095c268842e8c9f2e6c20f867f108e10641d6462f8f4a0ba414988ae8bf31db42bf45bd874a16f2136c2210845009624b802484731ecc165826c806700cc11c821a840b0c643b68204875b2e8c1d645c18da21d4c42385c08bdb0e945e585bd8b7a108a2e1c1c904dd16ae1d2885b0b56108a2dec6af044116ae41182208ae31d4c43f82208897100c3b1871703810eb65cd844b0f761abc1108423075a2ebc3784251959a1b34128848688a32cf42284453937a114a232c4650ddd119e2328bbc88af119c377444b88ce2ef220fcb2b0da9002e00586b8878b002c35b43a597ea1ac2167cbf50d6508865fa822083db017c20f41ad8a7206b20e2c1ed0389099e13387b0852b0a541a3402f801a00ba018c0310f4d03ae08280ea857b0af43d940f7849a0e92078c0f701e103fe07e80fe821b0f1416740e5821a03920a3c00d028d102622b8606848f091c2e143d58b560cd21e3c74b0895099e39a8266877b07040708350853b1eb43bc829c875f102442442af894615c40db877e840b0f54392409d8e1602743118155055d04863d88ab70c9d01f60258121040a01f20c1c68b03050dd65668ab90b7a13ec1ba41fd8f62074c0fe41c5838a0cda1a5c5ed109e17c20fcc1f9078e1f8c2be42cf86960ebc16783bc80c70ba402580628a8b26d42a245b18f621cd41f940c58f6601ec0e4826f04f20a0406243838f4a0e0c03280a101850446317811080c313c42cd81af081617fc03040af956e1ec45668469015d0fce3d8868d07e5134e3d9824d0756074400e801f09a60b3c25644c78042131c2c544d38f6216c43d9824d138e007400f825701e6054c17c85f900ba0a64269464f958216b21d0c7b9049a0e8203ac9ef00e913be34984ee880310043d24647828e0baa2e8c4fb0a061742318c99f0629161658f869d00e22caa2a8cb1f0daa1b44595856b1612163a157c3e7055901c625f85850905000e55c87b1159a2ccc59a82af00e219b4570800285a302943d887a705660abc44c81af0d3e14dc2ff81310f960b420d6c7ad178a02342af85ff0aa21a5c35086e30dca06b2132c7a7020a0634132462b936a0c521fdcacd06ea11a41fd4607959a16fc30341158ff20452169c50d05a516ae24585e085a72b0c56a82d281d7063401b80ea808f1ecc3d38037008d008e0eb88788043008c01085aa8c4b040408186048c47058c0c486048037006400d85aa8c0f14bc128858e8ba320140794331956e138c2e88482839b0be40e680f2853b024419880c684cb1ecc12682cb006e0d8413a80a504c905fe4da891b0f460c540bf8377107a126c14e424192361e8c385809d15c22b8c1bb82410c0e055430b45c190b615e65fa85788a931f242f044298f9210a228bc7a7133e13ec2e043f78a1a145a1afc7ad0eea161a03ac3f700e90c161af8694817b26f42a440918f5a1de4388403f97860c1c0838305007d00a63d282e50f02024401480bc8c3f0cdc309c7b30596016413644578b7e115a206cab90819163e560858e898f095c2d7440d837605c427d837683772ae43d88ad502e21c2c2068376836f06ec0db84c68b1f12842c74611963e1d422adc279050202f223ac497068509d63d981d3075609d2136c7b303a60eac13644118f661ed41b081d307560fbc23a826c86eb0fd42868ab90f620cac206841080e32ccc59a82b300e219cc336855a8007000c1ba44578a5e1fc422b45eb8b3207022edc7a7069e14da1b1c74b06c5173e41e80f2874b0ecc1d2839a83e30bd40f840958f5e0f2c04a45bd8b7a10422b1c19f0ac605ea2d5c5ab106512662878585093117062a983768b1f14bc22b85858b1e2b5219bc147066d15560cc85550b0903361e482f5068501063d280cd00810f761ee8453136a0c5204ac7af012a06840bd407593de01d43d545b986ee26d42a9407590ea01d42b48a0506ed156e001829c8a9717743da45498e4a1db418c42ad86ee1db41fa42a98d3e0aa415687ec81e303c42e088668a8b0c541bb440180961002285c5450a3508ce12182f2839f073c11943198632114c4da855287cb002c22186b70ada0f921eac57b07a9115e578845689072bc4241449995e2126225fcaef0905) (ReplayFast.packedGroup 6 0x1043db892d0b42267c18c824b146215ec22189ef079e1d0c12889f9159a00543d3811d023e045c08d8bd3051e1d2c2e287b5173600f42f9820b0f161ebc3d2807f034200f423e818b032216843d385f30f6e047408f874b022e046c14785c517361ed45e98041125a267c18c824b146215ec22189ef079e1d0c12889f9159a00543c485dd076a0ecc1db8baf106a162c2df81a500c21e9403f82e3070602aa030cb49027a2c7c062817515721cd43c287870e521094584852f083e211c37683a5084608843578bcb0b8e216c3a98b33035e0a0413c81b700c1082e3d88ab704ce11a439a8881035e042c394848f09fe143c2128489072e2c242c58baf0a5e04843698b13075210cc37683a5084608843578bcb0b8e03ec593813d163d0186437806082eb16fc560855115aa211c38586ed0b0a16aa062c0c50f4904f61b18293051a0134457403d8f6e1e2c3d7811d0f4a16843d3811f0e9601fc08b811b051e17145cd87b517a60684020892d133e0c641258a310af6110c4f783cf0e86094456680150fb6059c2cf816502d60f842df81a50f5a280c41380010ad200f43d88ab7024211a439a8ac100e213fc3c2878701ce040c27d84a5035e1e6c369891b07ea14340af8b15075210cc09e8779046e17ec2fe83f0827b2c7c59380fb075a11444da843081cf1ec439a868d01260fcc080879d175e08a4085850502221b4c05c8b1f0b0a10cc37683a5084608843578bcb0b8e216c07d8b49164e1a14589872f1612212432480e68173167435185de807b1e2c3d7811b07c2059449687a50b42267c18c824b146215ec221807f034227bc1e7874304a22b342cf85bf034a05ac0b387b7023a1e9c08b8b9b0f6a2f4c02080150fb6071c3c480b9163e02ac5a4803d020606bc08586d11236211c16980710ea6216c22b81e0807b1e2c3d787a5022e05ac0558b49146206842d087a7133e00544f787b7023604745e9828f02ce24b418c859f02ca092c2bd8443079e1d0c1288acd0b7e06941f087b5038e1e2405c8b1f0f5a15a44138a0317361f6c48d82d307ea01c4286841f1586211c2c2885b075a030c09e878b0f5e046c08e8bd3022e0a3c3db87a50b421e9c03f8789146206844cf801513de059c49683190b3e05940b5824b0af6110c1e7874304a22b342df81a507c21ed40e380b9163e02ac5a487db12360b4c5cd8071083e211c3d6856914060fd42868ac30b0a216c061804102ea1ed45cd807f0422085401e810708ae0e9421182210d5e2f2c5d785c6827b2ae40a08b27162a04f4195820b15c107861d284230442134435741bf975e171a0a0c843083215ac0018140827b1ed456682e681870eb43da816b104e1ce41f081c717361e940d0807f008206fc0de8baf027a1ed441387a5034201fc020841d07560ed414382910672030c23c8349019e078209ec5c716121bc458983a5164e108c4218221056604f2173cb13162a2c2419583ab00b61fea16fc6db175e2f142bc4289959a2b5458f899f0f4e2ccc59a82b30ad606bc33985d116121894297870b0b0a2c4c42d8b270c9e000c1bb89b50aa50a163da83b10756196c58486050a5e1c2c13dc75304e32c4c12ac85b164e095203ccb1f17361ed402d8327175e22643fd80ed0e1614742c2854310b60eb42e388430de22c9c1d28b1308462c241108079027b04f4357422d959a1d2c5e989ef0e521b6c5d78bc50dda0e9421182210d5e2f2c2e3885b0b0a246c16941eb8f4e1cd43a584a30bea17c433e804d036e0bb41a880690b021cb41d785e283c30d7402d40ab8ff202aa05cc7a514061eb403f85c50e9616743bc861b0d460d8c11b85df009a02e4065886503960df414e8493051209ec0f081ea839716743d286a30ef2186c2ef807f06c6013405c80cb0ba221cc3a5828f0b8a07042b287b50ad224b418c857b08860f3c3a18acd0b7e2e6c3ed85930e9201a455c88af15820b8c1468ad5169210744da870b09062c2448d865d0da611341d4868f108e16d422883ac824714f40e54071897e048c03841a58a1e1264091c469106d00563c4801481a30dbc0d240758f4a01fc16f80d1018100563c587af002a1e9403f83c90e9e05ac0d0811d086a048c3d987b50756093403a80a101461f340e4822c84ab210c1d6404f961603ec1d684510cfe013c0af422d8f6609343d787a500fe0f243a7816b0342047421a8123011e01ec0228027014e0d04138855b0ca501ae24082e6802b00543da404f8a1a246c1fa40158f661e2c3d783ab0f1200540b2878d00d500563c58a31125a15ec3d285a1133e0c64221856d0e861eb42b483e514061ecc12a824d075607443d781a100fe010458f8015086a0a1402582e900c61fcc20083490f9a028c032800f0392202c116804e850b095458f878b146224b42bd87a50b42267c18c84430ada1d0c1f28a030f5a15a400a8bd30f1a1ecc2b5878b146224b43d285a1133e0c643d781a100fe10d44f789f90b162c2c2bd84430ada1d0c3038753159a0f9416185590da21eb42b48a03049a0eac3ed881b02d205ac03a87cd03a6246c55b83f5158214340b8815f162619fc3408b9b0cad0316197810705ba0ce203ac7b30f4a068403f80b9018a011420e40158f6609343d787a5034201fc020856b07562f4c585892d0b42267c18c8a31022e046c255801505f6))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc20c8ba30b62119c3dd8101059e06bc1e886930a4a0882030c59d0ef2186c35180b90895016e3c587a50b421e9c3db801500221ec43da804505ea1ebc0d0803d103605ac0b48a31125a267c18c807f13de27e425e858b0af6110c1e78743159a16fc0908071156e2b0421a81990f5a059c091824b04a206942b48a030e3e01043ed80930e6a16c43c481010f3a1ce45d781af02162e6c1d881110a0a1b4c32980b9076a2c7c2c284330dda016c5a4885b0b8e2f2c16783d10442132c5e38bb71746210c5938b1502be1984286405b80fe0b8c2c482bb068a0dac0ab40458f1628c449687a50b42267c18c87af00fe06844f789f9007a12f42c5857b08860f3c3a18acd0b7e00440908071002a1ec434687a70f6e1ed421a81990f5a206c0b38123049609440d2816b02d201045e980930b761cd420181010f3a14fc0d78b9b0ebe14743698111056a016c29f878b0f4a16843d387b10e6a00543d781a105f6123c03d81a70476034c21f804480b7016c12d824d051e2d245848353108e2c4c0e083a9163e095202dc7b10f6a1eb434685bb0e6a100c3ce875f0126048456685bf00e22f4c08882b5156e2b0407340458c721782008c78b0f4a16843d380150f5e01fc0d0803d086a066425e87ad1036059c091892d133e0c641258a310af6110c4f783cf0e86094456689f90b1616fc0d2856902d605a450180410f6e1f6c0558b4900220e541c3825d049a0a3c1c98b0906a61204022802d0c0e2f4c405891b01262e6c16983f503822c4c2868b1f1586107c5938585108e216c1d6884302822264107821300b5004603c80110f161ebc3d281a1007a206c0b5848105fe1edc0b484970e96023c03f843503221ed403581c70f120dac1b7849d0e721da440387670972013416e8479058e0d2c13f806080f300443d2878b0f5e068401e881b02d21204047816b0f6e1d2c03f843503221c7c2e287890f6a1e9424082ff092e0d3403581c70e720dac1b7849d044a15f43b484b9048621c2030c60105e500463c587af0f4a068401e881b02d205ac0558b490b421e9c00a807f086a066425e87ad02ce048c496899f0632092c518857b088627bc1e7874304a22b344fc858b0b7e06942b48a0300821edc3ed8bd30f12024c3da8b9b00c213240e08b1f00f2004403d80cb020e246c16983f500e2143420f8ac3108e161442d8457074a108c11086af037e2f2a03cc92d0f161e942d0899f0f4e01844da8553002a1edc3d781a100fe00f425e87ad086a066440d81670246024c26481c1163e2e6c3c48bd302d205ac0558b490632092c518857b088627bc1e7874304a22b344fc858b0b7e06942b48a030fb606dc3c587a50b421e9c03084c90f5e068403f803d097a1eb43db881b125a267c00a84350332059c091809303822c7c5cd8319049628c42bd844313de0f3c3a18251159a27e42c585bf034a15a450187db01be01c448d83f50a1a2b0c2c2813d0f161ebc3d281a1007a206c0b4816b01562d2400a87b700fe12f43d685a10f4e10d40cc81670246024c03084c9038228c43ed899f159a27bc05d892d136a0f8400088490d1a037c18c857b08860f3c3a189f90b1616fc2b48a0312360fd42868ac30b0a216c21c87b5038e209c58f878917a6092c12881a50082030c1098078836f2ae456085510376211c2c2885b075a246c1fa83750cc6050203cc42d063215ec22189ef079e1d0c56685bf00e22c7c3da81230ad21f6c1fa850d15862b5403c83b107562c241068b130a062c9c1fd864e81bf24b448d82d280c31e2c3d285a10f4e00543d7807f03421edc01e84350332206c0b38b9b0f6a12f43d680930f122f4c0b4816b01562d24091892d133e0c641258a310af6110c4f783cf0e86094456689f90b1616fc0d28569140601043ed806106a60044022802d00f6202c065810712360b4c1fa850d158606dc4cf831913de27e42c5857b08860f3c3a18acd0b7e01c43d387ad012602ec5cd87b50b8a1d2c3c481230fb61a3439a82b5041e084c24785d70872037c21685750a7e0abc0f58b1f0b0a04f411641b7957207042c285510866216c22b81e080c31e2c3d285a10f4e00543d7807f03421edc01e84350332206c0b38b9b0f6a1e245e9816902d602ac5a484bd0f5a048c496899f0632092c518857b088627bc1e7874304a22b344fc858b0b7e069450181910e3e0104413873903962c7c030878b0f5e28c43d281a10b421e9c4cf801500fe27bc3db803d103605a45e984350332059c496831913f212f42c5816b049615ec22183cf0e86094456685bf034a1eb450181230f12072c58f8b9b01562d242b487db12360b4c1fa80710a1a2b0c20f8585108e216c3d2878b0f5e17143db874b0b421e9c39a87290f0e1e1451881a1133e005403f89ef007a206c0b48bd3086a06640b3892d063227e425e858b02d6092c2bd8443079e1d0c1288acd0b7e06943d68a0302461e241f081cb163e1ed40e38827173602ac5a4856900821f6c1d682df04161e9c27881af0b3606dc27e834b03aa13b2105c843164e246c16983f51626030c2868b0904262b0c1d58ad500f1018655c8ac10aa22b544238289050a194c1da8baf106a01820e0c0bb0b8a1d2c2ce87790d4608dc05c81c10b260d44223828b052904f620f843280c303140ba403d8f161ebc3d281a100fe) (ReplayFast.packedGroup 6 0x15b450187ad0ad2002c5188743089e09442ac87b70e9603dc2b580e104ae2e6c0308b9b00221ecc12683ab03a217143db874b0f161ebc12783b901c20554213816b02d2059c3548b0b01a227bc1f4856d14061eb42b4800b14621d0c22782510ab22b342b582cb03a609d4141827904fa2c7c36880151692211c012807f060224ac0fb891b17a6033c3c287870b3e15cc303875310b60eb44218b2716260b4c4cf841109d2135c39440258f161ebc3d9824d084e05a40b5824f059609d413c801516920a0c58f82a70472017c0e98b9b075607442e287b70e9600441dc80e104ae055435480d113de0fa43d687850f0e15cc0d28ab9004a06a2030c7b1015e1574369851b0b0e067c41789b50a66031c2bf80f50baa167c0908b13075210cc030808b02f20c045a481c910b609bc141827d163e06f4593884303060eb2030c19f0f160fb44cf87b30ad62c2c06883e90ada280c3d68569001628c43a1844f04a2156405786d3173600444da857f0b3e048458983a9086603d42b385610f622ebc2e287b70e961e1403087350f161ebc0b581690f660eac2e2824d0f6e004415f86850d061cbc0db83c7023a1624086871f019901865a4885b0b8e1bc418a83770a1a057c340884317462edc3dd806109962f1c5e18bc5011a1c243728500819b1f8c095857d019906de0cf874b0f66093403981a710c600042cc841b03220f841cf840704dd00965e9834d004906a658f87b3049a0b2c13a82a70472017402f83ab03a2095c0b38baf161615b43c580d114061eb42b4800b14621d0c22782510ab21edc56681a90ada1e2c0688a030f5a15a40058a310e86113c3d9856b16161edc00887af088214e41b285350ac226d419a83ed0afe267c06241a990e612540ba859f136a15fa0d2c0110f5a1aa43a585c50f0a1e1c2b98b0b0f1603441f4856d140615a40058a310e86113c12885590f6615ac368884702ce2ebc566855d0b0e067c2b0882f07da26d4063899f0afe055c2ea859f06461174303833508e21d4c376891b1256216c1fd82d30b8e2c54340867f1796210c3498061174611ec2654015811600520c1cbd3021a0cf444841578f5a1aa43a585c50ae615742ea84bb0b0e1104236845c827f0af413c8014819f0f740678204827b105c1ed413b8c360cfa095c3450f7e0b5c15d412982d605a432340178e661f2c35485c5068e005c20b83db0bde139c094850b0bc9045e1c587af02d605a4400808b05821fe438f87e308a90446159887282131fe43f140fd8f5e20045a488470dda0e9421182210d5e2f2c2e3885b07522c4c3858ad507ba167c56040ef8cd21e143c3867700fa1442073c7b10a16060c3aa40df88be03f431483d303da0a62069c7b3049a0b2c095801d003e0732068c3eb0af6033e4cf85a11255032e2fc83dc818b0c5402240c3888210a2060c7810491005e2e680168157024c2e681a7002d029e3d684b1018e059c1fe40a38f5a020c3e88863096614c204ec7af03020e640438085104d023e3d783cb0fcd00ce01987b081030eac131407d8ac2159c3e2407b8996018203cc64b0c92186203ac0ef05b20aea035c2010211019e1bb85cf055901963d887ad0ef21124355855d04d6031c2b0856708b2130410b83210c31018e230876a80c30b3c136405b8e16008404e404b908e0952022cacd0ada1d0c12888810ab21b4442386ed074a108c11086af1796171c42d87530c0e131c2974041959a105c37f8ab915822b54120403d8d56118420b81a8802f1f4409d401585821fe415c4011879a1e2c3d287b500221ebc03f87890342100403287f3019e01d40718029008a10d4051801506e2080417a834300fa1efc1478738802b1e2c3d285a10f4e005400880670f5a00f43d7807f0342011421a81991036059c0918b9b156e28c4496899f063227bc4fc858b158215a450187db0fe6246c1fa850d09c615ec221856d0e86128400b8b4907ca121c24c806300821ed4083878901a62f4c02582c90b61012e2a8858510b6116c22b83a5084608843578bcb175e171a022c78b146224b42bd87a50b42267c18c801100ce0f94221856d0e8600f455b84870f5e01fc0d089ef13f2162c56084a1093200a4071806300821e9c00a87b10f6a041c2dd868d0e6a1e2420080650fe6033c174804b0fb6047408d87ff104e0a3c39c8b9b008a00443c587af0f4a01fc0d0840100ca00a408d828f0b421e9c3db8015007a1ed441380670f5a1e243f980d305d2012c31782c9072e059c14e85b0808b2c7c2a8804503be07fc3c082bb03ae0db409f40459692211c5e9899f063227bc4fc858b0af6110c2b68743156e2b0425087a70f62280c3d68baf0dda0e9421182210d5e2f2c2e3885b008a27bc2b4899f0662143448d83f4808b1d4c2d281ae807b0f343c587af0022051c3d2807f03421004032802905d61ed2014c7af022e05a440d401782d21e9402581a100fe0b9400b826100520304053808080230f345668015125a15ec3c587a50b42267c18c84430f4e1ebc0d0807f0fb628c412589ef079e27e43a182510f6e010401e871f086a12f440d819903221eb4501858b02ce15a42df81a5024600443d88ab702421ed43468ac1008a16ec5cd8061163e15442c2843300b60e5440c825b049a03445a48b09018a216c589845712362c9c1fa850d02be)) (q (ReplayFast.packedGroup 6 0x24c1d5882706a60b2c13a82a7013e2c7c36883cd005a01740698bd3159a21ec4da80270afe2d242cf8061108e181c56087710ea62b5442d83ad10862c9c589870b15c22b8c11588730c1e01f429c40499006206c04e85dd133e06840d1819101420ee409f892b065e250448d80e116920c641f380451735007e3c587af004a0bec17e83010f6609341d581d105ea2f4c3db874b0f5a024c2b48a030dfa15ac58580d1002228c439a85b3078e01cc26489b5079a1aa42ae801f0f6e00443d6874b0e6a009437e82f50b661e143c386a90aba0f344da83c709921e2c3d9824d075607445e98baf01a215a4501800b012615ac5858a3102ce27bc1f4856d0e86113c128855900922c2c3c580d10f5e27bc1f4856d0f5a15a4501800b14621d0c22782510ab2009417d83e102d6059c3db80110e961cd437e82f50b661e143c386a90ae60f344da83c709920bf41808bd3175e1ecc1d58093049a15ac11c82cb01a600b402f805d04ea15fc153859f0c0e1b4c5cd80271692211c04f8b1f00c21d4c3b8885b0b8e1bc41d2842304421abc5e5808d092a06b403e844106c9012605786d3173602a45a4884700920b34217857f0b3e048458983a910b60eb44218b27163e212c1b186290ade11dc2c340498f6615ac58589ef07d215b43d685691406002c5188743089e09442ac80af0da62e6c049874b175e1cd42d983c709921e1c3c280a91692211c0b386a90ae60f344da824d075607445e9875b01e615fc2cf812116260ea442d83ad10862c9c58f884b089208dc314859d0cb203842fe8064803f200c40d85630bba267c4f781a103460ee41d983e9125603842c3801f0ada02f42a981550a0e22d43a183e513f20ddc024859904a2162c2868b1f07b215643038ac30da21d4c25885ad16262c9c07d845b009e1ecc2b5875301f624ac1e683ab049a2c2c309813f12362d241fd864e81531ecc2b58b0b13de0fa42b687ad0ad2280c0058a310e86113c1288559015e1b4c0b383cd136a0f1c12683ab03a22f4c15f86830cf61d6c217857f0b3e048458983a9086602a4153826f0fee075c02f851f088a175a054c6a90f5a027c58f8b2701f6171c37883a5084608843578bcb17862f140468495035a1c2403e87c906fd027e354884b089218a42ce8658804f01cc3a586830ff2111401381a70b320e7a012c7890f161ebc3d9802502ca0f3429040258f120f3401240198f660eac126801880930a0c095401997862f1424a855f066600643ad840b05f20b34257401f938e27240ad801e804b00943da40218b1e14bc2cf802104ae15fa012c78b01a21ecc3d789ef07d215b450187ad0ad2002c5188743089e00943db8093049a15ac5858011084e093c1d58baf02d205ac09483b903a203043d88ab71692121c2ac8b9b028a2c7c3688847009201fc043817702f20c04495878303922f4c13782a501e6027c5cd8b0b07d215b450187ad0ad2002c5188743089e2adc24385590f6615ac368884702ce1b1407a89b50a9e15fc4cf859f0aa6163c56083770161027e24a86ed029901265cd878b0f5e1ecc2138169004a05ac0608b49161603444f783e90ada280c3d68569001628c43a1844f02522adc24385590ad600443db8093049e1ec40a28b1f0da2211c06685bb0e6a0ed45d783ab01ee093402487b30f161ebc09487b10e6a05a40b580c116922adc12683ab03a20ee40b38baf0ad62c2c3db80d10022047408f87ff17a621ec0e4826f05060a9458f80f30da2211c06b86ed074a108c11086af1796171c42d87530b1e167c4da857e80931c7c04f878b0e3e0ed41dc81670f660eac3d6824d00221ebc29f853910c601240c8836d0226104c05b82c505b6072413983e10152028442b822705e5027e04b801f0dda0534100810d0f060da442b8113082602dc162803905b6075c1398485013e08f2058c7530a1a216c27180b1075905363d9856b16162f4c1d2842304421abc5e585c710b61d4c2c7859f136a15fa0a2c1670f660eac1268449050609bc0e483e106a6051406f858c803f1ecc126801d003e058416284ac828b16ec224828301be04ae328826e812f025c3d940d7978a125436e86c4819b1d2c3db40978b961254162875a8093059c3d983ab0f5a09340cf882f10c614cc0c880f5029a051402481530b860f82012c3cd0f6a171400886a90f661e2c3d787b70e961eb4213824f02ce0ee401286c1025600443db87ad004a2e6c3d9878b0f5e093c1dc842702d605a40b38baf0b8a2c2c06889ef07d215b45018569001628c43a1844f04a215643a5824d0ad608e4165827500be017414182a704f22c7c00a86d11692211c06684950dda1c8c0c18bd3012e0e944a0891b0846033c110859f01ad060e5cd872317a60182095c7b10aba161c2b08567105e031c2ea853f0d8a1ba42fa80f108de212421b845d0c320c6c3c284ba81af1abc30386ea819b1eb4220853f0a721b1422e86e908dd018658f87b3049a0b2c13a82a70472017402f83ab01a607445d785c500221aa4585878b01a20fa42b68a030f5a15a40058a310e86113c12885590f6e1d2c56687850f0e15cc03080110d521d2c0d2849b01ae0df42ea4061957206a40b18623092a26d40ba857f0b3d00963d9824d075607443c587af049e0ed41dc842702d2059c2e280110d522c2c06889ef07d2) (q (ReplayFast.packedGroup 6 0x16642f580ff0a3e164402c851b06a2048c0cc886300ee0a8445186430c82186200bc7ad009e2d243c580d10f5e27bc1f4816b02d2059c00887b70032009455c83c117361aa42e2878717a60054584874b012628c402f807f010e1fa40bc8083060224ac41380010f0a02ac0d38849004e004c20b80f112362c7c25388090b2a0c3400b856d0f5a15a4501800b0e86113c1dc826b175e15844178335136a031c05e82290aee008200bc39b07621e7400b83510e5212c409186db09ba172202fc7ad009e2d2400a8b090f1603444f783e90ada15a4501800b14621d0c22782510ab2059c00887b70032009455c8b9b0d5217143c38bd30e962b3402f86210d8216642f580ff0a3e16444da8785175e036c02c855f06a207bc25284b10e0e15fc3cd88970e2a167c0ba405f8f5a013c5a4878b01a21ebc4f783e902d6059c00887b70032009455c83c117361aa42e2878717a60054584874b0156069c424802706a6004c0788785104e2c7c2ca857300be1edc2ca856d0f1603443d685691406002c5188743089e00441dc826b175e067c41783ed136a031c299899f01960c5411486e5178a011202fc39b07621e741a884b10246139c26e87290db6172202cc7ad0f3a14e43208477114501563d6851b0e96171434b878707721aec3a2826b09621584417846f06a219dc2f0404f8f161ebc0b5816900221edc00c80250f621aa41e0874b0126096c3fc802d00020bec2f38049909212e4078402d82d605a41f087ff06a600b41a3880b009a03fa012c3c10f2617140d380631091007e0fa87ac802b1edc3a587ad003200443c587af049a00541e4854705ea0e840b4816b07721aa41e080250f0a007a012c7b103a60d3424b81fd093a165c25c800101e2207a00ac3cd00221aa42e287b70f5a1e1c00c83c10f161ebc1d5824d0e96024c01287b1002a1bf417e82fb06021e142b9804902ce0f841a980bb068e01e428f4049873a02741dc81990322062c070803f104e1ffc1a980490f6200fc3c587b70f0a074c16580190f5a00441e080930d061a14027874b0b8a0ee407083b3076a074c35487ad0f0e0f041d58073034e158c04a85990bd6147c2fa80db0d7609ac324864b062212c42958821077a0fe407680c3045e1c24192835706ba02dc16b8232809f16a43e581148093158c05d83470b3217ac07f851f0d7609ac322863d096214ac45183bd08d6178200ac78b0f5e00443db8019004a1ec43d683c10d5217143c3874b012603dc12784270772059c0b4816b00920ed43d882cb049a1ebc04580150ff2094c16b82870caa1ab41ae87ff0e3d012602487cb0e6620ec1f7857301da14740cc84e7004e000431086c10b221e2c3d7816b02d2059c3d6801106020f843ff835310c60d1c2f5826a80931aa42e287ad0f0e0f043a580930f0a15cc0248461099203c420285a90b2a1ba42c1826a80931aa42e287ad07821d2c04980bb0b1a175c2c885eb01fe147c13584770c8a228a01fc2cb0756093402c8367050209da013c09310921f4409e40258f5a0f0439a8785003e1bf42478187034d007e2e286a90aba1eb43c3874b049e109c1dc81670b0e158441780c708b210ec3ce87650c7e055a00cc7890f161ecc1268019076e1ebc3da8165079a177200cc7890f6a1ecc3c587af003e03443d685691406002c012824d0ad62c2c51882f507560bf417d8baf17a60744180861f079a1ec455b8735091e12dc03989b50e3e012401287b30f161ebc00f85c505fa0bec30f87b1136a1cd424784c901a21eb42b48a03001628c455b84b70f6e1d2c37e82f50f0a0f341808bd3175e0eac008878701260934585816702d60e3c06089ef16920fa42b68743090e15645cd801917362c2c068800b14622adc25b84870ab22d243d789ef02ce13243d887b307561714126856b033e20bc01380e308a6134c2cf83770b1e2b0428686d30112211c58983a910b60eb44218b27163e18a404f8897054e03d406f81b6803314e400c803f00ee150429d8231009e102c20a820905ee221433a86790b3207b42eb404f8a36165406d87010536039a024c81b0bba200c0c081a10346267c4f7819112560c641f4891b0aa6019c1e789f90a1a1d0c2c58ac30112121c2c784a109322c4c36983a9173610cc02485c70de20e9421182210d5e2f2c2e58307082501262b5885b01f62d2459380c107ae015201fc7b3049a15ac585806908922c7c14b86d1054a211c2e886ed0afe0e942cf84230b1e15c2013c19f07da18c200fc01f0f69008630b8044803f1edc3a587ad0126009437e87b3049a15ac585878b01a2004451887af05ea0eac17e82fb175e2f4c180801f0f622ae411c86130596037441387ff04ea27bc1a9871f054e0a7c1f485c5013e2c7c1e680490f6e00443d6874b0f161ebc3d9824d004a0bf417d801f0f62184c35485c505ea2c2c55c80dd146203444f783e90ada1d0c12885590ad6024c4138353059609d4153809f163e1b441e68acd110200b40e9830117a62ebc5cd80270f96169c10d81fb017e2d24030884700422f1401f86e3048d008637683a5084608843578bcb0b8e216c3a989b50041009e00887b7004a1bf417a878b0f5e0bec17e83010f66093400f87b10c261eb43a585c50f0a08e402f816717362c2c55c80dd146203444f783e90ada1d0c12885590ad6) (ReplayFast.packedGroup 6 0x26d418a837707ee2c4c1d4885b075a210c5938b1f0c3602e2009c5c50e5217a427284df0041002e2ce861105bd000e00c87b700221e2c3d78129004a1ec2000c78b01a21eb42b48a0300161edc0498019002228c43d78acd0e9600545848003023a0f2417a89ef07d215b43a1844f04a215641e087870b8a1aa401287b115720d344408001002e206c3c781a10346066c1d383a3125620d4297801b1692004c31086c10b3217ac28f85910d2e2e6c0eb89b5017a27e42c58ac115aa1c2c589804108561e14344863712362cd430a86d307522c7c423885b164e210c5d184670f7600b40a1855f08ae01ec5e38baf176d00b63c587af05ea1ec41a683c9023a206c0cd878f074e0e8c00d8b49034620d455c8a3113de03440d0892b017a27e42c58ac115aa1c2c5898b2710860fa42b68743110214bc1d4885b17362e8c23387bb0f5a15a450187b7002215dc01686170aae0ab419a850d08ae0cac0224041802a2c243c587af00060f2408e80110f6e1eb4049874b00320f0401287b10002005c40d819b03460bd43c783a7074620d45668ab9146227bc06881a112561aa42e28013136a02f44fc858b15822b543858b1301fe013409286210d82147c0eb8b9b0b321a5c2c885eb069a006c5a483e90ada1d0c440852f076215a4501800b089e09442ac817d0aaa267c016814309f6129428b855f10421434321863b0656246c4518b350c2a1a0423586d307522c7c07d88431286211c22b8ba308ce1eec020404580f619fc277404188c601ea016c51b05ea1e2c3d783c90f1e0e8c1d8811d1036066c0d187b1069a0d441bd843b0a2a03b419480db065a0ccc2ba87e10362088a009c78b0f5e000c17a80110f6e00643d680250f620d341e4811d01261d2c1e08001002e206c0cd878f074e0e8c00d8b49159a28c406889ef07d215b43a18ab91102005458481a3106a14bc0d0892b0762067c35485c50ad2280c005844f04a215643e880ab034e212401383530026105c078803903662c7c0f48595083e157c1a881ef136a02f44fc858b158201045898585164e216c391871d08b600b43f4808506022ebc376804501d2043c09a8132808b145c0a08099179601ec5e38bb717462e6a016c4a50f161ebc1e4811d02fa06042aa84f5032614b411f401b8792022c12d82c103f1005e0b4816b092e00b2000c6a905ea1d2c000825d038e01240fb4003879a1edc00886a90b8a000c4da80190c421b0428f85990002013c5a480170f5a009455c80dd17362f4c00a8b090e962b34501878b01a228c43d789ef07d215b43a182510ab2006c27d84b10afe1aec4fc85dd0b16097c3038ac10ffe2b5440d81a112560114215863704822cd430a8b130da60ea458f804a808b1e2c3d78017000600043db87ad0d821d2c2cc89ef003612c435d85dd04be1ffc40d81a11256004400c8025157228c406886a90b8a26d427d857f13f2162c1f4856d0e86005458485eb0286157c3d880dd04a215643108591009e2d245cd8bd3159a15344cf8553175e225c58f81750222011200dc015161200443db80190f5a00943d88ab901ba1e2c51880d107d215b43a182510ab22b343a585c500061b043c286a90bd618842c8851b136a147c00080f9009e2d2400b8b9b0f0e2f4c04987af045207041a88b1f06f6110400d807f060210ac495800f0d1218dc05e87fb0bc227e4245858b066a2ebc0ba401b97362ae406e878b146203441f4856d0e8609442ac86d1108e2b3450187af030206340c8818b133e006c2ee825f0ffe05ec0d0892b017a154c4fc858b0c0e2b043a9840d04e1006e1f4856d0e8622045cd83b507662ebc41a852f0ea6216c2e383ad0de2210c1d28b2708462c4c110870b0d5e2b545e58ac1020e162c00e81aa8007013c5a48017002a2c243db80110d521d2c3d680190782212407885950b8a105c253891b00262c7c3c281a7004e02ac0128ab901ba2e6c3c38bd30f16034451889ef07d2000c37386db0dd22ebc5e2801b0b9213dc2708313136a10844cf80cb0189006e3d680110f1628c43d782290aee0d440678441008a0ff44da81050c61000e2b6874304a2156456687ad004a2ae4440874b0f0e171435487850ae60f0442480f10b2a004c58f81a7004e02ac5cd8bd3012616a42f484eb09ce139426f899f00420f742af8baf0006006c0d7862b0089013e00b80110f6e00643d680251572037435485c50f0e0054584874b159a1e2c0688a310f5e022c0ca81e7030227bc1da83b3033206340c8818b07d22ebc4cf88350ada1b343a185591102000c31086c10b3217ac28f859107b21a5c3a2851b0f0a19ec34284b100aa0d44293852b0876013c3b286390a91013e2ec804f087617644108677043e136c30e404f8cde1ca433880c2800714bc4f787ad004a2ae41e08b9b0d522f4c3a58acd140602ac0d38849004e004c0788b1f0b2a107c1ee89f90b162b0456a870b162616145938433009e0b7c07d85b516662cd4159867f0ce617442a28002809f1eb428d89ef004a0f045cd85c50f0e2f4c0498a030b5217a427284df139200842af86ed074a108c11086af1796171c07d85b50cfe151400140218f0a110421d88210eca1f2407785e0802f004435485c500321eb41e087b70e96024c3c587af02ce05a40b5804f002e189c12e828f06021ffc1a9858d068e)))) (q (q (ReplayFast.packedGroup 6 0x28c4068800113421e9c2d0892b06320f9436685590f6615ac369824d0f5e06340828731014a0bd42568bd3175e0afc5a4802080070f340014019814a1ecc12687a706da0d640a78537003204c425682f9070200e416681d7048a0de2001c7890f161ebc0018001003a1ed2001c7890f6a1e2c3d787b301ee2c2c51880d1000226843d385a112560c64221818d04d215b43a183e5030201b416185590ad605ac0018169038a2adc2c780c116921edc00881670f5a0414431853907da068c38f8baf049a093c035809717a62e6c2e08b1f028a1b0c0ac402195aa1c2c58983a900360762001c0250f6e00443c587af00061aa42ae80010f4e063413487ad020a0ee401083910a12206c0cf874b0b0d00963c4878b0f5e1ecc12787b480431e2c3d780010f6a007604387b3049a1e9c0c68105014a0eac21383e10392026c25a82f880071e2c00087a70f5e063413487ad0f6e0414008818110c61aa40b3855d003a1e2c00087a70f5e063413481810f6e00443d6810510c61aa42ae8002803b00743a5835e803b1e2c3d787b3049e1ed200dc7ad0ad2280c340832b0b72143200cc0a501920be200bc30102f900563d9824d0f4e0634082818f008e08641ad84128027028c0dc400f8aba007c22c400b959a1e2c518805a8007059c1dc874b0b0d00061e6878b0f5e00040ce81651036046c014828f076e1e242a540018f6a1e243c587ad0f6e006400887af0002000c08e83c903e200943d8400997362c4c59380fb075a171c22886f10cfe0e9419584230a1a08841bb86af003a1312003c7ad08921de40534003879a1e2c3d780010f5a000c00887b700322f4c01287b1028e0f045cd86a90e96001c03f808501060bac413800f0052109c3c7819f0346066c58483b1074e0e8c11a80090206046420a80ab00761664442400980221edc00c87ad004a1ec455c80dd0f1628c406889ef07d215b43a184870ab21ebc03780830f0a01fc5d78b490d5217143c3874b0012188436085990a3e164421580db0a36246c34486430c6e185458f800b094a1c0c38384a90a29002e3d6851b00220d4400d844107a9002600887b700321eb401287b1157203743c58a3101a20fa42b68743090e15643d7819b0346067c0378b490d520f040d38849004e105c01e8039123607a44048b1f0abe006c27d89b50afe27e42c5858f0b8206bc155804301b20082003c0110f6e00643d68bd3004a1ec455c80dd0f1628c406889ef07d215b43a184870f5e00040018147175e01bc5a48b9b0e9606040cc818d0322062c4cf80151612002c2ac810302861294258855f000e188436085990a3e225c35d8b1f0bba0f7412f89f9104e162c248858f1042170431d8b34800f1edc0a181030abe1eb429e84b1094a0df40c48011003200943d88ab901ba1e2c51880d107d215b43a184870ab2267c5d787af00de2d241e08b9b0b8a1e1c3a58bd3034e009c3c283dd13f2162c2c780070e3220fc27a821d09ee13e400b400780722ebc0378b4917a6225c39485e9163e137c2e08b33166a0acc42f81af08420ac423f8043000e0364028815d0556044c0ed83730011002e3d68001000600443db801917a600943d8878b0f5e051c00a8b09030206344cf81991572037451880d113de0fa42b68743090e2ebc0378b4917361aa42e287870e96002c31086c10b32164406d878507ba27e42c58ac1094212642c7802d0f5a0004001878b0302002c00887b7003200943d887af028e005458481010a7e08a43db801917a61eb40088b9b0f161ebc00080250f6201bc5a4862100262c7c55c80dd146203444f783e90ada1d0c2438003030206344cf83dd13f2162c56084a109321b44423837b0d82147c0eb818b028e2ebc01f858f05fa20743a9828f073a216c1da83b30b8e17b43d88bc30b96041c18187e1006500fe3db801917a61eb40088b9b0f161ebc00080250f6201bc5a48ab901ba28c406889ef07d215b43a184870ab218840098b1f0da2211c21d86c10a3e075c3a585990006036c2e28591030206344cf81990ad2280c213878f07621e7428a803f077e13344da81a1139215fc49589f90aa6162c1bb8ac10b1e0fdc13d403f81da0dec3a585c50e5217a43e584db065215d4384803301de1a42016c351082a17dc306860903ca078c3aa8007066a1f1418f8615002d00860ae805080371e2c51880d107d215b43a18011102e00142e080cf0c9a163a00bcb1f08421702003c561000d00561268081007e1772009c7790171002e3c587af031a267c00887b700321eb45e980250f622ae406e8a3101a227bc1f4856d0e86121c0008003175e01bc5a483c117361aa42e2874b01562124114841707ba27e42c58ac10942126400581630b2a157c2fb82ef05e2036c37e84271612163c36988470dda0e9421182210d5e2f2c2e3885b0ea62c7c30d8614801700443db80190f5a2f4c01287b1157203743c58a3101a227bc1f4856d0e86121c3d7818d133e00040a3809307820f744fc858b1582128424c8849082e02ac114806f0fa2069c0138199169217143c380030e96146c1a8843b00261bf4213878f07621e7428a84d913922c2437e878b14620f744fc858b01a20fa42b687431736004435487ad0f5e163c3698847001617dc00a852909aa00ec14781a1005100561ee89f90b162b043d685691406) (ReplayFast.packedGroup 6 0xf0431386a911461edc15a85390e960d1c00784590ae612cc24f8513098611cc20740138f6a00543c580010f5e004c042802717a6006455b878b1462034400089a10f4e1684495831908861ebc0c682690ada1d0c4f789f90b1600941d58b090b1e0044009808b0006020c08282d107ca121c56084a109321eb405287b70f0e1aa43c2802302762c7c5a48baf0b822e6a013c7af0f4e04141a7806b005203940748135025900963c587af0002000c00a8019156e28c43d3818d04d226842d0892b063227bc4fc858b15820344221856d0e8612841f284870932004c008808b01061edc3d68085020a15a43c7816900d62f4c5d787ad0f0e04ec58f8b49156e2b0425080a5140624ac3d3873113420b4435487851736008c2e083310a1a0ddc4da855280472f0c5e2808d02161c241ff401380021e9c3c587af020a0f8c0b38011031a09a43d68863002a0fb43db853902d205ac0358bd30006068c38f8a3101a226842d0892b06320f94221856d0e86006455b848713de27e42c58ac10942126439c80a510260b44354802307620e9c1d58385161214bc5cd80250d1a1eb430d800705aa1de422480130879009658f8baf004e17045a484f304060b8415d817d06b2053c0ff831d025d008e00c878b0f5e00043d381050006063416883e302ce004413487ad10c600541f687b70a7205a40b5806b17a61a341e081a30e3e28c406889a10b4224ac18c83e5088615b43a18ab7090e27bc4fc858b1582128424c87390ad21cc432983b9175e1c442518b9b0046280c4958377136a154a011c50d09c60cc4011874b05aa167401e881e80472c7c2c28025169213cc03a8203016a1fb40be8131004607fa012c025031a0964060801b163e17042e5832f092a0b1406a805d0165009642d8b090b8e2c4c01240278e962f0c5e2855f065e0ccc2ff841505b600d44424025964e007200dc7ad0c360cfc16a8449014500563da878b0f5e0094045800300221aa43018b1f169211a451880d1000226843d385a112560c640c6826907ca110c2b6874300322adc2438acd1102143c0828731014a0b444f786d113f2162c56081210b0a216c22d87b70aba042c00a83ab16122c4c00d884308ca2ebc04c8bcb00f62f1c5db8ba3173500563c5800100061e9c3d7818d04d21eb400c8ab7146203444d085a112560c64221856d0e862b34440846907ca121c2878025020a0b444f789f90b162b0409087b70e960044045868d01061e1c3c286a90ae61574052810b00e2180c58f86d108562d2404387310f1e0054329816707c22c241dc8baf0042161c0078bd30ac220bc1bd843b069e176c39383df0f2a02ec0e1841707b610b4253833b0bfa17ec0da8518804b1ed400886a900061a343c580010f4e1ebc0c682690f5a04141f1806d00322adc51880d1134216844958319088615b43a18acd110204840388ac113de059c43183ed08d20f94243850f0ad2280c39880a505a21b4c3db874b0a72157422c800f0216001c1dc8b1f0b0a093c3298b0916262e6c00d843301f6115c0138bd3069e00941a182071692210c5d184670f7601ec5e38baf176d009e1d684510cfe057c2868377136a154a012c7a7031a041402981730272075c18e8304803b1b4c421884717461bc45db8bcd0b790066001878b0f5e00043d3818d020a00443468027004a1aa45e983550032189c12d825d0856168c0be8137024900663c587af00021e9c0c68105004e00945e98815000609a400c801d010e02143da8185063a125c02986328033009c00a8018804f1e2c3d78147000200b404280270f6900b63c587af00021e9c08283e302521ed2013c18505d50096001878b00021e9c3d781050d1a00dc0c682690f5a004435480250c4e097c12d825d0b4610ac451854d0f0a1e1c0cf81670f6e1d2c2ae82b50b0e14e42b987d110721ed43e0807702de04c415081510dc6130a012c025002a0eac3da40259612006400e87b70f6a00443c580010f4e1ebc08286a90aba000c0458603163e2d2451880d113421684495831908860634134856d0e860f941288559014a03ac085889913de2e6c4fc858b0c0e2ebc2e0401f862e20b200ec3b100221e2c00087a70f5e04143548037031a09a43d6871f07da0f8c43181a302ce1edc3a5853908b21ed429e8739105a04c4076814f0a321f843ae401980221e2c00087a70f5e041435480030d1a063413487ad0b421e3c329816707721edc3a587870aba003c2c38441087614fc0cf856110c60f7c34385a3010602ec20b8809094e087c24685d30bfa06d42db401580221aa4001868d049a1e2c00087a70f5e063413487ad020a1e3c329816707721edc3a587870aba003c2c3801f088210ec29f86c5033e15841ef86870b4618d431680bb0f0a03c40ab86e50775000e2e280030f621e2c00087af04ca1ed2001c789079a000c3c587af002a021c04288270f6900563c580010f4e1ebc0c6801d0006041438f83ed0302068c0b58389002a1ed43d9824d0f4e096400c8827082600ac185830f024d0076001878b0f5e0f3400e8087010a209c3da401d96162b34234878b1462034400089a10f4e168449583190f5e0fb40ce84430ada1d0c00887b70346067c082871f0d5215743a58003031a06040b3806d071227bc29c8607002a1f042af8ab706fa2b043da8b0b0f16)) (q (ReplayFast.packedGroup 5 0xc41548016802b2d24518831913f2162c3d685690a1a2b0c5cd87af031a0c0443187b70f12133c3a586a900e20f3400a401783ba073a00acbaf0f6e1eb440185c102ce2c7c29c80910ef216741de40138f5e0c041e5802f0c15003e1c7838d030100161e685c50f120012005c0170f5d00163da800f0f621e2c3d780010f4e06340c280050252051c0c0808505d50016008878b00021e9c3d78105001e1ec40c682690f5a28c44d085a112560c644f789f90b160344221856d0e862ae456084a107ca121c24c87b70f0e00dc1b080ad014a03ac44c818500061cc456686a9000a022c04380850602020c5a4828f038e1ce4029878508ea008c5e98013001e1e2c3d780010f6206140028087051e0c040e3801114621e9c0c6826913421684495831913de27e42c580d1088615b43a18ab9158212841f2848709321edc3d681050f0e1aa4045800301061e145cd8361010a014c23a8bd3014a008c39c8b49159a2b5401b8131029e02b407588990ad2280c398800b159a1ec401b8ab9076a0e145d787e1032e086c089883504861cf40ba400b849e2c242c786d3108e246c0058b130752216c1d6884302fe1a02009c81b084e1e3c0d18b09074e2ebc41a858f0da60082002cacd0f1600040078a310f4e1ebc0c6826913421684495831913de27e42c580d1088615b43a18ab9158212841f28487093204143d88037014a03ac44c8361030a1eb42b48a030e620fb41f1817302d626d42a9837702e201c4369847517a6001412d824d16922c240bf8b130d020ea407d884308b60eb2002c78b0f5e00043d38105001e1ec40c28361006e0f8c1f6817302d611d45e98a3101a226842d0892b0632063413483e5088615b43a18ab9090e27bc4fc858b1582128424c80a501d622645668a030e6204c44da855306ee05c403886d30f5a068c00888630f6e053c05687390fc22e6c00a87ad0ad2280c2a983770a1a059c29c8ab90f620ee41c28711175e065c002860502260cac0848b151692004a00ac24f0ca62c241d3801f022e20d45e18baf01f9004e1d4801310b6171c00e401392361a3a007c7890f6a1e2c3d7801300061a34313842b00322adc3c58a3101a200044d087a70b4224ac18c84430f5e0634134856d0e86004c1268b0913de27e42c5858f1582041405283e5090e156412e825b1692097c00187ad0ad2280c398801107c605f41c5802b0262052444c89b50da6154c1bb850d09c62c4c1d4885b08b6003c01387b717a60eb44218b27163e07cc00d400f8f161ebc00087a7020a0634009825d02fa00ac09882690f5a052c12d815107c60d4c0b3800300221a343c38785033e) (q (ReplayFast.packedGroup 4 0xc00987b10f16034400089a10f4e1684495831908860f145188ab7096e15b43a184870f5a15a450180050f5e06340828731002202943db8789001a052444c89b50aa616bc2c58ac1094212640038b4900121eb43bc801a80132c7c1e687af05fa0bec5d782f517a61e9c0c681050e6228c400589ef06ee2e6c28683310b822f0c18183090f79001e3c580d1000226843d385a112560c6422183c51462004c55b84b70ada1d0c24387310f5e001417e82fb06020fb400689b50aa616bc2c58ac109421264082818d014a052444c81a3001e00443d688630f6e1e245d782f517a615a450187b10796096c04780b5001627bc0b382030f9e0ddc29c8acd02420adc2868b9b0d5211a43a58071065615743e086d3162a12c4003816d07522c7c034843300120a8c584400d8f161ebc00087a7000a0bf417d8301020a063400a800d079a05f200ac7a7026200ac41340138f161ebc00087a7031a004c1e6826880271ed43c58a3101a200044d087a70b4224ac18c84430ada1d0c3d6856907ca280c3d78105006e001437e818d0e62004405282f505fa0bec075882d02622f4c18089ef11320c241f689f9178604dc2c589b50586154c1bb850d1586128424c8013002a1ebc3d3830107da068c0c68105006e04c41b080eb028e0cdc00580570786) (ReplayFast.packedGroup 1 0x7ab0f461ea400087890f7100062e2878b0f5e00043d3818d00060f3413440038f6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800081008008000000040001000000000000040008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800081008008000000040001000000000000040008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800081008008000000040001000000000000040008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 102, 156, 174, 207, 219, 228, 235, 251] 0x800081008008000000040001000000000000040008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
