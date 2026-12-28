import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13866927e)) (leaf 0x13a26c4681d)) (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3bc758cf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x150870)) (leaf 0x1762d459833)) (.fork (leaf 0xb614c2581b) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2022043f871) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14f69728c)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xb215422815) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea39452865)) (.fork (leaf 0x12e25449883) (leaf 0x11b62f26e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1438d6)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1578fe)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1616bb296)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 45 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 50 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de74282)) (leaf 0x1be2844f897)) (.fork (leaf 0xde14427847) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x17def42a6)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x149862)) (leaf 0x1622a453889)) (.fork (leaf 0xee1642b817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x148e8a512)) (leaf 0x1822844e899)) (.fork (leaf 0xb615429813) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1686c929a)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc3583b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xf21a432849) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 58 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 43 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13ae6e4da)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0xba1442680d) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1776e72a2)) (leaf 0x1e62dc59833)) (.fork (leaf 0xc21742d855) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x153ea028e)) (leaf 0x3483905a0a814a28842024)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1822f45a8ad)) (.fork (leaf 0xca18c22825) (leaf 0xb5563234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2644a893) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x146685286)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x1f23dc798d7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c428831) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2bb)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1646c1298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xc21642b819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 39 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 46 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 42 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14167b284)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x184f022aa)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x10315d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x15deb4294)) (leaf 0x1d22e454889)) (.fork (leaf 0xee15c23817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3746a855)) (.fork (leaf 0xee19c2b837) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c69128a)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe615c29813) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61ec39833) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16bed029c)) (leaf 0x1101b1)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021f42e83d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 41 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 49 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 44 5 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x139e6c280)) (leaf 0x1ba2844e895)) (.fork (leaf 0x19a1b42684b) (leaf 0x114a27))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043c871) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x14785e)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1101d1)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda19431845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16626c49883) (leaf 0x1388c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x145683286)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a21842884f) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1626bd296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x12ce52278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨(up h 38 [37, 54, 102] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f677282)) (leaf 0x14227c4781f)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742a81d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15aeae292)) (leaf 0x1722a452889)) (.fork (leaf 0x1ae15c29847) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x149e8c516)) (leaf 0x1c22844e891)) (.fork (leaf 0xe616c2b853) (leaf 0x112a23))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc31853) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1696cb29a)) (leaf 0x1e22c456891)) (.fork (leaf 0x1b617c2e85b) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f43d875) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 48 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 43 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x13be704de)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc69873))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43582d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a6ed2a4)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1566a5290)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xbe1642b817) (leaf 0x5702e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0x11b806))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x147e88288)) (leaf 0x1822844f899)) (.fork (leaf 0xae15429813) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439863) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1822e45b839)) (.fork (leaf 0x1021842e851) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1656c3584)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b235464859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 38 [34, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 47 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 43 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d284)) (leaf 0x17e27c4b81f)) (.fork (leaf 0xc21442784d) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1568fc)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1101df)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x15eeb6294)) (leaf 0x1762b45588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x104177) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c64869)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x14d69328a)) (leaf 0x15629c51883)) (.fork (leaf 0xba1642a845) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3b472865)) (.fork (leaf 0x16228448889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14f8ee)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61bc3584b) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 44 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x140850)) (leaf 0x1ba2744d81d)) (.fork (leaf 0xba1342580d) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f841) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15069928c)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1aa15422815) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625449883) (leaf 0x11c63126e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x144e82286)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18c7112ae)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xbe16c2b81f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x161ebc296)) (leaf 0x1da2c4568ab)) (.fork (leaf 0xc21642b855) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c31827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 42 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e675282)) (leaf 0x17e2844f88f)) (.fork (leaf 0xde17c2784b) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3746684d)) (.fork (leaf 0xda1942682d) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x154878)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x159eac292)) (leaf 0x1d22a453889)) (.fork (leaf 0xbe15c29817) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x14968b514)) (leaf 0x1422744c821)) (.fork (leaf 0xe615429813) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x168eca29a)) (leaf 0x1822c456891)) (.fork (leaf 0xf21642a819) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 48 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 43 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13b66f4dc)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x19a1b42884d) (leaf 0x1ee3d4798b3))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3282d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xba16c2a84d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x18622c41803) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x148860)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xbe1642b847) (leaf 0x4f01e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d42a835) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2744a893) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x144858)) (leaf 0x1c22844f89d)) (.fork (leaf 0xae15429843) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2bf)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2781f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x164ec2582)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21642b849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ca31461845)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13e2744d88b) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 39 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 54, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 51 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x141e7c284)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x185703604)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10915d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x15e6b5294)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea35462855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14ce9228a)) (leaf 0x14e29451883)) (.fork (leaf 0xe616c29813) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31833) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe619431823) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x16ced229c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xf617c2d853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021fc3d877) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13a66d4d8)) (leaf 0x1ba2f45089d)) (.fork (leaf 0xa21342280d) (leaf 0x2023c4778d1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43584d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x176ee62a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3546689d)) (.fork (leaf 0x20220438861) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x152e9e28e)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xea19431845) (leaf 0xb4561234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x145e84286)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437869) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2b7)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14c868)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1b21642b855) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1722844c889) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 39 4 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 46 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 42 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1428d4)) (leaf 0x17e2844f81f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x15587a)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742681d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c4f85f)) (.fork (leaf 0x10e189) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x14a8e4)) (leaf 0x1722c454889)) (.fork (leaf 0x1ae15c29817) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14be9028a)) (leaf 0x1822844e821)) (.fork (leaf 0x1a616c2b853) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec598ab)) (.fork (leaf 0xd619431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3a472865)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x14e86c)) (leaf 0x1e22c456831)) (.fork (leaf 0xf61742d84b) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021f43a85d) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d88b) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 44 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1418d2)) (leaf 0x14227c4d897)) (.fork (leaf 0x19a1742680d) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3346288d)) (.fork (leaf 0xe21b43282d) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x153876)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10ea1b) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1576a7290)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xee1642b847) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39857) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda19422825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x148689510)) (leaf 0x1822844f891)) (.fork (leaf 0xb615429843) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61dc39863) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x165ec4586)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b819) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(pinD h 40 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 47 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 43 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x142e7e284)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1a233c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1141df)) (.fork (leaf 0x13a2444688b) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14b866)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43b839) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de3b4758ab)) (.fork (leaf 0x110197) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14685c)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a22c448889) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x16fed829e)) (leaf 0x1762d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec35863) (leaf 0x122894))) (.fork (.fork (leaf 0x10614b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17a2744d895) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1386694d0)) (leaf 0x1ba2f44e89b)) (.fork (leaf 0xda1742684b) (leaf 0x1de3ac6786f))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b616c2984b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f861) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14fe9828c)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba15422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11be3026e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x144681286)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe214427849) (leaf 0x1ea3cc6a875))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744688b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1616bb574)) (leaf 0x1622b45588d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e434839) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 38 7 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 45 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 42 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13de744e6)) (leaf 0x14227c4b81f)) (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17e6f52a6)) (leaf 0x16a2944a835)) (.fork (leaf 0xfa1742a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1498e2)) (leaf 0x1722a453889)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f195) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x14968b288)) (leaf 0x1c22844e899)) (.fork (leaf 0xe615429843) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31833) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c71863)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1686c9590)) (leaf 0x1622b454831)) (.fork (leaf 0xf21642a849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 43 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13b66f280)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x19a1742884d) (leaf 0x1ee3d4798d3))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346288d)) (.fork (leaf 0xda1ac3284d) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d81d) (leaf 0xda19426845))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1546a128e)) (leaf 0x10e1a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x87))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x146685508)) (leaf 0x1822844f89d)) (.fork (leaf 0xb615c2a853) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2bd)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x164ec2298)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b21842c857) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 46, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 42 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 51 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14167b4f4)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1857032aa)) (leaf 0x17e2dc59837)) (.fork (leaf 0x10815d) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15623445883) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x15deb4566)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea35462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1141bf)) (.fork (leaf 0xde1a433827) (leaf 0x11d88a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14c691520)) (leaf 0x1101a1)) (.fork (leaf 0xe616c29843) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x16c6d129c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1b61742d81b) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61b43584b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 41 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 49 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a66d280)) (leaf 0x1422744681d)) (.fork (leaf 0x19a1342580d) (leaf 0x2023c4778ed))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d234464889)) (.fork (leaf 0xe21b435865) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b616c2581b) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c841) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1478de)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x11a804))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x145683504)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0xe214427811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6388f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2b5)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1626bd578)) (leaf 0x1da2b45582d)) (.fork (leaf 0xb215c2a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 39 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 38 [37, 6, 102] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 42 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x142854)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3103205409812022443084) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15b6af292)) (leaf 0x1d22a452889)) (.fork (leaf 0xee15c29817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14585a)) (leaf 0x14227448821)) (.fork (leaf 0xb615c29813) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc31833) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe61ac32863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ca38c62865)) (.fork (leaf 0x11318f) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1696cb594)) (leaf 0x1622b448831)) (.fork (leaf 0x1b61742d853) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021f43d85d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 100] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 48 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x141852)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc718d3))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1722d452895)) (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18628c41803) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x156ea6290)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x5b036))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432835) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x148689288)) (leaf 0x1c22844f899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842e821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x165ec4298)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19a32462845)) (.fork (leaf 0xe21a433829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 40 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 38 [34, 6, 102] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 47 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14267d4f8)) (leaf 0x1be27c4b81f)) (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1887092ac)) (leaf 0x16e29c4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1121df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x15eeb656a)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1d239c54869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14d693524)) (leaf 0x1662ac51883)) (.fork (leaf 0xea1742c855) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da39462865)) (.fork (leaf 0x1a228448889) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x16f6d729e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1101c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0x122814))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1422744d895) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 41 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 61 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 44 7 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1408d0)) (leaf 0x17a2844e895)) (.fork (leaf 0x19a1742684b) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b616c2981b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043e871) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150e9a28c)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xea1cc32835) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625449883) (leaf 0x138840)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x144e82502)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18ff1862e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x161ebc576)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xb215c2a849) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d638c5586b)) (.fork (leaf 0x1422644a889) (leaf 0x12c651278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 45 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 42 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(prev h 63 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ee76282)) (leaf 0x1be2844f88f)) (.fork (leaf 0xbe13c2580f) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1548f8)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a6ad292)) (leaf 0x1622a452889)) (.fork (leaf 0xee15c29847) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x149e8c288)) (leaf 0x1822844e891)) (.fork (leaf 0xb615c29843) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61dc39833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1722d454839)) (.fork (leaf 0xce19431843) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x168eca592)) (leaf 0x1822c456831)) (.fork (leaf 0xf617c2e85b) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 43 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13be70280)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc698b3))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1da374688cd)) (.fork (leaf 0xfa1b43584d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xfa1742d855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14624c41803) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1488e0)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xee17c2c857) (leaf 0x5602c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635469853)) (.fork (leaf 0xea1942a835) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xda1a432845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1448d8)) (leaf 0x14227c4e821)) (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x63e)) (leaf 0x1822e45b899)) (.fork (leaf 0x10aa13) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13e2444788b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1656c3298)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1b21642b849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 39 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(finish h)⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x141e7c4f6)) (leaf 0x1be2fc4f897)) (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be344678c7)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x15687c)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc217c2d857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x15623c45883) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15e6b5568)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1aa3144a855)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4b817) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14ce92522)) (leaf 0x1c629451883)) (.fork (leaf 0xaa14c22815) (leaf 0x110a1f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14f86e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1b617c2d853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d61ec3786b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 41 5 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 44 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13ae6e280)) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0x19a14426845) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee65ca)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x15369f28e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x85))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea19431825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x145e84506)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c436851) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2b9)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2b84f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x14c8e8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xc21642b849) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 39 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 38 [40, 34, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 46 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 42 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x140e7a284)) (leaf 0x1be2844f81f)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1558fa)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x15d6b3294)) (leaf 0x1d22c454889)) (.fork (leaf 0xbe15c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14be9051e)) (leaf 0x1c22844e821)) (.fork (leaf 0xe615c29843) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619431823) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14e8ec)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x1b61742d84b) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021f43685d) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61b435863) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 41 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 44 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13d673282)) (leaf 0x14227c4b88f)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3346288d)) (.fork (leaf 0xe21b42682d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1538f6)) (leaf 0x1722d44a835)) (.fork (leaf 0xc21742a84d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6789f)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x157ea8290)) (leaf 0x15229c52889)) (.fork (leaf 0x1ae1642b847) (leaf 0x6a054))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x148e8a288)) (leaf 0x1c22844f891)) (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c821) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e23c4580f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14d86a)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a849) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 3 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 47 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 43 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x142e7e4fa)) (leaf 0x1be27c4781f)) (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8dd)) (.fork (leaf 0x15a2444688b) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x160eba296)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a859) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x18e31461883)) (.fork (leaf 0xee19c31827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3b47586b)) (.fork (leaf 0x111197) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1468dc)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439865) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31823) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea39462865)) (.fork (leaf 0x340580a012223846010) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1706d929e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf616c2984b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ba2744d895) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 41 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 50 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2658b8b2319550e1e5678ad304010e1664d86ab01860b2a1c1c47108de07ea1bfca5d19390df6230845d03f50dee232846303f50de621b843d03fd0dde8a39156851b0a347d04375851a3e7a1b7c28d1f390d7e1468f9a86bb0a347cc421b84363ada1acc21b1d690d5610d8eb286a3086c758434b84363aba114c2291d510d261148ea6867308a4752432584523a8a190c2291d41094e1298e8a8637094c744431984a63a1a18bc2531d090c461298e828613002c73d430584f23892181c2791c450bc613c8e2085cf09e470f42e5825a380a12ac2551be50b8e12a8df084af095c6f2427f84ae378a110cdd504fe08846e342cd84fe370a162cc9313f10ae664789e0856f323c44842b599261d92003cc8f19261cac00340cb9922032a056cc8d01590ace62d82b193ea2e62151ca9f16422ba214cc7f112f90a5e23581fa852b0ef4214429390ba217c65542919f663ed4147c9f7077e3272146cf9500023e5a145c22b193106de64881b5036d0a265b28b6703f90a1e46d8d3d11b10a0e6fd8dfd04b31e7c0558c9e81931edc0648c9a84a739fc1038e8084533a7474f81b5993206d444e8c9a84473a346768e8e843f3ae475d821d83de326210dceab04163ab209fce6b1cd2339471f41319ca604fa005c00b1cca394c10c800b044e09e473281311c2a389471b800b04f204b473281311cce392c7268e3f1c66388c1418e12843338a46708e2a8263394c7058cd51c19002e143813104f2389c1138e1904b2382412a8df9043a086c10f822304520864005915522a63622005c00b1b2d086610c8da4845308a46d74223844636f210fc21f1b99086e10d8ddc843b094c6f5413184f2089c096825504ae38ec71e8e2b1c4a385470b8e0d1c0a37cc6f28289044208746e28dc71b8236d40988db2851337546e88830850f09e4113812d1c9e394471f82811c6e389470b82839c0637ec6668dfc850338fc7148cdd1c5509fe13f8db1040636ca13fc21d1b6909e670d82091c39089e09682591c0d04b613c827f044e088410e8dd71bb237446e28dc71b8236d40968db284ff095c6f3427984aa37d212cc25904ae094c6f4425984aa37da12bcddf0006378212acded040a37ba129c21b044e376a10dc21f0436372a10fc223043e36ea111c229044636b2114c22904a6454c8a88d8684a7002c6ca42298432368a113c21b0442372210dc21f043636e210fc223043e36aa111c223044e45448a78d84844f002c6c9422384323682110c21b043a36da10dc21f043636a210fc21f0442453c8a68d828443002c6c8421f8432367a10ec21b1b4e087410f914b229235fa10fc00b1b19087610c8d9a8437086c10e914d2296360210ec00b1b1d086e6ce821999223662005cc8d1b1500260048d3b0015085e0048d390015084e0048d37001508460048d350015083e0048d2b001508360048d0f001500160028cbb000d082e0028cb9000d08260028cb7000d000e0028cb5000d00060008cb30005081e0008cb1000508160008caf0005080e0008cad000508066498c8f194d07fe6488c8d194907f66478c93194507ee6468c91194107e60058c8b001107de0058c89001107860058c87001107760058c850011073e63c800a839b31c400541cb98de002a0e4cc6d0015071e607800a838b303400541c39416001a0e0ca09000d06fe5038006837b281400341bb9406001a0d8ca01000d06964e18002831727040014187937e000a0c2c9bb0015060e4db800a830322c4003417f915e001a0bec8ad000d05ee455800682f322a40034177914e001a0b8c8a5000d05be451800682db2284003416b913e001a0b4c87b0005059e3e6800682cb1f2c00341618f92001a0afc7c7000d05763e2800682b71f0c00341598f82001a0aac7890005054e3c3800282a31e14001414f8f06000a0a6c7810005052e3be800682931dec00341438ef2001a0a0c777000d04f63b9800682771dc400341378ede001a099c739000504c63988002825b1cbc0014129800e1ca40024125800e1c9c0024123800e1c940024121800e1c8c002411f800e1c84002411d80061c6c000411b80061c64000411980061c5c000411580061c54000410980061c4c000410580061c4400041018df2002207ec6f1001103a6374800881cb1afc00440e38ca20022070c55f0011037e2ad800881bb0f3c00240db879a001206cc3cb0009035e1e3800481ab0e3c00040d3870e0002063c37f001102fe1be800881770dec00440b986f2002205ac377001102ce0e780048163073400240a383960012049c1c9000902460e38004811f0714002408d83860012045c1c1000902260df8004810f06f4002408581ca0012040c0e1000901fe06f800480fb0374002407b81b6001203cc0d9000901de06b800480eb034c002407381220002038c08d000101be043800080d70214000405f8102001202bc07f0009015603e800480a701ec002405180f20012027c0770009013603a8004808f01cc002403580e20012019c033000100c60188000805f00bc000402d805a0002015c02b000100a60028029000d009e0028027000d00960028025000d008e0028023000d00860028021000d007e002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7f445b8bcf180629141dd836b092903465228a2c803b2f9c280802b0062014c2578c990a6200f42528b0309320af40a380c9003200ec028803f005e007c006836106d6032c24a80d109aa00740dc81b70c6e08c40da847302c2155c0bc817d0ab6234a0dbcc9b193200f4028803f005e00ac0108203001e06dc62e82310c7e14ac44c847303022e6a2aec697074e122a2adc7fd100e2122295ca2b0006156c3ca878d193e08044ed852a8ab731741c78b99113614bc0fe45598a76155e1c68a2c8a0300ac0188053095e32642988051007600bc01c802d007e051c15e80c9007a008400f800f001a08d41dd86370c7e1404581898b0fae204c0af8be7131606d45818003145615242aa82008a030ca415f85010195155645d81768aa7315c4d58c8082ef235c0bb88d48a9327ac0df8547973635f45cf453f916e21fc46a453b82fa05e4469453991762f42299c7ff10122122276c4db0a823272273c7d30f150af615e84a5093214cc0a380c9003200f401c8051007e00bc015800309b6139c2a08c9d099e126c5868c9f091a345424742bd8a66051c064803d007200fc017802d000610545818423133e0cac19682bd09da105464c8b030846267c196836b133a26545f38b35092a12845168a6714ca29141d88bd289db3274276854f0fb22bb229ac17f02f6234a299cc9900a600c401584af0a6212e4015803100a632642578531019200e401f802f005a10545818423133e0cac19682bd005e00e4016803f007a2c0c2118415133e0cac1348c99065a0dac23180ae8a63327431e842e815f326c211899d132a080c00687d90812205c42a80ae8a5f28ac1f489d1193e14ae34b848a8a1b2c0c2408463084514060db80d10c9606e227fc7e515dd13e664c83bb09ea19245f380ce8833123468a848e82cb059420c44f5993218f41dd44eba19a176486744e1a22a1a6488b44d5947628b2269c2610ced12a68928213224d0f5e55389c713890336018801900a600ac0018039007e00f412c83d7019202b40668b0309363274216863d0c922f9c067449b884626744ca84b919322f9c1b58361094228ac5168a6703760ec45e98a45147e12521d8cc9b040600345b2828909061f4c0e488170f16213c60d849a839b05bc4a140cd807209640648019015a00f4029803f000600bc018802b005a080c0068b030902108c4ca899f133a118c195825b04d2326c4d787d90812205c4278855019a02bc64e842d0c7a3262066cbe7051228ac5168bd3037607141008899039102be59484a1039902b6016802b006200bc01c803f084a014c02880ad007200fc20a40ad89aa32741fe83ff085a0a3c5ff8b57046a06d45818b99084631742108c9a803313e41d8803904b20f5c27084eb0192007c0068c9906d60d8406580cd003202bc0568ccf09a6032459a8495007a2f9c01f84e709ea12a45158a2d148a2f4c64d80c9040600345b2828909061f4c3c583a71536126424844f9993a150426d44ed8a823272254cc9b193200f459a8be7019200e4028803f000600bc015820316122c3458984a909da326c0648203001a2d9414484830fa61e2c40c8c1b109e24f44a1849902de12441c6820113b628ba276cbcb17a622dc6018bf7046206d424c849109da353c3e9884503fa29144e88a2e89db20644218853148a072451789d1090513ae0158053006212e464e84af085e18f464c416b82d605b446944e189b600ac01783b100a213542a08c9c89b72c0c3ec8b2d15d9135625c84ce89a72c0c23844cf8776300c25a44b98dca2c0c23844b597ce033a258c915122607f2255c38f18450ec61d88c9d16061f64596854115d911de55284768953200c40688488763032401c8259007a00fc017802d0406003459a8b03082a1f642118817132a267c4ce846310aa0cac196825b04d2326c4d784090942073664d8c5d07620e3c4a18cab039a30aa250ca6917d628b224dc94302de080224ac8431a9e21120e4cc9b08e624f40e4848598b232aa241c90f121a07f2240c98b0fae20421ebc05300a200bc018802b07ae327466983fd07fe10b41478bff19320d9c11a81b516ae2e6462e80c5193511fe3ef881087af0f5c028802f005632641b3847b97ce0eec60180cf96ae2f4a00dc01b019d0f5e0298031005611ec1eb86e5160611c223dcc9d19a610b431e8c9887af00e412c803f005e00b458183d706ce326223cc2730651109658183d7884a262c1eb4477954607f211ac235193111ce64d89471ac224fa238c7d908db2ca45764463933e1146133832a8863059c0bc8200884f299c5348caa884b0cb44cf84239022353c4074421933e0f1a20ec5a71a2a16a220cc1bd0401105e52c8c9c882b262c1eb440b91a628b40be838c88132aa448787df0f15101664d890b0807317449e4401954e07f21ffcc9d07fa346421643fd886232721fdc36706650f564c588bb07a90fa64e68a2a87af2c0c3f2881087ab1d3c5f388d487a70f841ed81fa87a332640d9863705150f3e1038903110621f21e6cc4118490f2e44d81fc8793081c44188b710f90f1e12d8332878b0ccc683832c8787132c26381fe8783301c1ddc22f19310ede61d8bf318f50ec60048c0518ae32021d5cc35189e30aa1cac991133232aa1c9ca5b1ad2297a1c7cb5f16c207f21c6ca6b14ca08021c5c5650ced) (ReplayFast.packedGroup 6 0x32741fe83ff085a19241df8c5d16ae2e8c2c38201109e1f6440b45b18f52250a2adc89b0b1d143640387fd0ab6350c42644199606108c2868c9d07fa0ffc21683bf0c9231745ab8ba30b0e106410045af993210842868c9d06c213e2286cb030a1915261b881568a672b0c64f453197fa02b2286c7d9145a204c427838c8317062c51544e9993614d40c0898b133e2514488832a890b314c24244a98f1a102223ccbe708f2014401d802f005a00ac01c803f193200f4101850d09da12a4274836b0abd13a62a78c9d09322c0c2a18c99193613a44ca899f133a0cac13485990a622c0c6298c59084e28b2298c539036a05bc11889430c6e19143d7828917a513a664e84991a4e2c0c5158c991936108c29a816b0a760964239814d0b1e16541ab85970a62327451584991a4e314c62c853f145a07f421383e913a2085c63d8c9f0d3213a42444531928a120c1f489d1193e1a5c2748488895300b4017850d193212a41b5855e895311e4017802d007200fc01e850d0a9e13b464e84990a8a150c5818c9b095226544cf899d065609a4299852f109e1ea4422894301a2257c2a444a989da327458184230a9e126458185450a621f642544539993625144ad8549180214e22cfcc810a71166664d8c5d113224f44a287af0302163a2cbc85311be26f22cacc99046a33cc1dd458f98ba0e3c2accb9d1ad22e822a4cc810a73109c51645339936314c62c8427145913b63ec84ec8a630e34516452f871a28b2286c479193600e401f803b007a1f5c2768555082a269c2a787d7193a12642a284a916060e3451644ed8a9e15045818aec899f326c0b5853b128912be442887c895305640af88488937440410891028843262c4cf847b08411266581847088f734141954479807600f401c8051007e00bc015802d08f211ec64c84991932000c1b08405046a0f040da8b030aae057c5f38a2b0a921554100449986c2157a23dcc9d19320d8427c4479805a00bc01c8c99076200fc581842288c70d8423c4431a0aa133482b440ba19a433c5dc8bbb0401101664c81b306c208d21d8c98b06c210820dcc98b08c506de814903c82f342541079096829f44840db4145928e326a066ca2d14ca10c420540ad93e206945cf4019931628ac1f489d70f361e5405640079932006402980310056001c64e84a5085a19245ab8be717a5001e0038203000600ac0178039007e014401e803b193203340648145000e12e20a2c47b17ce05141b58361061e0bfc5818c9b145a126c0dc8d43147e2f4c144814f0f261e543c6884d193e0e3440381788373326c5f384950ab629145e982890f261e543c68c9f071a05e634b816b0556257423941538a6a05ac5cf40af82d612ba003c203000600b4015802f007200fc028803b1932001c1b5842502f232641b583c10abe02bc0a9417989f23272003c02b0062014c00c8c99000e05e40038031003200ac0298c99165212920bccbe716523274216864916ae2f4a0a9cbe716ae14e2057cc9906d613d41e08b031316155c0af882b104a105c4f889eb040202bc581855710561f5c45a81fd02a62bd2057cbe702ed02b60fe8201116a05da003c02d006200e401e80191606080c001802b005e00fc0288053193203242548495015e2f9c003803b007a02bc5f38039005600bc01f80510032326406484a9092a2c0c5168a49148a0ec42ad84ed099e0e340bc81b8800f32741fe83ff056a10b4324876716ae0a3c38e872d015a156c29c8405193614bc62e8ba30b0e106400340ad851e2d5c01e8be70072006458180c9007e000c0568361193614bc62e8ba30b0e001c42787d9102d10660af858a880b32641b08235057e0ca21d8c03d17ce00e4581803f145a299453384a10006108c0568995133a0d841d88bd2815f00e4001802d005600c4017803f00a2014c01e803b0032326406484a91606129420280af06c23262057cc9b015e2c0c4c58419090102be057855b09da14340da82310c7a18fc44c84988a1b00ec01e803f08e62f9c2ac4405819212545818c99084a08d41dd855b036a33cc31f8405057e0ca42ab815f17ce12ba24ccb03093213b60af87d9102502be58184230a1a267c1958269015d10665f3841889ab114c64f44cf82d613541c68a60895f28ac26a85490a8e14d410044a9805a00ac01780510192051411a81b5018a101664d840518ba0ca4488893c894b327431e842c89330e3410089eb14c1106664d890b18ba10144a1816b02c20e34516401997ce006215ec4a9225506de2549128803b106464f4019993200740298051005e00c4015801906d612bc0db84cf09d906de64c84b90a61051e5d48ba71955006664c854f003a0af40a380c9003200ec01e805300a200fc01780310056080c299855b093212bc25281b7097214c20dbc4db0a82327426781b7145a0e340b5817986c205e22a7cb350a9e32722c5c7d91025162662b8c4f1955161e0df81c31451157e1968d030651155e4c587d7102500765968203000600ac017803f00a200f401d8019057a2c0c00e84a50932051c2ab8be7193203245168a65036e08040dc836106d6156c0b581788aaf32742a084da8aab262c2aa417988e605e4205452f99362d5c62e8899127e06045d2452b96ae140662e8899173106e61dd8c0316ae2f4a0dbcbe7145a32643c682890a5e))) (q (ReplayFast.packedGroup 6 0x194687b8bff21f1193e0cd80b305591936802843f200d192e10284610b95191679f89531e81190682a8ad520ad18fe79f89591e8118c65818aea8c5f3dec1848f788c533d347a78f3f1e823ccc6858f2a8c4f401453690068c3f0324061861d927a326a307c00108aa16f2302cc9f078617ee64f84530a2a1242119c233193117e661d8c35195517de1d286970b4517ce0f1833d066117b631e81d90c1110be3a38a2a86cb22dc45e81fc86130d9464d89ae860709f413d81fa85cb078c1954281885e327213cc8bf118207f2129c2030e7508a65ef8a32844f326c44c894d1281088e54a8a9103f9086e26484c5195104c6802844f200d04b65768d6d15d1002e11185ed043608a412a8e9b04a60c0c172800b025a089c13c8e7b1cd239f47148281026238ac73587fb1bf904c67018e17026238ac7358e0d103904c67128e131c4638e472581311cc10b961728e33061204fc7234303861204fc1818e4b1cc6002c73e45ed843e3b12111ced91dae17b476382228bdb095474b834906b20c6e10f8ec284ab0c6c2f682f11cc609541818e4c8bdb39e41788e5d1ca639dc7358ce71cd10bc612a8e491c8e0a0412bc2211c5d095611082e51c69088617885ed0be6095412b85eb044117ce1418e008bdb173470845eb8bd6373c3b08dd08bd7327464c8dd100da373a2f2cf87041a3e222f0cfc1000a3f0a2efd0890a9e422a2edd0ed17d243ba2ecd137042e44e2182d13f00124502181c2e51c720c142e682271c290b9618185d905060b922ecc5cd1c2517560538aff193d174e24185d1819e308a2e6ce0b019238322e5c0a10129172664f8455073212422e3cb0315d508be5818745145508ae6158c2d154e120a044cc990456022411745c58e9e2c0c51545c3841207fa2d6c56d073a16b22e0cb030e9e28aa2dfcc3f11f230aa2dec3b307de0e422ddca930a7516e64a7894d07190f8e00083e307360e422dac7d50e861cea2d9c7d30faa07f22d7cc9b0f5221140b389428357326c35881ab0597326c165859f817a07fa0d5cc9b035611e22cccc231ade30aa14bc467052d0b5616a8c9a8b2b01d403b82a88b0f316c5ab8c228b032d3c5a881fc8a93211c0ad854790a2080229fc25d04be07ea29dcc3d168e30b229cc60d0c2e32a2298cccf055914be16d8197055d144612f80948a1b18542b685a289f717542eb81fe89f303cc07b81fa89db160c2c081fa89c3183c30c8ca889a73274219854e899f29ec5428200896b327c4ee8afb152630f4250415b908e056c42144a19576327a242c6850ad619da23cc2db05a50b2e16582d10116109616e81fe883343345d790ce882f0aa466482ac880b1aac269440391d22394655440191ce23b465540d799323274252863d09ea10a411580d7029b02240ff40cf95521002029caa715d500c688e86b5223d00ae0c58aea800f00ac0188053029a001c5f38c99007a32742168649019d0ffe3ec8af4800f32640a6800700a600c401584b909490f063ef83bf95522baa1b5d115222e13846218c9e839b256c4aa8caa83930e3410089c7146105f631a8404829b053400384fb093105362768c9c80a32744027c697091100fe6788230807b2ff425a403b96b62d640fe4039885a3272017cef51e1500b679f82e11e81001e5f380068033214c42a8588800f326423c8007007600f4027805300a200fc01c8003005e00c4015802d04060efc00c8c9b07fe014401d802f009e00b40158039007e001c10180310006014c01e8479077e006464d8c9903920dac0a68d4908321654267898b132a267c4ce87fd100e0cac1b4836706ae24445948b031932326c20c8403093205f44238c9f01a2114c2cf850f0a72084c2888517036a32a43188230839300fc01e802d006200e423c8b031456014401d802f009e00ac00382030006014c1df8019193632642128423090226bc4ca899f133a0cac1b489110b3207243d783c108061f6440b881f0a7206d444a823103fa190c3228187082d0726101802d005600c40178003007200fc0288053009e00f401d800708f20efc00c8c9b16061204211899f065624444ce8995084a26bc51684a114ce12140e681c887ff32741fe83ff085a1924147852a899f326c64c8b03099e14ec58183570b2e100c10b87d918f6304c27444cf899e120c0c58b290fb22bd2274cb2915e9106664d889918ba13a42c7436b9936326427c816b0a761064239836b0b2913e64c5899f065a0d9c4d7850c8833326c62e88990a7614d44a0890f0b1d10161de843482fb326c1f481fd10fe22544a2817d116e2362201cc5318b2109c51643c1904220cc40b40af993622642014019993210842a4840502d614d420c8421080a14d40b58b03084628ac2988019029a14fc0fe40199606326421084230032327c5948499080a0f0409180ae87831254229836b046a13e41e08417051e27d425b82c10aaa0ca220ccc9d07fa10b4324828f0a8d006600c83610abd02be06880ae877f3264016802b08f200c401c803d1606014c028803f000600bc2d78c9b0832262c4cf832b065a24441b389af0b660efc28681590a5d0efe64e83fd07fe10b432483bf18ba2d5c5d18587040205842d845b3805a00ac018802f000600e401f805100a600f423c85af1936326458185b3007200fc01e8b030a5e213c3ec88168b67) (q (ReplayFast.packedGroup 6 0x10407c81d70cf51de664f8689014212223bbc9a719351dd61ce83908ee708e411e83c28ee306b42b0476f847208f40ff476d815212223b5c1070a8a143a3b4c5750ecb1a1433b45118186027428847638fd20bc23acc3f707f207ea3a0c0a9193d1cf65a98b5503f90ede8319065086241248159034842f2c0410b8999076d173686885cc8e7742bc85f435fa14a42041af4739a0b641b239bd03120891cd6805902085230a447fa47339fbe3fd22f2cfdf1ff517862f285e08e033d147ac46ff9e8a3d7a1a5c34b1e5d1bf678c8f2e8df73c6479a432186423c2a032c0651dcd1be67668ee68c5f0194770435d9d9a3b82192c2e30e024032171c2910c5e3fda148c29105c60c941ae8faa85230a447f042e38df20b8c37f8f708df31bdc37e8f5a8def1bd437d8f468deb0d2c37c8f3086970d2c37b8f1a86970c8437a8f0c8643087c1a58ef6843f01941908ee280cb0c4410f8ece806f003c006820300ca0f4c01b4597932a08342cb4095840a03cc04f82710129156e08c81090ab512a610287a709511c3663b89fa8bb731dc47845d998ee2a2224dcc7511250886110870c8507088472c82830bb639c2188c2210622176472d436b89360daa384c49b0e111c1638287088e63432486e472fa196436a396d0c921b51cae85590ba8e5342ac85c4727a0f20dd2392d05120d11c8e82890668e4340a481f471fa002405a38ed003202d1c6e80190188e330d547f5428d9eca0a3238bcf6705191c5679e8f508e273cf47a947119e263c92005c00b1e051c3e0058f008e1b396418842218e1a0884718470d9c5a3912182d12f06090d668968304869344bc899431ba25a44ca078c0f11dd50b360788ee8801703c40058eec84ab0b3476840f18e1a0c6c1ac834901e2095474c470d859a3b52385c2cd1da50c168988304857b448c15e436ba2260daa384d11106d51976887865c8e0f443432e449ba1d6126a382d0e9093517ae87385ea8e0743942f545cda1c617322efd0e10b990dd6843837486df42141b74179a10605e42ef908e82f305e484d47019fe618be1488fdc86ab3ec41aa43519f5e0d4219ccfad067117867d4832485230d7431785e11f4e0a447db45e18bc23f12317cfcf1fa10a367bb828c862f3dd418b42e79ee60b9a2f2cf6f05c50d7637f835d0bca3db43178f7c8bcb17947c546ff9eae1bf67a186fb9e5a1be678b86f79e121bd6779834b9dbe0c8610f8eca862339bc141421f8bb6087c1a583211d2239b4188421f843e3af22edce570bb338b4720427f9b8209fa1bbcdbf04fd0c161bb83050bb244f2182c30522890dde1bb85db0bb244ea2edc3052285126e24d90ff0bb643d224dc49b221117ae2f590fd0bb643ca2f5c49b220d17362e690fb0bb643c22e6c49b22090dd61ba85df21250dd60bc909e86df0dbc2ef909086df05e484e435f86be177c846435f82f242621aac35506be0a447df435f8bc23f321aacfcf1fb10d461a8835505223ef21aac5e11f950d467e78fd686730ce41a882911f750d462f08fc886733f3c7ea4325864a0ce41488fb8867317847e343259f9e3f4a146c28d064a18bc7c243258bca3e4a18bc375062e18bc7c143178bca3e42173c36f05ce18bc7c042e78bca3e3a171c35f05c618bc7bf42e38bca3e32166c2cd06aa03c474a8338859b087c760428385060d4419283171d250a0e10f8ebe84ff0b9c2e6828305c609fc16685ea819b059c06645b586ca07f43ae85b48313081c0f481ad03111bce19e819d05591bc600089f113891bbe10b8c7a8ddb081404e80948b7b00042de4531840e15a40c981888a5f0b6c0cb85310a5d1bae10185b4895f081c25746e9840a030c04a4511840a144223ccc9b034e11e2373c20703ce06bc0c443d780020f5a273c20509cd102610284088aa700242a942a387ce0f7c1518c9c878f0cfc1e346d5897a346c25f45cb81fe0814060845904ca172a364c8131a8e2062362caeb1aa62bca361c32b19f20cba28dc51b042e185c36686f281cf082407346c1928a326a35fc94119351af64a18c9a8d7724fc64d46b9841a26f2244c489193d1ade00089c48423084460846b3842631ca356ca5919391aa610b86f28d4b08243e840cb8192032a1c8c00107211a2e001877e87270e4c64e468194c232722b0c2070311121e2438c9e8917122c64f448d891a327a248c491193d083e1078560891f123c64f467f841622ca33ec205012919ee1018036846308c464c43d9800a0f620e8c20b03a108b61168c988107000c0414671840e21f2167c2cf19350b461688c9a870308341c042d385a6326a215c42b1939196e10b8c7a886710cc64e44298852327218cc00919010bc6102878a84af002437d40f1863203c47398e691cd6215a10cce290fea38aa078c65b05e2394c10c82f11ca6196c07882571c8a38b417385cd05060b8c13f85eb059a36fc65f8dc0843338fc721821904ad03c671480f11c5519be25e83c309921314124824d195119ae57f87e515d519a61f783f503f5199662e890b0b31155e3a785568cc7114c1e184928cbf15bc0fd442d80121b6c37d4057993a10a421683ad00ae07fa2f5c5eb1ba50bc61788e5c86d70dac88d465d86d6446232dc2f11cbd0a0e1418dfe8b9b1734707465997ea2f42325c10b04ca192a32ac2ab19de0aba329c9dd1585) (ReplayFast.packedGroup 6 0xaaa036c06d0ec232724a8c6130bed22b61d085a0895731742554487993e22b42434901993e02a44a88697115b34942444823993e115c3448488816b02ec05a83ba8e4f082c1004719993e3104456470b874e1ada328c9010e4d0d7e411890106bd173632885cc8bbf19442ef4179920205e21bbc3770e15178641085e08673208419c435190420d42166c8210e3109fe1bb82cc84ab0ddc12a406584fe0ddc03240f186ee03c2171c377104209fc171429184fe0ddc410829086970ddc13f834a8deb0ddc13f86f4864b09fc1bb8821064a4082317c27f06ee18ba37bc27f06ee1bdc7ac421f86ee09fc10f431186ee09fc188413f86ee09fc09f471180161c42382c6510e090dae328836a8e13194438445eb8ca217aa381c6510e051cae411872a8e53208c394436f92020dba1bac90120f60dd24b7c823214d25b641190a892d72c4c32d43a793be0e9c64f49698fd62aa4574496783ce07ac0fd4965993e0e9428a84530911257e1988ce3066507ce0f981f503f525660168f4c841f083c654495793e220c24aaca99153607f243fcc5d187a21fa268c4d101ba07fa46ec8dd1aaa235a4a9c22d19f608d226ccf3f05f23d02268c4d109b232a24a8cc9f01521a5c243494d9216317c611494b867e1b0a4a3ce6b10ae39a22d8cc9f205a10c42d849458f0a2d1c2ac473d8e7a07f44e98b84928707b44a0c361066124fe4cb88d4864309fc1bb8edd064124f65a68c2c927710e421d8ca892732c8457a43af86f20ebc219475795f62baa39fc7570e7e094a49bcc9906c206cc11948778d2e21da13ac8f911fe326c13a893386c20cca497c64d1ff23f6c7f1492d9dde239a495d00f202219347ed873291fb0af4383814f11f91aee35d8d5b0c3924a65f38802924f253c491c7a90d7d247e3718598923703ec19f86e30d8524662a78b290851245e31e864911ef2f7c5e9470f851e134a005c3770e1e245c76d891111ee002a48bc2cd001524461208ec6904742845ae90a286ef3a340cf8e8e84ff09fc3a98376904320844118c9e920341fc58a907c91fb44d418248f784aa03c2478c7eb0f5e0bc20ddc747085e06ec51648ed98ba2d5c61548e983c618d631a860880b7307c60e8b98800f016c003867a91cb14842948ca88b5f07b40f78bca8a6f14dc28743cb99361ea42d7861d0eba0f2a470cb050a321b1246fc8650f7e07fa46ccc5d16ae30ba469c9c713ce1ada468c06716523272467c5190a1d0f263f587ef03f900ee0fe803b11360f22465cb4d185d2316020867a826f212409b8842918721443a587d31167351440948b190a6215465548af909e1ea442648ad993e277c3ce84a0915732745ab8bfd18ba27ac5d181c30d011526100875b0a9122a642787a91091016600380590cf5229e31b86088303326c5ab8c5d17fa22640c08ba089cf1ebc27348a5932e1d3c21148a393ea2e92450c1ed113f0d9c2af489d97d228b2449c74f17ce0d940bb488f873a223a448ca2d037628aa447c3b5072122363ad84949113011433d44958f6a1252345c4030d15025e05b80968cf31a7433c8676910f0d0c0f1832c91030e3410089d9146521f643e8c9a90ff2d1c613487d98ba1f0a43dc44503fd20261b088088303060436044eba1ae436427590bd218121e64e486b690ef02a44224875a182434a127ceef049e3bc2439cf3f12ba3d02310c62110e31a4435445b1a06a0a0e824905e8443326c1c685b90b6104fe110813f050521be104838c90db3f8c7fc486b9dde238c7784865993e0294265801c84833bbc1208ef090bf2584100485d86360d6242dcf151e39216614784c0908b067415348418d0e19da41fc365103d20ee5b2883090733cfc4b08f40906f06742d4416f8d7a05bc30e483397ce2f2a418c9cd0d6d20b61f983ed03f520a6137827103f52096131826503f5208e7d183a71f4920867d189df1f49207e43f8670903b32742a783930eb5206e4a5881a8f87326c4a687c290372544655480da09a418a04bc0970cf9202e1b3880983da0ca2403c0670ef520165ed8be51955200e1b28bca8d4b253c352480186d232a23ffcf1d1e651ff65f38a2c8ff72f9c5168d63145d08a61c6820113b208a23fcc32919ee0cba3a6c74d145a052c46b47f7909a352c42347e197be1f764ee81419456050451947d38e96214440b47d18c2a17b23e7c74f17e228aa3d8c7b105e11f3631586088f972c343a787c98f3a265c40843c586760d5c1e247898f12326a3e3caf9160e051a3e2c9d50de10b3e1678cf105a11f0e44c86c08183032406088428f832f645e947838d0a1e0a3dfcc9f0746131c24847bd922a1edc3d684b08f771d14129454599360b6c0d382d283bf077c0fd405180a2327a077c54501de143a3dcc36106691ede45c88b503f91eb63a382528a2315a42b381fa81eb11ac07a85108f4f06440e9856082cf326c16e80bd059d05760ae816710911e8e45a84ae8f431e6c42788148f3f08041c689eb0d011e5e5a48b4b03f91e464e786b68f1b26143c5c8bb12f91e263d4894f028b05146ab86bc8eff2d243bf46998d321a1461447878d561ad46114249848609241e1478597562eb410042d399360b4c66b82d4807f326401f83ba8f071a64612478191762f845ea477f93a61bc232fc56d0cbd0d6e1ad837319511df61cc83908ef7)))) (q (q (ReplayFast.packedGroup 6 0x45e597849482270ab466782ae82232a4c4014103814e07fa055c1071141006e4858269121e243486f85fd0bfe17d43008c9901561fd400d8b0315d902ae2af832b12960da41ab899f06820cf43ec89d50206044408a82030e8616d464e8113193e24ec34784c9015615bc4bf411391262c0c5f389d70376151a088c7d9121a033c31841038fb2243c4868111022a080c45e85b502061eb2088c0cf0c61040e03689f68197091412683c28037243447c826919321fd45688a01193e1f9c06790df0bfa17fc2f785f50c02153c5948add193a006c0128be7117a1d1c2178a2d0f5a0e9c036882713ee035c39c844905fa0da41ab811704361a54048847d0d51006e3fa890d165232643f380cf21be17fc2fa8ad702061fd456a890d15a2280464f890b04d232643f380cf16522b744e383c30406437c2fe86010036029c64f8be70aba10ba00dcc9f07862ca464e854f0fea07fc1d680db0886110425f84c1159a0b2403880cb0036044c08889fd015214a41b483570e512b5e4fb806d15ad045e5668ae104b2045c40b4ae1993e122c34a872895af22f43d649c7993a326486f85ff0bea007c4e3844f17ce1d1c5164ad5953e2c945744ad18fea2b443184ad386ca1baa568c7f5121e243486f85fd0bfe17bc2fa86011526033c5538203117a16d45644acf9e7e0bd47a04ac9993a327c64c87ad00da27dc21d8413081e2b2404482fd158f0da41ab8acd158e086a566cc9f091e333c2484ac9887a327c1e18379014e123a563c6950d511b562a78b2507861b52081c90b21be17f464c88a101fe040c32f4ac58656337c1984803987a24ca38acbe110051c4e38a87131e7e3d0479b8f2b1a163ca2561c45b08a62ba2560cafb15262bd20afc81302be20424b6c33f04ce0cd2499cc251ac230b2410c1ed12651b9e0ca86e68e57401454190068e53327c10d8ca90d1e122a328c6510e550dd61ba872a86730dd439442e785ce0ce213fc27f1df903c60788efe8e5725b4395435592da42da0bcc17920b641ca1a8c35110420d547f64abf86a23fa24b7c3511fcd05e60bc896e86df41dc1b74a6f821629ba324c64919311cf661e873c8f3f1e7c64e40d7936a035a4e5c9e71395160608d858093df2d9438549a184d225da493c66903f6197c4f741a58dca0cfc07d81ed0f7102b60d289f1015a355c5d1488f8a82153c55c445d87da1174447476d993e1a5c3b6481d924e326a3e2c541103903ae5a487c480a32734028403b823a00ea031c06301d5254e55389a091f715b422a839d0b791ba64a98c988c4309c4085846b0dd10f8e29186208773159c23383b907c522d647d8883116a19c23bfca910efd0ae61d382b8925b24b477846f986ee1be255ec4530a820ef425f4abb8f66102255ccaff0fb22bba35dc6bb19352ad662d8c2c955f2f9c4484aad988230a2550cc5f18512a762bc857b03f521fe241887e952b019c2144a898e9628c2542c4ed07212a063a4820094fb41d41b74a7b83d629e6033867a94ef0d0419b8ca894eb2f9c539c74f145529c65a68c3d185929be08681fa94d32244100491f96ae247a16acc9b06c206b416a4a67867e0aaa531c03b03f929862b9857503f523d6085867c8077046408488f5007528ee07f810303f523164ee87ce83af194439440eb81d6075c4624a39947228ec6544a5f80da326252ecaff193d296e57f8aee94b301d403b82aa94af2d145fe878094ab417c529c96f20e205e2528ceef08023bc2527ceef04a23bc2167c2cf1935020603f8085055501ee03d80810555291640a8d3d102d290e4d3897c94832ca45744a3d9892196a51dd0050e72401a4e5c79713961ada2c0c58113a61ada51cd007200a112451bc6271939289e8028d23200d1136224844d19511ce6536844d19390d7e39c835e944b2a5c22b8c9e9447106486090ad2161270e64c81ed138528865948842943f2ca457f8af49437258c57442b197fa0ac250cc74f133e235250bc2a700fa0ab249fc74f127d262608587588fcf1f9c4c44a0d847a0852505caf31aa22ba2504c2890d6d109616d8424940f117c502c6890ced280e07d894a92c72a7455081fc8c7f3cfc7a0863f12c632aa314cf4f0c523ca47994a0195261d5a4ffc4570d5612124fec33119b60ca24fdc785174127e654f8b2515d127de64e82811a2e00e24f7c3b308aa1dd24f4c99713ad279662d853a86c7326c1b182df0d42031416849e1820619ea4efca930ead276e0fd84f90cf521ce43988390401275e581874f1025275654989d195fe2baa4e3cc9d0a9e134c01c83ad00c207fa4e2c96d2169270e31e828a8e832bec3a089ba93830e7c0ff49bf9a2212324decc9f074626e24ddcb0515f6123225dc4bd1a2e12ea4dccc9f0922332c245485993e62162293c069094902ae64f85271a222044055848a936f2c1457549b5993a3264030863d0072017c27a49b39216317461749b1832a0a9a4d7cc9f13a630f429949a993e61ada4d0cb530f2126660c8834d054d264e3f2898996062baa4c2cbe717a9260e5f38a2a93032c1457d8488882b1d3c20a497f993e123424880a1073207ea4bdcc9d0c4e403a0e0c9dd17be28cc3f081c1040125de62e8c22910f1b9407d88868f9b182c3e6497588a603ec2a088ce8a8f213c2a34973908e3524425476196062bb2048c2a70122) (q (ReplayFast.packedGroup 6 0x7f44b186b6970b06540c44311862208625bdcafb04461b125bcc96f1ff920de30a883696ef09641534b7383f6030c25b48418ad61b7c234884096df0de4177893a86230c444a34b6d8f6a2b2a5b1ca6f0a822c625adc1ed0a552d5624184b1163e326a5a9cb9f1ad62e8256cc33d04ce0b92393cc9f074a240226bc4d715b21c9a3ddc7e30f752d3e1738f491eb92d0e22a81fa9683028c0ff4b3f94a642c259ec3c914812ce659c8c22967716c452949b784b6257a173c9b705cd17864db85e0862f26dc18b4717936e1c5a146c9b705190b8e4db82e2852326dc1484325936e0c9259ccd5d18592cde61888b0943f1f6450f4b35993e07fc1e1839f091d2cce3ec8b0315e91c9e39381fe88e32c142384b2d8a4a327a593cb5716472ff45e94b1f86c20ca2525cb030782292c5754a978dc22b5a22dc45b152e327a2e7c1b30b9d2c7652f828a80f3130403c84b696331454229850e962f0cf42954b0f819e081c4934b09961a1d3c40843cd95260f32580c19d067a209405082a695fb2a7c6114af18fae261c4be45a98336175c2d4485b9e9a18a4322885a95cb1a1c353846904ce19da570c697054d2b7e34d8c3f054d2b765498c9e95af250c66d880891d73bbc4758ef08d071a0c3544ad5a00a401c098887a95a700141004ad185b60ab2564c2ad0552267c12c8810958f024c2d542df948a204c12c899f01210b6616f82d919510f3e0da83ce95032bec3624903920624140fe4a69a00a133c8034a5d993a190c034842894971f8c1444a25942e193c0ff4671913619c2500c8f911b127463f78ad493931ce461149c78d361a1461547a199320d840f683d085930b2469e87a090cf2d34088486190c2219c20549b79ed6267c7b440f181e23b74772497fa03a406c22d8a97193d1926324893597fa32720a1c143040105a634d8c3d091905560aa816903f922be53684451939195e34d8657185522865178d3f1465224e28c89b68eef0c2419a855f04b61dda401c50f0a3a144c65447ed968e24ca3f4c7e90fda07f211fc23f047632a23dcc1ff084a029c03d808114b2039a3c5cbd31ab22f223b3c6e503da0cd23a8c30314c2158223dc0fb068611ec196472984462742320c457144a274464f463198c60c622ffc33d0beb209419545ef939a088c35b45718fea033c574452b84b61ee227bc30906c21af224dc9a70fae1e2a24ac279134e0ade3eb897c8277417c830864120821cda06ac33f09f20caa00dc7d9092a04ec4f8828f0036035486f85ff0bea15bc64e82b508520adc0338c98856f1ce40fd829708b2297436242b58e72153c6938a0a837f019c48c413b8276006c39c86308277006c39c90df0ae2125435b83a7027619cc4858d610bde06fc2b190de837f06fc15b88990a562e745df8bc5175a05fc5dd817b12660ad414342b7a1be17f464c80ab04d2035415b90df0c0217f42bd85470ade29bc2af832b0612267c45786c915010ade2298c9e856b1a6c0ce85a0837f27242298c9e8277242c86f85fd0e5204ec4508c988277437c2b190df0c02242c13485fd0e520cac4cf88f90abe0c242b8801b0e7219cc499849509ee1adc52f88930af6200c08a8d61121a17fc09d90df0ae22ddc5b78b7d0e9e2e8c5e288d4827715bc09d87510cf60a5a09dc13b17322e8c2958935037e151c4248adf102504ee52f90df177e2f145fe88d711aa05dc09d819f056a0adc24d87668e53437c00d889301aa15bc53744f7851e297c449801b21be17fc2fa84f70852224c00d873914962bd4229872891273584485849521be180413485fd003615c408a867304561a6c39c8aeb15fe224c195833f0bea17fc4cf8aeb160a2ba452f882712320a3c35b83a70e9e121c12c881891271ce43f3480380361ce4485826921be17f4300833d06561f9c86f86010bfa242c134833d00360cac06a856f14dd1d7e05482a68e73116c5498c9e892b006c39c8a9309291ce686f84830406006c2b7865f052e1164362872995fe327a24ac45b193d11f608a8ad2830f151c4b941538ebe1d74214406d8ebe1d7401c401ba1be006c036810b021a197a036d0df0c0217f44858269003615ec03685ff0bea1ca448590df0c0209a42fe832b067a267c2af8309003615ec036890d0bfe17d408a847d019e1f6424a81870a1e2c1457a8b2909a60a3c0a985151076327a394c4830e86080c4878365121a1f542da89f70ebe094a0a9d0df0ae22f9c0a9457b867e03ec195406d803601b408690df0216197a036c90b21be18042fe855f061201b423e8483003617fc3ec8495030e143c5f390df0ae218042fe806d0906242c134832b133e0cf448680cf092a104c0a94579939e1f3a2aec9550b01061e2a785411152327445589f117fa14ac2a441538fb217043a788d313ae061c2a38153178a05da24ac56321bd11f600d890b21be17f408388a1193101b63f18c991216437c2fe82690036280c3a288bd04a62f9c2b88bd500da080c08a890f121a17fc2f785f50c0216d464e854108520ecc5fa8bfb08fa2a4c5608b1b104e1b244cf8995133a0cac6558a6f1866160c499447d993a150445e847d1592104c287447d993e280c5818be70e8a045411781bb145a0e9c39c847d133e0cf4449854713ad11f6195895f09e62b1a221c15f14d10b263cd884f102d0abe2bc857b14dd) (ReplayFast.packedGroup 6 0x28265b782ed1275064619e86e3032232da3a8c01700261d424e5c015001a2c022aec115023a15722f7c11d0bdd126e4c5849a8e53045408d8a088e2f041439446e7822a046c4e543518ad2098c37343498e2e0d42146c28d06a10b3614682cc806300c41a4431b80620c6a388cc270e21310e613903a97db309c81c427f84fe3112078c0f118890c5e7b1831697673bec62146b598ce1ad464d4b6387ba2d8a0d8c1b119392d561348b54969731a464f4b179526287a588cbfd19112b961308bec8acb1594572447d820a11f2483c4cb0d62114c2a080bd077a130a2c0c1150b0120ee2b181d90c2a229a0d2c25b034909de2ba827688bb159c22e47a3953220ea162c9071696226c3d14155851e0b1209dc13b0b6104ce099815487532ecc867439187520e4251ecb1114791bde0ea8b168bc31bdc2f04cad814e039a5a9ccad21991bfe7a486fe936f0cf44db41378f6a31944548849026e1e145a98ba3113227b42a34cd38fbe1f8c0fe4c599642282a623cb25190d2f8e03b82a4908b1a1c422402f805e1bea579cafb15e5217661c8c2c87ff2c941ff45df938a42c486290c121ae434c38185df10b9266e57f87d918b10a0e141836e8d031a041bf40e9a022311a072c0e901ca32a247bcbe3133625aa2d9c5470b66205a32ecb4d11ed053e018865d0692053c182472982321ca2668c5ab19d61692667c367066930060e98c00906320c413c4ccd8f121f0c1004ccb8dc631046124cc99a92089a4f5c8b11029170e86690cf081617a42f385c2836327ac0d88ba2998b267c1954cc3975627ac5d1427783a609da660c5e70b5532fe1aa90c4997b1d6c4b94bb1976222c2513c99f12bd25ee6238a2712f52b963718ae48aff3fe465941c395f62baa0d8c1c3036115f6133857f0afa32da65dcf61062d198e053866289af137426b4cb99df2310a5b9c29716e532de537832a996b02f416b4cb3a01e311a658c7f513bd32be62e84830b3109b6135826d03f51ca63ef872887b310dc1ec4cad991a433a653c2a919d20aaa652c02f1e3d328e01786fc9943114c2cfc3c30b3d1cae80290070e5629fc6554bbd91322eec2ac484d8f522132390cbbd0e41192e061864a95b73f947fc44d795b6135a64bd00f188e40d2222d005088a401a495c92b188d31a661e8c68992b318c00288728b3f130425e83ad0b3d0b9e7ae82e6869738fc72989470695324e00c88b1186630b2648c3b30721323e5a288f6991b179c2f481fe913f041c44f4c8b8e9628b24bfcb4517fa23da09dd037209204ec4bf905e8fd31fa40fe875d04a532265ab88bb130909de13b8c008e6b1cd40fd468398822802296c3530a5a1a0a643cafb15e90a4614882e30e4232163268fda8a3b14743544c838e661c82640c9cd135131fe07d87f5148131f6144859898f715141654c79989e30b24d0c26704b6268464d49e7832a15823a4c74910a21b2243cc9e710f116d65498c990b69048e09181fc8b6b18f450f8c9c8937242c24d4123840616d2090c123024131de3a78be702ed31d6083880a98e70d5c19b833098e3151c364464188d219023c0cb450f010486090854898df09a4485833d065523f62f588fc98db04344124c6b84b6250a42ec36b0cba2172598cbdf17a90646135819092573fc464e8fe51ff224aa18ccb31063125f6545897c824304840928c548a9322a42a44123823e048c62a44e78f2a139a634c9dd094114ee35a86ab0a7506c60d8837e909b04940918547109a350c4544c639e7e0be47a04c59964a2bd262ac785174615644f58899040106460c8856098a731941584c4d91321562625c209040116f614b85bc9827304c1004c4985221c825d9cbb3176e32aa5ffc7e30e8a2042340c7c304410dfe64e837f1a861a02196c357065925fe218902a90bb00c40a7885c8e6b0e0c2de47078e0e053a190ca8b164a2ae210ccbff04320c82390c97f0e691c464bf8720836f25fc0db406584320192148c21917fe0a421a5c21917fe0d2a37ac21917fe1bd2317c2190c5d1bde10c8bff0ded087e10c821e827f086409f402f97fe00ba15ecbff0e21002e5ff800b1e263c9a018c0310579053e018814e988f25fc8124c4597fe3c42621cbff1e1d309e4bf902691eb02dc04c88f4983b1a6c3438c24983709e45ea4c13993a27ac3cf8d4306fd064e0c985609823067434385a28347068c2b0497d95fe1f9449c43258fca25f2171cbff12fe086417187350c520c9247ec0310e1223f2607c02d1e5130366048ade98170f0c64f4c09987a02a464f4c0796522bb237fc6ff05cd30165ab86649807065457048f397be2d345e5478d934e23cc3c6454b8a96095a556ca93155920660ce8ae08c533fbc5138ff0806300c488e8c67223d00c60188c9a8a4f3ce431442498a4e3272065c2490196086a3c1c6850d361e0c6be8c28902b205469f881885f30be417a81fe83b7076c64c4c0183261dc25ffcf0504d23c1a4accc9b1e563cdc4ac45a78b5633bc2d34bf9884a19525fbc5750ae629ba5f6c6ab10812f3e3718c2c979327148624bc18786122a5dfc8b1083f26544eb41e58a4a107a0efc1e503bd2ef639987018e02178204ac0c308b202525d7c34507c518ae315821a883f012420f4ba98e6e0d7a5c8c4bf19ae13025c7c56b0d0e20da393c5250e4d2e2e3728ad6970f))) (q (ReplayFast.packedGroup 6 0x99c3af417f84ce1a24048417b82fe05ec1434d39939e26a2478c90f11e1230e58188c29a6f23e462e8c2a829f1cec2f5814e9a6b096405484149a67069c11980a305a50b5e16d82d69a630e9c5664d2d80c212924e0ca93193e0e8c559414d80be05322eaca93157111065828c9f078626fc24885d513810b6622082d89a570e3c0fe80cf0de12566549866a80fb01f44ac4d299932076431e867e9a3b34742154d2793ba34965ef8a2a9a472f34690cd7b1795346e1cc83d3192134660ea8c9880eb01fc03a84bc9a2307ec1e98d0f92ce29e206fc48d01be039a4dfcc9f137e122a4accc9f010a26fc686485b9e3a256479c885a8d5b327459089f50d593436042807d0915342e0fe83c90f59124e1d2849299f71a3467d4d0795263092680cbe11795178679585e087530ea486648378ac613ec41b4cef8cbe3432675cc9d085634841fe479193e21e42649c0cf1849093e050867c848f3bbc7788c99049e091a4bbc90b12ed31c64858c22988b116c22986c4837706ec1004c1d833e0f5260aca9f0b0d0ffe5818a9f07fd2bf662d8afc95671ce426389b895070f0c4dc487186ca2f52407c26512951bbe134894a8cff08f4030803e8ccb29bc4148b1e8c47188c43845d78da21b746544285853a0a1456241438b0207f2069c0d307e21f944ef40d38286034c5498d0e8b1b2c343a7880e882f066c2eb85a481a7034c54987f10385034e0a180d31506262c3f8874f0d922c343778a931565034e45d8a830286034c5ae859913161fc43a786c90ade15b45848a93185230e400c8beb183a07b412c866519361b9412d8c450c4229bc1ea858d0cbe067c0028007084a105a0e3c545026233aa069c1c715061fc44c5874f161a1b243778143038e034c3f88a831a16326c5c2898b16121d3c364867f15651bbe60a8d7d131622ec5f386ef17aa2fd400c4ab391762d5c5f3885d185a2f546198bf517f622c233fc8e304b2244c4aa82030c4207ea0e3c1430c7a1fc4541898b16ae16646858c9b01a6238c584874f161a2f9c364867f00322a4c6148ab311762e1468386e5188a184c46b81c714512fce3ca8b089507050c68581a519350d4e53f8a82860b18443668353060921ee227887a8ecf06540fd41438ece262c3f281ed11762bfc2b5863d0dc21f443048be90c26050a563cac70b452c2e1c786709007066c17a82a48ecf1d9c5498a808ecf11a413386df067e15ac0f680fb0ece1f341ab83690a8219e44014a4d851e29342144a3d861233ba50fcbf517a9282621b89f68f1b1fc43c6451b8d2a146a4c6c9a712160ada48fc5471489238e233891e826310dc09846c797de28f2296c6c70a59111621b843d088923160d381fe9003109422382d88cff263458545cd86ae2002222c2f3141104c61d6843281d332cc07484450262318c380448191c619fa1accb4906b105de12c848082872c243a789d70f3605dc46b88910285164658688c48b1b1f5c4c58177131631c2069c0d307e22a4c4c943a191fe0f32069c0d315262a02069cd11193634040698b5d0b9a0e9c31e856f0b1a164468c8a931a1e2fcc1d081ed06c21b9412d8a6f066a151419b8341143e346c67482cb0d5e1a8449d4bf38fae262c4eb874f15fe2a4c5998a2b16562fcc5f58c929a3718f467489f7084a07fc03382a90132197a68ccd11034a326a68bc6af0a9534466808b5d0b9a1992680cd01152619aa687c8ff188230a2680cd010c7a344c68145cf8d62173a680c3a71a012e1612e8b848b9f0ef42e74d0d83f614fc5c24d0b96ae1992684cb0d0e9e28aa15bc98b056d2a864858aa0882f105c15482591611340e0f68d029a0f07b4681c6e50c11091e12381fe96172c2c68149e5951e2792681cc390cb534065868ce08127024c1524cfb85e60a9267bc18f03421d42679cbdb17a933960f88ce499df06d414542f385ee0bcc0ff42d7834e0b5a541ca83195533b641386ea99cf019c145496d8e7e07f244bc0dd0849210e3518ca8903f1a8c2a5461794be01a442145ed8c3617b2296c6170a5917366738a930fca070a076c6e101da25b21b5c897103d053e1b585cd029d33ae1658ce980c210f44fb4ce78ad61b7c1f883a70c7a07b43048be91a261712672c1e903f533863a78be71455143e2a0850e886b29b421a496d83da0d9c4b647c594d61f1260dcbdf168a306a4abcb5f12ad30a66148d7d1849337e7a4831685f3257456982f8973f2e8c6ab8b9e99bb2f7c5e9474b8e9621444094cdb90ae04e20a2c145193533664cf881299ab20943b3472ba0261c421a5ce3f1ca60d2c4a386458e021914580420d8e56083451c4b6996d228aa48fc3ed19211a4e56a820914d115f6371833d0af915fe62e891e8a6f32747f8864d0afd147641280d4860b1a4c28e403180620c12289c5130a6d04de5978136999f1f6c4cf881489d31fc4274479f993a0e343cf875b07250dbe82f836e996f29bc23149b786c226da644c13b06dd11ee0f1847a98d32afc7fe473589da1cd23cbc7970f2207f2633c43f1469274e3448457080903a67f88c9d1fca03a47fc8fdb0c9a32ca1acc9d313510c6e18d8358988b29bc37b4c279476333a250c7950941303e09f835c96df404c5f6494183aa2502399c68901520aaa2f2cfdb01d3179465980e90c4e3fc43994b019e2a1bd43808c0f0bc1) (q (ReplayFast.packedGroup 6 0x2eac5d68548884f109c61b896a864b262c45d8324931f22645d68b4517391e9e0d687a692c7258c0fe425195be2cdc12c881481031924690407d993e0204053807d01cd08fe6aa823f19520944143465b97ba263c5838c370cb531864898afc922b245460a4c1d94be19241454ad195da35c457549ab96062bb24c3cbdf19e9211e52f8846863331844d58bfb06311fce0cd8ad08caf15046504323993a0f746b3431d8d6a195a185c30b021a0c8c085865f15e10ade45d82b6861730743f989df193e0c741858d3513be327c4c385b513d1307619180f701e6197c57846e9993e0f0c4df405d99320f0c690805d0c76032c37443e9961a0fa2600cb5f13e21c2a5c0c74d04012bc65f38d94954b126c64d4a1f8d0a0e2a31ac6130c6923565c088d486470c8c64e8b108f632a943d843238646323464f831d061634d44c3c6971032307415347718196231224ac68508ae3662193c6130c7a1822191cbe7191a327c193831d0fe623dc24a8c8d130e326418e83230ee2300464d849a892b2c0c02983c1092a09e45ab8a1e8ee30f5424d819f0ee1261e6cb8c9e892b261c47f87f30ec21f9c5958b1b0e722aa4553849504f2326c5788b57134616242fc89c71856366635586768b6b23fc3b08b03105616d45784d97998e29ba6a7c3a50bf5331e1ce88e28f7f327c22987be8b6b230445f80cf0d890e5e30985b50c110e461cb83908ee31dc464d4a0d911e071a025c04b141933065ab8ab4991b32646608c8d193933065498aff09d132360698b571065068e0548c03124d063e0c781a285db0bcc64682f305da3612646cd8505de07fa20ec64917fa27da0ccc685191a330420e819903fd33061d18cc09827327c34288de96b3327c34d83a5090d1dce64c877304651c9e3938c9e8987115c1e184c2870729840fd838307370e6c648438b8d4e0e2a54cc7f11652056a2c6c45f0ec908d63e589970f3a353c2c6422196b22a62021cc9d0f121f0c1108c12802303dc0218010846732641198cc70469365645d8cf49b27364c1b28cf49b272d645e94c4b90d6312c123491b84ce246a521c90b148536465538aa906ca2f2a6c7ca9f1aad363645d821d163e32626c5c21d117632641b08332868f0d1c3544cc397fa330a674cb2916652bce5458af2832709ec0c9496392c633a26c4c0911781361e054817e80c70fe4031455187ce340a216c55108593616316863b1951360e0fd865f0325360611c8199042914361ce850c94bb32742a683bd14b935fe0ed86490cfd0ebe1d781fe88c7259c2314d3984d234e26abcc5b156a35746114d45836a270a69fca9f16422c0c3f18af49a7319d46114cad817a32b22dfcb4d0b7d2dce43083a890ef1ac45b946d98db221da689cd3f14651e1e067878690ef150c12b4843869a21da34ec69d1085343e34d8685192533fe02c81fa8f4b11dc2c3478f8f1e1e941784cf79936009c00f825b0355302e34b8d568b53009400f87391526302c25d44178b52344c20b4839805a20e464d46f38d0e099c379427f8dc2121212ac27f1dde03c412a8ec719fe3bc20e3c1c71939335607d8cd4918b231464c499b9516266a24ac90b092920fe08c883e802300446874b0b82122c2a559ca93156503a60748c9c988f2a2c62348839316220a425c11d10952d266a28c9e8cff19fc64c479196921e42674cb491a71173e32185ce826304c464e4c81801e33da2f6c3df0bd92e166748c9c95332a346404751801e1d42478caa911e129362b78b8492c3153c526480787e6201a363c99d0d8d0be64b082f892af2a644ab48f7987623da2f7c1150bdd1ca655387289af3029c4df4d778046007c1234d75805200941234c1b993e0e7c2638acc81eb096c64c85090a162d5c6ba80f5183535d658f85af17cd306e5ab88328aa72cac5fd85528f832fd43e04b318436124207acc990a12142c1fb83f913320fe41fb853f01e9266641488088cfb2ff459840f587f20fdc64c80f5002633ba281c69b187e30244cc441597fa306a07ac5030a161d6407a80c30cfa096420a4d738d5e1a8411f4d6f87862e42026c433009a10a2039c06f00e6329a512c19d067a26845124d6d98ba174a2fbc19d0c4a17da28dc3410a352fbe5f78c371ac50e661cc8c9e9ad72d1c55a4d6983360ab259bcc37166d359e1bc83fc968308cc6908b4087fb32741fe8cc70865358e4ce865a9ac3267c4c5832e91fb434c88588fc88f71b9423d47d18ad61f426afc65f0fa115565f3874f0aa9220e4cf8c6a90970d945f388828f57151c10087ab109523564c5874f11a9356e64f83a50ed90e661cc84889ab301841dd493f94be28f244ac98902160434537865f0ee9220e441893e8d9b1b34354483f912a20fa6abc0a7055108a61c68c8b045134fe69f8a2e9aab08ec125828699ab0cfc66a4d538402133c6454d518e9e26744094d4d993207b431e8361118b00fc11980611189352e065803e9a8f2d5c69e4d218466011c145412d965204b267acd21179908b667a822c9a8b029c265848c9543153c2a08ae8929b2a7c5508d791299341e61e8d0690170c0c51d880a9a871ce45498acc950b2a140fd4b35993e14940248b349a830de422280a7194d20ce45d88329a7b2ff43c5452f84b60cf429744d3993a153c2698cc707f934ee12d81e7032a1dc23afc33f0d12) (ReplayFast.packedGroup 6 0xb3c37188b7117a2d5c03a89031aba1e2c1078c9f059e087403a88f91932328c1b08b57117a240c3c58269007a22dc3718d5d08a619245c38c9d0a8232645ab8509019e363c61686b5171a01dc3d18c9f0cae008c0308081029a2312107cb5712aa1e8c5c68c2c8177150401183ad1acd015664c88c503fe032c05d805f049a015410742f199320d8403b866e80eb0b3c64c8ca306c21b4436e86e3116e22f410e803d193a2d5c3d28ccb193e15042298d4d0d6a01d464f845317ce32641b08b5704b20bc412c8c9f08a632645f38b150a2a1d3c3c981fd19c21e2c0c583a70c921e0c263848a85e31dc45e94075888e1e2c3248b8d0ee201d40678d0f0f7e231406584bd092203241d386b706ca0f241784d4d859e1b8c45b88bd16ae033c59c466f8c92114c2a08c9906c20fcc1f68829170e195c0118081118a06b433780c310591dc664f8c990c920074263c4cb098e1dc2223c519088d328e16786e3117a174464d4447962a22921c0cb1b15ee2bd2183c5f90b1230aa16ccca312221bf2167cb571b85015e64d825b19320d842a28c9d0a821b4436e801f0046018402689f700ae0ecc225805f088e0b64462830712ce0e0406185d70d420b3a5e8c1d5136d200664e83dd1a9908f6324863d17a108e611e82390cad1a0664d8c9d1a921a0230bcb250c2d0b6616c88009a73277457d8a32981f3ca465142bd8e9e2c0c516413f827e2ecc76e8c0e851b0af41464d1b9b3e3262032cdc100c92fb680a8bec988740546214711a02a1c4255fd01318851c6e55f871a99032afc7ff496f92de1c6a18bcf4b062d0b9e7a582e684ab0954790400b84aa002a078c0f11e412f960788f228df703c4005421984321bea37ec2190df91be610c8f1e86230c4437c437786220dda09fc13f0df12eae6c48c9e96b335e464f43af875e327216fc48f05bd2c2e00a8d1a864f0f7c193438387a60e0a1c2c27d070907a63098dbc831b07a40c648b387e222ca341ca930d052c1e6be8c9888b72a7c22d47eb804a36823c7c7eb0f1d16a654f85a8943f30f45d54a0598822d621cdc3db073526ce22b8a1e921311a4502467d96ae26ca216c7e50ec10db61b6842c832715d40c943e1968a19f2008c3e1002120fe08e883e83a7243458541af83a606ba273ca9b09cd0f661d683d88f4f2f945838d628ec71ebc484876284bb09743d34a8d96ba34e2425c11910950d66546835883cf079c6404dc9968e34da6e3caf715d937160678ce8999725546654dab9606033c362428d8e2636ac1464dc397ce2f2a6e0c13f06ed36fe3ae847c9b37326c795802d08853606078800b1e461c4a5edc6251b011df65ab897688ab11543be49bd8d361a1c61646f5887e10ca021ccc90085114619e84508a632ff464741af835e14c21c2c1b51136326464d83610709178637a85e08aab057c2aa8aaf040121be58187e515a119166cd8c9c8bc319142f0465997b61962280c9bd193d05660ac81610d7906665cf850110de06626decbe90e9e28aa4dec4c71379360e5178a2d074e260212bc63b04ad077e0ef8d82898700a42614991993e114c60d46b993221ae20c6c18d0342160c2b04a8383da15ea4bdcc9f08ae2a0a1c5c4690715057e3a7815e8a6f14dc4bd8cb2995b0b742658cac93ff1b844ff4791954e1e426adc0a915c134460548090974f1c046bb88eb19292db664f85251ab52cb659683988d9b07ec0228d1089cf243c273469598ca2db2108cba70421013e64f80a1009d0d3e34a834f0a2e1b326ddc3df03da0c9a5ecc5770dc22f626bec06909e90e861d08d7d15592f6613386a68af71b942bd497598be24d62418c2291671b944ba448f9166205a072cbf517b22f52070c489091e038407244c1878607fc49a84c092bb25741708c9a8d4f115c3534db9961a2aba6dbcb150a2a301a116c22d051532167f88c9d0e361c7c642896e8987008c1d684c29b6b06741538259148936ce06784aa852b32742a082949b63075444f4daf876612fa376c8250dd9260e6ad8901074e260a6d6c36719a902ae37280aa9b3b2d5c4d0445b88b62a4c6ce8b9087df32741d983ef085136ae42d8cba8cd71b94549866a92d732640ea896a9b532f7c4e78a2a9b4f1ad43308c229b4b32742a081c6963f259c58f4da396060f022e8cc5d11f22d5c01d85d08f1f2aa43c74da1803e009c3dc4d79878635e40ff4ba18d6a2e826cfc96b1a6536762638c9e9a671aac6994077993602f403b82d09a67115c2cf4b87993234cc64d48dd87be2e123bcc9f3170d1c763a188dc88cb327c23287788e371c6c38e86291ff9366e034863d08510d76188835c91030e3464588809b333b9465c4d97993e086c4dc4afd968e2bf26bdcc3f168e2b7a650cc9d004e00a465043d98052008c1ec4935875a24d22c5c5470b152e6e5ce8d7b17352abe3a78aae8e9b2f9c042463587be18d2221cf371e990216581874f18ee1d34221407780ee021425e4d718f6e2632625c8eb189535be27689d29acf114c6b74d55993e115c34489be9a9b15040984ca18a820c8a646c79311e12f764858c2a97571a6c60484888b5302f42d44ab99932327431e801f004601846a6814d829a27da52dca9314b5281622d84571572327a1ecc3c3073e0f62353c6a714091df61d9877c95bf1ad43558c2a92d7069c11c82328a93))))) (q (q (q (ReplayFast.packedGroup 6 0x212248c3e70a2a1daa23bcc9f074a1a142484459993e0e943428488888f1ad423c82ca861b2a7c18644218d2e124a0e7c4fb039d0e865498c2e871f2184205886907510dfe5b7892f17d90db67998333805a2d3a197cf1500ed0ca629b85e4863f2ff43564315917e2f2a174cb0509de2baa13fcdb9170109b62b5832683331f644fc419399360de4168893a823b115c13f411b803a2c54539410f8982327a02dc1ed114d003e64e89f1001e2ff41bf400f993a326408e82e9001e2a9c572826703da255c64f8b5f13e21b8435b8c0100b627c45af86b7141e13a202dcc751506284c5088a0f142a326c370845f0ad61a1413386770d6a299400089b300b629bc08789e7032a06d42d28b99177a034451f818680b7099c37089b3142628445078c9b14ca06e408d858a801f0ba464e8957193e1a1408e845f0ad632645af89f10dc2000430a8bfd06fe003c136867700b61b8408e8c9d12ae327c22f82e90ad61a1400089f117fa0dfc5358a651932003c13686770d6a07645728c9b11f216e466686810d7e0bac0da819280b730445c7870b0b6e016c0da89cb03bd064e0c98a6e801f2ff4000800f07f229bc2b586e10c2a20ec4ab8c9f13e207645af805903320b7c64d411b822a046c29a816b0b1d0c36581893885d70c244d3832885d332744f88952823b327408e8115019e2ca4505429b853635520f9c525140905de22c8b42812702cc049417397f618c209dc33319fa0cba093c6af06d9038e5868b4a81b7410409d40d795aa28da063c72b017a1c4205fcb6f17da02f63148ff8816b0a0468f842a810b00440fd4013816a004c3358c9e8027021405a831f061602f4042801311f633bc64c40bd849e249a042c0850fe202d418f830d06160fd400380bd0d2e1fcc3dc83ad074602fc06389190baa2b0c5d58d34818f18f464c40bf80ce326205ec3f50406003404287f1016a1b8418f831519fa1b3c36d830b11fe0e840bb8c290f06036c64c863d00ce29e4008803d051600fc3aa81b515422ba458d8b291656129406b80e3017a02940938487074e02fc1688c5d134e12ac3b187af123a252205fc0e3017e031c0b98ca8817f30d461d840101ce2c0c05f82eb089a28a45f585f91162268c35c4127814a049c07380bf05d2239206dc0b5010a0c2c1fa87f119fa326453c80db0fe216d20bbc0b504060c5467e8aa9019e0e3c64c863d00ce0a2c0da88b481b71d4c581848e816b02d464f8c9901a502d612d830b11f6093c05a83f519de326205ac8fb0616096c12781f30d2e02143f28c990c7a0d84677806714f21bdc06d852b1a2e001c05a80890ea6267c1a088bb09361d3406981770e7229044fb843712761a8463d41778dd211040bb424f8186116412742d1817a1a8417482d083d3327c54d84a0810b07a404283111931021612d808506c23262042c56d0ade29bc04286e5084218041944421993e034c64c4085888e23ec32581f311661b942b78a6f16c61f6464c86e50842096c37b8be71b1a0212223c1e919320c461f8863d1a0507a6188810b021a111c5818d2f11c60e9c0f4444799de3262188c6e507e20c445828afb09aa143a188c6e504b60c443ec847704b61b942238c9888ef327c47d864b03e610843a58c990c26185437285551011111e069880888530fa40fe4311834a3262003c1f5000d0bc63ec8b0315d90b7e13989fe859f1b842b58608845b327421c853d0865011e64c81ed126e011c3d0421d92be31b42af41cf8ac6169a0a8c31117663b741ae4133820e0d9c19440db92ce0cfc2954057845a326202ac6e5004500f62638c98804700f45ab8be7193a0b3c45e86e319c60b7c5f38b5717a60b3c45b88bd019e008c32482cf0da21b7437188bd043a326401e8c9d16ae268406d8c9b06c2015435a8c5b08f2195c2a0845305e2015a02ac2cf11762d5c45e86e30046036c01e8c9b1932338c4d0821d06c20f1c3a78d8b133e0d945fd8bf50c921b4436e8c9d18462f3c09981510d3620445848b15039e15042298b490a8a27ac10987bf00a90b7e64f82df11762d5c45b88bd12aa268410e8be7193232741b08d8b078e267c3a78b0d08522c343a78795084510a60fe878b139a1e8c1f48649146a0a3c1ee85410de90b7e64d8caf0f461e2c14786490a82273464e874f161a0fa451a83dd0de9036e62e8934816f26546554077805e2d3c1738075805a303a011c50907fe008c5ab807700ea305c46982690d3602dc10584f10e9e151c58187d905bd02de01e8c9d0c922f9c64c847700ee01d41348453007a32742a0869b000219240118be719320f0c06d89cd0f462ac41478433085212fc033844703fe165405b87668c5f32640348367011113c619f8d10898314643b644bd9d8e14bc794447780c22e144fb844f0e9e2c0c5164447900222bc51940db8786114c64e8541088e20041d68433115e036c5668b150e9e1ff2223c45303fe13c45a4407588a600f464e85410236192416786d10dba1b8c45b88bd043a32645ab87a500ea0b3c45b88bd019d01d66d384ab134201d2107ce53041d01de16786e3116e22f45ab8447192600f413482cf116e22f410e8b57019e01da223c4771569083e4a3862e829b32e4488813e80ef114c64e85410c921b4436e86e3193230b449986b500eb326c178836100ae151403b84c08047) (q (ReplayFast.packedGroup 6 0x1cec1ca8cab1036235c36088e706d902160248aa9154e0d9439c8c9f0022074c29283a5067618f41ef861303ca0cb464d8361012a02140d68b0f0e8e2c743f7825286772aa4553836516ae370a0f2c43d03c90cb664f8b5711f231742df89c70d590c0e5ab8c9d17fa0c0c5548aa706ca2612181c0490d22327463f817516ae2ce462e8c9b06c20f1a13dc0490d2203ec13d8b5700aa1bbc1e642938dca1e2a13dc27b17ce327c28c8901074e171213ec5d117fa22f45ea427b96ae1a4407d804904fa09ec1e680550ddd09f63488049193a1c9c6208a93079a24cc1348c9b1716351a13dc0fb193e01541db424b86760cb2113ca9f16ae355a0bac1ef03da2f9c67a413f86de0ce418d40d58cde1c22040ceef1de2293c123824b09bd012634880d504e62a5c1b0804917ce1d8c4fe86e3010222dc38940d580921a0c64d40818e2622f45bd40438086326a024c691009219b433a8be70ec615d42b980d480fb191c2a540498d2201241398a9716ae1e2c64f804904e6125437186cb0dae19243488273152e351c64e8c9f08ae1a145ab836117ce370c3b188bd116e00f406787410d89012664f807d19362d5c01d8be7044e2f9c64f807d0ec6085c64d817311f231745ab803b08ae19245fa80490dc21b8c36b86cb0cc21c4c6c888bd185e1b1461a8af710361cec0a286c101921ebc3da8b93097607f435b83d70196283c50e8ccd06da0a4c3454049993600ec5ab807d193e1a445f3864917fa01245fa8763042e05cc34288f918ba115c09f88b3068e2f140408c9f0d220d1c47d86490ec61a1464d88f918ba115c13d827d0cce0c0c27c86690a96080c03380070cf60f143e6841d019e05d2040c6790eca27f4351830901020e0c55388d3185e1b146668c3515ee0a4c2018cab10361ae21c1cc9b11f231743e18be70ec6085c0b9803b08ae0f242d8881b028a1b043d781fd1a1606ec1b680cb0e8104fe64d803b16ae2f9c5fa821702e623e462e8dc31b2222f46178c35027e1a4448d413f8d8a2bdc2fc881b0e76051436087af172607f41eb8ccd052604fa113cbd517a622f44598daa82eb19ac3aa8d97041602241d38309145e1e24267413f88061ae2024c763193e326c47c8c5d08ae0e0c09f84c70c52125c12c80030eca047447886d70d963644494804911a63524666407d993a2ff464d88f918ba2d5c6a38b29001e26141b287af08aa089c3cf4049993e1a1422b86290a4a0e94030843d009211dc065807d010618cc0ba8d968103192464f84570d0a140464d82090f52253c40e878909ee06d451e82330102019c06581ff1372079c1228243073a07ec4728680892f327c22b84c70c52149423b8061087a125c24e842a82e726b459581728bdf17bc4944779904e342a3b8c0cb1ab20f0a2a5c3690a950e0e13e827b07051c4638881508e07437c38147678dc62c94579476383da07bc67a473f8fb21d8239dc9a5135a32aa397cc1d1a151c961e4896c8e272f9c69144e38c5a340a26fc4df09c632a2385c66f0e151c2638480308e2324446cc413f993e149422c4065827e2444032470b8062435c384431b8e5a2f2433790d706361c26381863482f3417c0bc47078e7643521aac3550e5d1c164e2872e8df7413c83246d3a09a1c9235dc6fb0e25002e00587128cdf442c3824639a2161c2231ad10b0e0d09466068250837722f40dd46198da63262300c77903f901f601f86ba80f7296403d807c8b1f1abc33743739a9e327a12bc37304ad1426594858e81c718e428440bb81c6327a014c029017516d62b18634868f1b3c1a342d18c023272003c3f5000d09ae1688c9a849f097c127418d84d6063210cc6f904310d3e30c834e88ab24143c741d387b61152008c00d0021046608c81d2898313042da46f982a21be204bc09703f501960328cb88deb2d145eb8bf517a50c7e18f8c9c8db32c0c44046bb84620eec0da83090d751b4e32181d50cfd0e3e5b98863071d147e10d851e8d232bc43698013193a2c421a3c6110d2214a41a346d399361e32356cac711bd1a663f288bb0e991a0604f801c8a3f147c23b45518c261542337c3730db111b6582851908d919ae64f869911c2237a1e8ca5f07a1095e357825683772f9c39f81ba870700441c145a790d623ac2d3464b8dc60eda05ed0410179173e27d85ce876f15041ee8b18817b0edc05e904c8c6341043928723209a10c481580be817b2afc05e8c42882f105c0ff45b59fde327463485b48c53004464f852508ae0e0c0f38c128c030eb465045d5905a33fa2dcc627189116c658d8dc6825316c459f40d78052009c06b4125824a04a453445b7803e008406b45b58c4e2dba2d3cad3048d036e06d8a528b4b327c8168431175108465fa8bd70421163e64e854f1a3a24620dec1bd0d29015e16182c700ad15be0b582008a7b033c575430790aa214c183436d94be06d4118413d86da359409e414d9dca053229bc74f084504f609e8a8886db04f464542b19e560db464d417193ea2ff45d1817105610cd61b0830b0669005e22b80170ae62c2a295c3f10dbe1f42284c6d31a2d13c61d383a51a2513be6598c4289ab22ec679439984b20e62263cc9f0a4a027c22c44c198d20dfa05fcfe3017d0db6652836c805f329401744ab87e220ca250c573198d124e1f88d5e817f320405f4085812a) (ReplayFast.packedGroup 6 0x139c49440d58fb2277a042c3ff2082327c2188e3f06ee3c542758fdb1eaa0b340788ec702a2216c65d8c85205a06dc3918ff116f23c745f38947217a327464c90ad16ae047406a811d07fe2d5c64f8f5517ce327464c8b0311f602141a585df023502161ff8c9d160632640f6811d2082327c2188e3f06ee3c542758fdb1eaa0b340788ec702a2216c65d8c85205a06dc3918ff116f23c744a390bd215a41ac39f87d903ae2cac58d80531b463b741d483650e9a267c4418ac519363ca47298f330dfa0dfc07482e3101a2cec644808481ab437c0a78edd06960d74729821906fe203419c8125219a433c5dc8bbb0bce17a43498c4b00ee17842308c83206a1cdc644904901a904968208c9f086238fc1bb8f1509d63f6c16680f11d8e054442d8cbb190a40b40db8723193a3fc45bc8e5304320dfc4068339043a0c6c016836f169e41247f190351ff2049208dcc9d07e215045f3811b1dba2f9c3a78a2d215a410464f84311c7e0ddc78a84eb1fb60b340788ec702a2216c65d8c85205a06dc3918c9d1fe22de44a38e5304320dfc4068339217a326464d8f2902e61bf407482e3206a1cdc644904902f22f2485890c107060ea45a98a7f1a59177e5268a6f101104763ec8c9907fe2d5c5f3811d029e19b464f8c9d09423b7486f84571eaa251c85e90ad16061d8c5e98bfb1b220e041d4821d0d561da465b421da082327c2188e3f06ee3c542758fdb059a03c4763815110b632ec642902d036e1c8c64e8ff116f2394c10c837f101a0ce43968c9b1e521bf407482e3206a1cdc644904902f2177a0a7c7d90b71047664f84570d2e2f9c3a78c9d193207b458188fb0ad60474351814f07e20c443e6861114560e9c33a86c3043a13cc1ab8b30829f42b41ff9041193e10c471f83771e2a13ac7ed8f55059a03c4763815110b632ec642902d036e1c8c64e8ff116f23c7416f8f291e660dfc406833919362c0c64c81ed16ae251c85e906b0e7e1f640b98a7d1636014c3628da31dba0ea45e48c1906ca1cb486b87a70e9a039431f899f169e2b147f18e531ff2049437e8b3b05c642c439b90c106be434c0a74675933e0cdc211821b096d0ea63ec90cd219e0ea45dc8bbb0a8e3542336c5af113d19ae3ec8c46892322c440b84910d910f3e3eb88c104f212c41e7466796ae24a2330c5af196d15564c587d70e961552319cb25153e2cca1a5c5af113d0ca618586f6824b32cc19480d7024a312c58042e39fb63fc464e82e31aee35d443588eb192a1a4c39042e39ca63fc41a582e2844b0894252427f961a1d3c21187950f360d9413f4629804e009400f8697078a1ee40cf8a1881d33fc4173886d01d116f60868a6f0cbe16f208dcc9f083e029c2658453074e046a13fcbe704fd107e64f8697014e132c229848a84ff31dc13f43a9871e107c1d445f988ae2d62288c6e10a2103660ff80d91159175e13482610b0d036664e837903fe03641fe445b875a116a06acbc902f203520e5c1cb173516fe64e83dd07fa0c8c2228d688b732c0c0298da3125115a60f6865f064d152e34d869715ba24ca288c56b1b75102e2058749132a26741d444eb81e21aea06ad0b10e6213ac06a44619fb63f8c23044df8a2a0292263c74f0aae336419844b7874e096455b848a82c3151c1008161102d125e644831a88c311842f24491933e2dda230c9470bc10b8e71f82e288ab1f7c5f9413fa08240d405e813e880730cc63c43d7868224ea171cf151906035c2db8c6305c50dfe5b7837f01ae16dc6318b4e85c7251c171420f9c7e083a035c06b096d0c5e2738c7c80eb337c03a8316879f1e543d8413fa09204fa0fac6e503ea04342af43c585ba302a1d0c28912e90e564ee8bf11a110e0e86b838286db2d1c4bb435588a61b94248434396fe1bc2181c3550e150b967f785b9193909d65b58b6884a70cf417241f386ba01da052cc9f08c2013a04fca9f18b1025660f8a4a810b2f2404f404997c221c201dcb57010a012401d8095068607541e68cb104e900ee5ab80a5012a327c01d836103aa07cc07b80f304a602143f381f284a72a9c5548be712520d941298bd483e70254348803b03aa0d841e340a5993a2ff45ab80a518fe2aa45538174814b1a4401d809506c207541e3409fa1ae42c48608382810b00ec348809503aa26da01dcc9b009231745ab88f9060630ac4e48c9f0d36021401d80a5099626ec4dc83a717ce10bc2e8403b812a01245ab8c9b060623e462e89c918561a6c280876f072a02540248b5719360e8462e8b39154e2aa447c8c2b187630d40ea803b17ce24a41b2863d01ca2f545fd83c90b62342c40d873b06da1b02042c395012a01245ab8c9b0606327c62e8b39154e2aa447c8c2b03aa07cc04f80851252197c10185d08743012464d8b5718ba0c0c1ca8c9f167222cc5548aa712510e5664e8c9b009209f21c1c70511f909f65ab8be704f90cee372883a865b1a342eb4303988223e462e83a084f71e8c49441e58ad2190c288882d1529025613d809515262a020bac365130902565ab827b02ea327c181832d15522a9c1b28be712522f540f28361012a094c1018067019e0f3c4e1432d84f62c0c3624253954e2aa45878927021206b439741e580922d5c5548aa706ca2f9c5ea8bfb047a039410b8c9b11f2317401d85d107561d1c68583c90b62))) (q (ReplayFast.packedGroup 6 0x6b466b809900fe0a5c6d786cc80fb266c64c801b00fa00aa03bc1d507ba019c086888880371f644ea8c99002606740158625193e0e9434b85f70b422d7403b8b5d193e1a5c4e5819d067a18940ea804b193a0f7c31e865f00ce01144fb8bdb086e006a03bc7d90b71006e5ac87391449004e64e802b0036326c64c801700ee004c0e68b571526100c0f987d9190e1f041c08b2b027d07ce61c87a6839b096c31e85510dca034c2b685de81632fd426a40139932327403b8b570036326c1b0825b193e1a5c01583a507ba004c2fd841f0a8a0f0c1bc8061083a1e2a009c361193e0e9428a80a50dca004c0fa856880ef035400d8c9f0056326464d825b06c215145ab836104b632743ec8b0317ce136c2dc805307821d8c1ef863d06ca26d4098862903fd006e03b801701622d5c62e87d902e62a4c57f8af5080621741648b1b00360a4c5fa8cab11621cec4ca874910261d0c6578879040207342cb401b802e05cc5ab80771526100c62e885d0fb22bfc57a8b1b14a2126c7aa8f151c7e3b1c0a88f1d00363b740f9401b993a00ac3268ff11c7e0ddc78a80f11d8e054400b8c990162126c7aa828d0e3e216c65d8c690e5605cc3ec807715fe0b245498af51636102c5ab840318ba2174528859904d2084c8208947217a42b45f385af1dba227c72985e112563f9455f80bd0da60ce409f87c10c7a154400d82d11eaa32741ee864d1fe23c5431e8551170a15b463185df1e52312200dc01b092d04fe3ec8bbf195501de0588c9900560b4424d8f551e2a38fc76381511e3a327c1d2841f048e04fc03b8edd06b904fe7f88e3f06ee3c540788ec702a2216c00b8c99193a02c424d8f55197631a410985410056327c28a83dd02e61f6434b896504b20b441d2841f048e4104218864d051a1c7c81681b70e4602945ab8947217a42b43a78b0317ce01541a58423102e3b7458c8e53133a0e3c08685e10ad224ac7f290df027d084e4cd802b193201f405841d79e2a3b1c0a88f1d0432087c0eb407d993e0e9434b8c9d07ba150420f85fb0992131424f84a307fa0c8c21d819b00fa1b4436e8445153e29dc6ce811280fb10ec54f80b300fa36742228a77022502ce1a083e28163005c3ec8c99193a00ac3a78b0316ae27545f384db0b72171c2a58c9f0ec60f7c309863d0e720e9447d8b8502622d640cd85a1016202cc0468ac90462019c412417b8e961f4c4cf817a802f00ac64e80170dc632642888b57029d062e20e878a802f005c24d8c9b17ce36545818ae50375005e64c8c9d00562d5c288814f002e062c109421d8d563692109c2670d0e370c6c68bf70809005e0158c9916ae326c64e8511029e0f745f3874f0fb2072c6e18b030f162ccc32082d10c922e1400b84e704f60d9438789cd18cd005e3438c9f16b2005c0f38b6283af2d3c26c8f1500ee2d3c41c85a6831719cc69d846f08ea29bc231414b8fae2d5c5868c5b151e088418c85870bae100c42e89bd079e12c43a280e5092100ae015814b01aa01520b6c0d500a9052e015814b0dca008a0a5cb57193e1f640a5802b0b722c0c0ce86970bfa17c42d183a714e905563a787d91606014c34b88191b6a096447884231192233408c87791355052e64c802b193e1a5c3a78c9d00aa2d5c5f381990e7e053c58187d916562c6c2fe86db0be21b3c0298da3155e0af45158365074e0ae43a680e50b56168c4f18995133a16240cf85d90bb61c34655828702aa084c5db814b17362a1c0b68449047e23ba042ca3b07f500ae015811b03163264042802b04d20c2c19e81d50eee0c920c5c7d9193e00ac0428c9d16ae268412d8c9b1932098c34b89cb04ce09a40eb8db1039632745f3874f105a1504581818b16ae075419e8697033a14344938a6f15c62aa410180670eee22a455783651ada12941b58d5283af1d3c0a78b03154e2aa44938aaf06ca080c6b6867106d623342c541cb97ce3642042c02b010a046e134826704b6326c62e8b570b3102160158085193e00ac1348c9d1932099c12d826304ca326c62e8b571b3a30ac0e5802b1b3a2f9c5ab874f1606062c0eb802b160632645ab8be70696096c1338f5507fe046a0ebcaa91251072e3ec8b5718ba1cfc0a785b1154e05cc554863d124e19a41b2820300ce25843a680e51ada26544ce889b039632aa042c25b154900ae64c80850056126c1948c9a83771f5c029873f0aae20ac41387bd056d0216015898b0d3100ae0158c99010a0cf44a086c31936327406a810b021a124c273874f17ce0fa4333417b84b22112015c085067a327c40c8259193a32644a08c9b0d862d5c092833d1032096434b89cb0fb632645818db50e9e108c46488cd023200ac086849280572f9c3a7873f005623c43bc41258e9e2c0c6e188c9084502163a78be7010a0fa464c80d5024a32741ff808501aa150464c863d03da0fc40bd808501aa32643a78be707d22c345728c9b09ce0d9464e83f103da18f4167861110821a8c234856b0cf215045f3874f0fb21d345168a2b133e06e41d3895f021604341ab8735089a0654112875082f7075c5ab874f17ce0fa45868c5d195e1f5445e847d0592054c0dd828f113205ec5cd41d799362934635880906c2095c2ef8341066e042c2a2856d07de0ecc23385bd0f9a01842688b90824b047464d83610ec6289c13f411d96ae) (q (ReplayFast.packedGroup 6 0x12d412c8844824b0cf40008b4d1a32274c64d84510a16141c581884504b2049434486770d6a11443ed833d000236d430a884f0c121e143248b9f13f60a3c0da8775032107d64a38e531c7e3c740328c9883e707cc00080ae83e7023456c87db067a12641ff89df193a136c64f81e50a5e34a469941e593be327c64d81548283000400187d30fba050412c83a71755073e5f8874f02be1d2c515878513b215bc2ac41b9a17a106443a4167803e059a0a2ce531d8e3c5471f86fd05c5046678a8ec71e521bf464d8ba71601041e5a68c9906ce041c6b08be70d3216bc099408d8002023405786e30232000404680af169a32645f8868708d210142ba857315e2198208cc08d193631745818001169a1d3c6d48dc31a4a072c1b28b7f0231039e44280e68233243c46540af969a1d3c5818dc31b52368c1b2408d811a2b944ff80d5193d02360578001028a32741ca8c9f08be326c3708c990d0e2fc43a78b03002e1714448827516ea07b4046856b0b1a1ad422f8687071612742ac81b5113204642c588950371051664c8c9b015e1b8424d81ed18e615ac1f887cd062218443a786e10d0e000458187d91a4a349c3208c9f10821a8c10d808c815f1f645818c9b00022fc43a781cf0af20bc44488b830d8a039c6d180cf18420d9439286eb107a20d40a280af02c1073e5818a2a839b267c4c58ac4837f164464f41679936009c0b38cf118f5052e2a38bb5029506ce71f8e53041e0b620d5c63b0b1d06562b6839682f7326c1b0825b0a8905b61b081f482972ec42a3412981421ba208ec5b705e628e208cc19504c61582073c8b70231000600080e68237327c1d284de81cf36fc5ab8bfd130a22dc6e240b3993e1a5c059821b06e502d671f80b481b31d3c3218541077a117441681fb1606019c21a8a2c814b07541a8833b07ee029205ac1d7128d02961fc89890bfd02664288cbc811b327c1d384b7159a108c2798cc480d72aa4674401380260e0a015cbe71b25004e09490c080033274000808d07ba3264009864306a200ac1de83b90a8201fc14b8b85045a0ff441281fb0876026436e86d1088a23d419184fb0352066c0e8806b04860cb204ccc9d06a20ee403f83bd07ba15041fe8a6f052e104c287406b993a15041de835100fe0a5c1dc882503f623d4191819b07ba0ff422285bf00f20aa434f806a805700ac4cd408d80562a4c5404079866e0f5a000cc99193a0004030802b0026190c03c83bd016a113c3a787fa80f3035401540018026326464e8099000207ac67c83ff00f23264000874f00562f9c1f481ed023901e62a083bd06a2326c67b88770ace173a000c099002632641a88c9d00f20ef42a0807f052e02340008099002600ac2b28c04811b326c12d836110ee06ac2b383ed072101e664c8099000200ac046819d014a00ac64c8079121615fc1944079934e1ed462f890b0fae2c3435e80791809029664d83290ece052a046cb0d0aa901e613386f302f60be2000c079011a02640098c9906a232742a08565077a01e45e88c9b00562c340858a6f03ca000447183a716ae32bc3a28be714550236015816d067a046c195407999320264015801300f219ac015407980f202343728022811b01fc64e85410aca0ef43a78be707d2190c2af83611936139c1b2808d0faa1eb413f8153133e0fb42fa408d851232ba03cc35100fe0a5c64e85410aca0ef43a78be707d22c3432187db021629bc164882d03ca324421983a7085e28c4267820b10f6023403c8c9b0d6a120c18b409980562a4c540404f811a173a015c01319323274321802b00c2026421e80d9193e0e940278515014a259c1a88a6f0ba9013e0098c9906a2327404c86430056018421e8c9f074a1f641de8b850a1210ac1e98aed056a013a06ccc9d076a0f6c14040999932004c015809906a21d3c5f38c9f193a11740308643077a114c03f80b503f6113c51684f1009f2c5402740999932327401580610026190c1de84db0856113c025cbe7057900ae0098c9f00960e9464e8c9906a200ac22e8515014a01fc0fd402b8096004c64e8c9906a2327c1d286970c861f640158025004e029c1de8b59090e2c0c39c817705d206fc577402b993a012c0098c9f074a00ac27d8697029e2d741ec841680fb029c17b84e501cd012e0258c99002601fc5f3874f160629d444883a7193e114c64e801308ba32641a8869703f6028403e848b133e0f0c105858a80ff3274321806707e60a52025cc9f0d2e004c3ec8b0300fe009405387610096311436a819d067a2f8a03fc013193e1a5c27d804b106e2c0c53a814f074e01fa046c6b104b60d840d982dd196901fe5ae8cd080971f643b08c9f1606326464e8c451b46014c00983bd06a21a5c3218be714ea0d941d3874d133e01f403f8a5f00ce249c025407f923219a467a407d993e09940508baa80972c0c3ec80530b720d945b38d0a8057184c0e7401b81422b8200bc98b0d31004e00d802b002618940ce8c9d19320cf40ea804b00ee01f42a082d100fe00ac00b8013003632741ee8c990a820b440468b5718ba1664134819d067a18940ea804b1526152c5128a170b42036420d8bda811b067419e862503aa012c64f83a50d2e168430285fb0bc61774327808d098a1dcc2e6830f175d01fe64d8bd104b60d842128bf90616151416982cb03fe) (ReplayFast.packedGroup 6 0xaf44488c9f074e29b4524845302fa25cc030854704160f0c55e8acd019213cc1758a2081d30fc431b829514be029401f80cc81bf3274068cb030e9e2fc44488b290fb202945a68dbf00d637142418175107e03440c340d9877a035e5a3849919361f640528b0317e21d3c025873f09b605cc066807f1122368c52f813d106a20f411c804919d626545cb835308e6256c0b040cd968e11f40738d6c817f326431b81ed0026006c3ec8b0300022fc43a78361110624dc263815f0e9602fc64c8637008e013a05fcc9d0db20334445853502d61202027c563009d02965f889cf0b8101fe5898bee8087327c61e86528037006c64e80430931006e64c804300362c0c009833d0d8a035426d8c9f00fe004c02180d5193e0cf40aa407f993605ec22d8d290d2e1ee2021c0130002010c19e801b03c6257c18486e5158a026c64c8bd119362d5c62e80a501d1010e64c801b0dca026c085810d0925006e0098001015e004c000807f004600fc009800119322f4464d8867193e0cf447981db12be0d9c1ff84311eaa090478a8e3f06ee3b743888f1d041e0cbc7ed80f110b632ec81680bf2082203427582cd12de06dc3188e531e52251c16c80df206a08841ba90490a6210645818c450fb20da41ab8bdf21be010c01f8013000232645e88c9b10ce327c5ef801a808742f406c817900861a5c39b80d70282064203fc5311939006e19e819d003601fa074cc9d17be1f6c42681f3160608a206bc0d70b6e28e408e868f0226329c0cb810281bf3f6c78a81f51e523ccc0008bdf164e03a206cccbf060501fe22e81af03f6036403f409b8dca094a009c013007e089a009c013193a037c0c780130135037e6748aa700d6048a04dcc9d09322f4464c4013807e004c58189970e9e08640c787d913d2026c452825901be014c11c40df993208d464f88fb0c421b9458f810d0311026e10b802b16ae2f9c5fa8d9104e9004e13b87d900261d8441789e880af29fc09f40139eaa3f6c71f83771ca6251c64c806517ca1aec16682411dba083c6528527197625bc01f82770fb20a040c7827f1a520d844b583c31186170c2188b0300a612647f8906b208223dc5ab84db01aa1d84622859f205a2cac13d8b910d6a06dc85e828f075a1c8c0ff801319ae34a464c836112d60f0c31e88fb11f2015c16382bb03aa0c7403381df0136123406f8d730d9e03f44a0401385623f8c05f8ff9101a29f41ba820d0d9e004c4818745091e209c3dd8bc517862e8c448814a841b0d842f940138d421abc1d58d7b041a42b46598bc900250a0664f8a930ead09fe3ec81ac84f71ac430c859e84ef063c5e88c9884eb006459c41ad96ae16e2099c6e50265063e0d887d911862c0c0f24189993e114c32f8c9903da0d8431e8b03124e0c4445281ad0312063c12c8d210b3616745e04251987e3722121c799109e1a920eac2c3058e0754119421f86d2207a0f2c74f132e2abc0f240438a2e0d14311403f843e327424c8043007e1a42021c21f193a00fc021824305be09420b8cb5702e1094664f823484872c9c5f341b1993623e462e8cc910f9047e3ed82ea8087087c01f81b1023e327464d88f918ba2ff402141239096048a0d8c243043e00fc64c86e303da327464d88f90362087c3718c9d13662c5c64f41b196ae31745fe81b10a8e0944594879e84a3326c3cc878906120bac667833083cf079c1e14243843e32745938be6847f2d4418a4221a08210c4141421f843e00fc348421f843e2c3401f879d047e265c22a8bff044108fe10f82510dc600fc10f823f08d21aac13a84a10ed229bc12142758dc62c3454987190486042c0868a6111c629bc13b8c9884a3277c3ec42438ff20d8464c423f843e2a4c01f8c411402326a110c84b0e9e2f9c214421f993e087c4ff82211b462c0c3ec82f100a600fc3ec8c9b132e298c4eb836519d908e61b2874c844b1f6c3eb8808844300fc64f821f0fb21b7c5818c9908be14ac4cb874f17ce2abc3a6858b090a26cc5e38bc50a6a05ac5d0421f993e087c11086ab17ce115c37184a10ed212545378b5d1b1a2f2a110c095029d087e64d803f11f223dc5ab81cb0fb205cc3e088d9070230d409f42198f2611fa0f2c2010f32108a092c1b5173500fe0928001007e1b8405741258dc600fa05dc8c117950236653848d112e1222039ca5f0fed00fe092803f000232744bf800f00d6105201fc08d0432326c64c81e5024a0004355854108d201cc092808d0432326c64c83ff03ca1aac2a08239007e2bc2039cc9f017627745868a93187a1e54299852b168a23cc64787e104f220c46bf84d710b100fe64c86ab03b218f4039803e84370cf410d4137968a2ff409b4219824a086404687e5067a00045a28bdf0aa623cc18a86f51182033c33e8971033a094210dc30b16b508660f2808d0a563262109c30b16b5030e4ae885e80e71a2403080671ade093c0618073098610920f9cbad189902ee64f8a93017507960928b030fca301c64e8001193221bc216854f168a2f7c04689df00a6368c64f8279179607640f283611a52346a0f2c7e5067a07920c8cff11fb6320c3808aaf10e504960008b4d03e62f7c046833d032204945ec86a71796076c2be4125811a07cc68c8451021a042c530808d067a07cc0008bdf1a3211443ed850716061a240a081248323)))) (q (q (ReplayFast.packedGroup 6 0x2d140a7415f803232640bd80131936054c3558001168a195c1ee8d47170a05320aacc9d1a8d054e00c8001168a327c58689dd02a630f40f4865d0b762e342f74153993632641b08019193e2c340008b45002614c464e891702a21b1438b8a911251054664e83dd1936098410e414d8c921e2a0a2cedd041d050671f8edd028100ae64e862701d1006600c81730fb200ac5ab88f918ba323469b8c2318762a9c2e883650e86196418381259606123a015c02b0dc61f640d6402b80320514009802b16ae1a0c6a38c990f1619240a7806b829a1a141ee8b6306e62e140f3402b993a351a00cc02b16ae23dc3e081cb0fb22ce44f4801880571d3c4cb8b031932326c3ec881104b21f2c0358be7028a115c1398361002604943b1802b0c922e1c34284590dd2101c5c2412597fa2d5c3c5411d94aa0dd4081ccbf0e62040c0188635023a288c092414d8ae611bc1cd414b8fb2247a0a2cc9f0469041620c810516de03f44068a7d06ea1cb408180310c6a047465f8a552092325c56d8ff117be2c9a05dc1dd03f202ea0a1c46b04ca23d20a0c3770e22326209fcc991b82053209ed0d90c71049686c8702824743642f5411da1ae1c0a083d0b3218104167f28c808207437c33740fd836e1b4a074c72b0e45039637c852681bf32cc81b40db85220b9206cc7711931035e0d98c9881ab0b6464c40d196062b42063c4451a82065c15640bf9862314461640bd93222d6205dc38915f22bd2057c9471c7e02ba05ac3dd0dca186c04d82af11d1013664e83dd077a1504483804d075d01960328c98815f312424c8ff0814b2c0c64c864300262e141de822d193e1cfc2698c450876104c2078acd09920f0c06585cd035208ca03fc1ed0b6901ae4cb874f1606086202bcc6503e500fe44c8c65175a2ff45a288a28027004c133803e809f197c681403f8026096c01f40438f52090a01fc043193a00fc13e8c9a8087013c0098273008600fc1348b570799013e0098267007e010c64d8013188209a447640438026099c009825b0086326c01f88f7002609a43ec8b5711da0eac3e08173124a24844f540438026099c009804304d23052021c04f0086126464f88fb1606004c64c863d1a0a09bc138882912ce19a403389c301120b0415f8ab9078612ec39c86c4809f00fc3ec88c3160606c40f24047a08210c440640438086089c01f4043993e23ec0098c990c7a07b402188291a0a0434003806701120a2c160865680872d5c64d803f1a6e00fc5818921124a14da01fc03f193a010c0008b0300d613a455384148087000401f8c9d0a6200fc64c8043015600045818b4d0782000464e80a517fa0122021c03f193a004c12d8c9b0002034201fc013000200fc5a68d9d039500fe5ab801304b6099413186691936099c00082691b3a23b45538aa9186e30c40b98001009603340248a5f17ea015c20e401ba082169200bcb4d1845004e009869100360004023803f0026006c0008b4d17be02ec11f865d009e00fc009801b00022d345ef80bb047e033c1b6803f0026006c0008b4d17be02ec00b823f00862c0c32e87e50a7a23cc64d8d7f12f214bc3c38656809f033c64f84b514e21e545c68142808f25fc64e4043922a258a00dc013160606ec00d8c9d00261a44000879100d6105200dc0130d22004c000803f168e006c4bb8aa7155235c200dcc99193600fc0008b4707e218f40098b03008e010c64c8c9b0c66006c0ec863d0cfe00a4212804e8087327c25a8a931a0e277429d879b0f2a010c489816716662f7c0e08d39045e082c3cb887b0e1d013e0098d350d2e329a023c01300021e4403584148037005c009c013000202d402780b500261b9400d8da3008d013e01180ae808f000464e80a506ca0f8200dc01b193218f405a86e5007e004c000804f016a1b9405e8013003602d43728cfd008e326405f8995076202d467e86db07fe32641b0863d0d9e00f425c87d90dca00fc0098001003601fc581873f09b616c430187e7188a2cac4da80df08b62e440a38447084a0a3c09282d2817f1f6400080a501b102f606a8c9e809f326c26d860301be0ef406b4047993218f4023804e816b006c0098001016a02f408380ae817b02d400980010036029464c80ab03da1f640e680d8816b004c000803f0fb202d432e8b4d0096071403f81cb16660e04595813f1862313c49e40b58026000464c80bf01fa004c00080bf083242f464c8edd07fe3d5471f83771e2a03c400d8ec702a2216c65d8e53016a3f6c7f18c8109d60b344b780c70c62251c820803f017a326431e81ed0026006c3ec8001014a20244a188830682036464c83611a2e2c0c2798507037e16443e7803d1a6102f664d8f290232179405e80e520d6126453e814506ea036c3968cbf21ae18e406a8031193e40b431a84310e6e17ac1af80e881fb327407e801b002600045f882bd16062d1c0f687d906c2220c26381cf10a6313c62b842681fb034464d40e9a16606e2072c63d00020fc42a080df98ba2d1c3ec80a516062fc43a7804b1a4a05cc07380cd00fe22442e9813d020a22f40a9806d047203941478a7f132a04fc4c78147186216cc0b081650d6503666d18238817f004c00080bf1936037c01f80130002006c05f80d900260ffc05f8c9b000232640f680e90a820fc43ec8b0317e21d3c1ca85c51652) (q (ReplayFast.packedGroup 6 0x6402e8c9d1932000c5a380fd0d2e23ec06d82510222272c03b833d003207640098bdb008a20940fd81a103bd01de02e8013193a1a5c4e58077003218f41ef8b851606136c0988c4516b101de00c801300ee1b9424940db80ba327400c88fb033a0cf40ec863d00260f7c5c2861b193605ec06d836104b631ac36d86cf00aa0114033821513ee08ec0c940558032293434b801300aa33ba07ecc990006327c43380da81e3017464e801900261b941db40df80ba327400c80130616086c12785fd02bd036e64d801900ba327431e801307be0d8412d8a9301af14ec5064043800623e43ec8b57008617440b988bd07561d0c092885510a60c1c4028bf517a9032e47d8cee8167111c5ac87391671017602e80b316ae02de00180011a6e24944cb85d10fc61d0c58188108167000c02e8b4718ba2ff40738be117aa22f46b680cf068608aa026c6e502da013433240ad97fa05d202ec0190972326c64c805d00021a4400c8a4d00260d840f6855f18d60a7414f82a1015a0e944a8856d14de2c5c2388486815b2c5c64f405d94ae1f6400c805d0dca02b202ecc9919361f6458b80ad003207b412d8c7306c2157c00981ab02da042c02e40ad968e2ca45fe8a4112d22a9c02440758efe21fa02ec65f005e02ca02ac1770251013600c81950025010e61d87a68063041c398813d006218d409190d3009a1c1a001c0190dc200640098003193a144464c400399322c5c001869114ae0002001c267193e115c00c856b0eca1a8c33c89b313a6004c309868703da144402e8c7300aa18240218c9f13a6326c0018074808700044a882850085000e009801907ce0fac1f283df001e295c001405d8a460d043544003993e1a9c62e8019101607b41b3818d158a2ff41a0805d168e327c22b86890026012425483c1128a000c220405d993e006400981b50ac2017414d4083993e115c3448013003232741ef863d170a17e43748437075a0e7c05089f700ce2a1203ac7d9165202646df8bfd02e62d1462e80e70242315406789a509522bd40248d2b0f8e02b2035c1ed184d015600c862d0026147c6c24043993a2ca464d81b11156115c00987d9165236dc04c847704021334021404d883242b2005c255001500be009801907ce1834271402d8196020a00cc013003200b43ec8d47193a0f740008b450b7100b6016801900022d14026806b18ba00bc60a8a9f121e24f405f8c3719322f846a3878b193a2fd45fd80df0fb21ed459b8b2501761cec424402f993200bc035802d18ba013400c8001168a2f846a38d91193a005c48780de805f0064000806b005a219c64f8013205a41042188b45009a351c5f08d9101b63d5476e80d718ba005c487878b1e2a35d40a28e3f06ee03c40a0885b005e01d402a8c9d0c9a13ac1a48c8504161c54373854717ea24f46188c370d361f640b980fd20d6259412c814b102a2be405b40fd820a42f45ca8b7f0e5103d6260886d01fa325c82486fb06de047206fc1031b2501ae07a8c9901be1f6400c8001168a16e400c801300022d1469e8c9d0dc61e2c324806a81bf013410580de82071d8c324862e81eb013464f820b01bf1f6457f82c9003200045f0802d168a2a4c07384e71b261c5408a86e70b0234041008b890e92231c39e40db805a126a06bc9471ca62b3c6ba8f151c7e1c0458084bd01ad02f657f8a8b15dd01560178333181e0b9a026c3ff003200045a280db00aa114c0098515003200b4026800117c22d1464c8867164636443f6869b017a1e2c3248b8481b71f642dc4055809a0064016800110ce327a026c04d00aa036c00c80010fb2037c02a801900022d140098d3d1932115c28a82d10f1619245c283c303fe029c21040df930e070c45e88b70445036e06d801900022d143ec85b881b7115c34480130a2a02f421e80190002326422b8689168a004c28a80bd00c2062a06ac30b0c95015664f804d005a00640008b45002631745498c3d09ce099c3ec8aff162e232c447890d0c8227545f0878b1a021c5464c8649117a26bc2ae82d1170a0a3c5c481ff0e7a13740cf86870b2a12fa026c01900022d1464e8be1164500b600c80010fb22d142dc801302a6326c016851501ea114c02a876a805b00640008b4507fe053c00c800117c2365400c8f151e5638fc729894700ca1ffc64d802d029a051406a86ff06ee03c46cd8cdf00022d1469e8ff118d2004c64e864d1dba01343ec815319323d545e887011d8e2b6c27780470442325c06f902d01b61b1c54985bb0f8224b41c08588809b0ffc02680191e2a3cac71f8e53128e01943ff8c9b005a051406a86ff06ee03c46cd8cdf00022d1469e8ff118d2004c64e864d19320d8412d84eb06921c6c0a9802b06ea1944023906b16de0f742a0902d152614ec48b81c6809b0ffc02640e997c23652026c01900022d140a7801900022f846ca801900022d140a68d3d1fe23c547958e3f1ca6251c03287ff193600b40a280d50dfe3d543808adb193205ec0a984312082004c64e864d06c23b7412d851517a20f740148ec701d23274321804c81d342f408183a50d2e03a406d80df209205e439b8917039640b429d8da481d335dc331824680574104218802b0c9a03a20a6c1550fb2034400c8c9b19320d840098001168a34f40a6815082bf074c12e86cc82ab0064000815502be) (ReplayFast.packedGroup 6 0x3400986e3003200fc64d836113321edc02181090e861fa464e863d02a1010e0178205002a00343718019021600fc64d89990f6e07b40008b4d03fa2d541c284ae807f00bc0858205002a00340018c5b003207b413380010dc61ed41758045005e042c3718267015e00640f682eb008600fc64e4045890607f444d861d13320b12021c0030eba045a01fc01903da1b8c1368012805f00640178c9d002607b4371826c805f00bc64f8a93015e000c05987b518b600640f682670dc627d45978acb007e0e1c446811f013100fe001803f000100be057800301661ed462d80130dc600640f68001169a099c22f86890a2a1f6402280af018a006431e80b30006316c0f68001169a00bc04c89f517b2263c6618c53026e24fc021402f8dc6006431e80130a3607b413383e70006192c06a810d18e613b4503802f016d011664e800f13ea2cbc04c8d3f153e2b2c5ec84cd00ae0e1c02285c903fa081c2ad8a6f05d6152205bc4b3016d03165928002816f08b434e40b380322b9464d40af815e006405980ab193102ce05b8c99016602bc00c80d2816f02bc00c80b30006099c64e8c9903da25f409940b3815e00640098355193d02be05780ed193102be0578b57106502be48d8c98814b317463840978a0635aa03ccc5d17b901a65498a80801700dc19f80a900161a5c048400b80162d345f08d911b39002e76e8c9900fe00dc19f80a903361a5c6ad82a500aa024c05082f516ae002c64c806703d608c45f3864917a5002e412839d0b422fa4005823303de2f2a005c0371e2a0954567825b1e52110c0058f5519760d24134833f015205fc1058c5d06120d9c27b86c11ca630ac3da87a9027e3674555904114d21ffc5918097205a01a42188b4f190a3f6c83580788143022c04382a4810b021c0424097815202446c388251392166459640858102022c34b82a4810300dc01d407f934e242c4c58299117501e65ab8b2717a63fc45cb90bd01e90156047805480ef20944d881fa80db280c64c406b84b6362a034cc9f0a32121a032c037193e043c421839d1049017664f839d021d0166412809680ab028c152404f84b62082026c2631805011e1fc81f100b100ae07d802a800300ec000401b849a006a022c003153e316c64f8abb0f66096456584cd091900ee3ec803b193a0c34001403b8076006400985111931010e0018b250f5500f619080028077089c001403780763262018cb0314e900ae3fa812c803709140ff4003800600dc62e805d193a006c2a6801300320f7c64c8645051e01a41b38d4514ba00f40008b47173a07b431e8131170a00c4015862f0d2e2dc45ac8739126500f601b800304a22d5c05b4037807a000464d801900ba327464c863d00260f7c5c2801b0a9a04c421280c506e2092421d8645076600c40f6812704b6172c0bd8c7b06c60b5406d81fb03fe129c03c8a3b006e029c656806b081a10440b180e0807b326c00c805d193a326431e801307be2e1400d854d0262109406286450766092434881ed024e096c1b182d500f20212018cc9f0056326400d8367193e326c0188c9f15fe326402e8c9d0fb2006c0628367003207b42a680690c7a0fbc00983df0f3a1f24522875313c2215c0ab80ff19dd00c6000825b01b500ae0018c5d0056000c62e88f9155900ae2dd80008037006c00080430006004c00c805d193a0f7c00d8c990c7a00045ab802b11f61a5c5c28c9b02f600c400d8001046900c61b0825b00aa02cc0338a088057006464c801b00021a44009805d193a0f7c64f8aff15261a0c3ec8c9b009a2baa00dcc990036000c015898b0fae01dc06f402b8036017464e8019193e034c64c401b81ae01747f88e53128e01147aa8e3f193a004c0018c9901be09440eb837700ca2f9476380e519762d1c088902d0982011c6c08349190a31a4015804f20d629f41ba8f15003218f41ef8b85086219348208edd007a3ca408c8adb192e412452a807f0db61b3c00d801900fe1b3c36d80d700ba327400980031932037c5a38111009e07b41ef80a4803742f465f80310036136c03681310996318c04080ae80ff035c64c8003168e017464e801301be0444027906b08624104816864d1fe2394c4a380451eaa38fc12881d71dba00f408c8adb192e412452a8f2906ee01945f28ec701ca32ec26080471b020d246428c69005629f41ba8f15003207b431e83df170a0c9c03f8585217a0f6465f803118c6006c057806d0996091a01ec00300ba327400980d71932037c128801903da18f41b0825b007a1a5c00c805d193a18f400983df170a16142c983d9078a10940ff82a90112028403380ca807b36ec36d86cf007a01b606b8c9901be000c0738b4700ba32740098111009e0e9400c863d0fb20f7c58184db00a636ac36280cd1a86104c036404f80260064309805d193a18f41ef80f10236043402740df80ba32740018013003223ec34b863d07be2e145a38c9b02f60d8412d80db00aa019c4fb8437087210ec1bc82cb01661fac13586af14ed036e00c805d193a18f400983df170a000c54985bb111e04c422340d78006327c433801900ba327464c863d193e004c1ef8c9b06c2096c54980d6809b006452681ed00990116022800313161f5c03b8c9900ba327400c804501a6327c06f8c9a80ef290c48582c506da22e45548db2808b))) (q (q (ReplayFast.packedGroup 6 0xcc59481a31939010664c80810036000c01e845704ce1a24370894b01ee03cc05780a9067e068c03b8c9d073a11b43b6403d9932005464f86e104ce006c0018cb1129500ce54986e11932099c00d8003002a02bc574402f93da06f200dc015164a2a7c505400f808200040078043003600fc3708c9903da0d8401e863d193e274c6b78583006602240228082801f00bc0208001168e000c102800f0dc2099c020801b061632644a183410d560d8403882d703da01bc009803f01c600f431e8c9f01b23552007cc9d001e34fc0fe838517fa0aca00dc2670dc2006c4048c9880371aac0208001007e000c5928a9f0fb2004c13386e1003613fc4848a5b160a327c60d89d30d12093c2768043000e2d6403f8479193101063708041067e2d6c64c40418616099c54b8c98805f1b842bb8261005e1a9c64f4035806e00ea017c03f00d1006e01f8041005e32741ef801b193e1a24180831304ce00dc2968d870a4a02a439980b908ae02dc374807b166a10f409c803513ee040431540418332000a017c03f0931006e01f8958800b00140d28c9a800b06940208b29000a114c5608c9e800b2ca40f68081060a3174020833f01f61b943bb805b008e00344078265013a1bb40a180c11b5a335448586550192297c3ad83570c3e1af40b781b502ba00bc17d8005003608141f3874f160607246b8401b8a2617346c2801b0461011e02d8081067e01045608c9f021e146405486970746219403b804703fe066c04880851b39016e0208ac100b90106020805b1936242c02082690fea1b944a58c9880b7010413487f117163262020c0411936069464c404198ba00fc5738c2316ce2d941e440398072018c23d81e3007e03ec3728c9b18de31740208ae718462d9c5b28cd28083018c01c81e30af6098c132875908f6326c62e86e501f631bc44383090082367439c8a93154e2aa464f8519119e22cc077854f193a326c455818107961f14100404180c600e4032873915c62a4c0f1857b04c609943ac86e501f6327c46785430a3203bc28980a9110e0c243b68d1519321234125804109922a74270805a80cb018c01c81e3007e11ec64d8c5d0dca03ec6378b571845018e0318c98808314643bd8041108d011e07c804680c7018c64d81a50071018e01c808f00c601d4032408f952600fc5ab80a480c700fc01c806307f2026c3f8877b11a2297c4038c9d0406317448589a712e628843d7808f05121662047c08f193d026e0d28c9a811f1464020c0f900820d340548cda80eb00e439c846916ae02940d28c9a8073000c000803f193200e44a68afd193609a40ec833d0dca0cd201ccc99000600fc54f8001168e004c5e88c9b164a01d401d8c9901561f640018bd119361ed4372833d007e2a7c62d8001168e004c1f3863d0bda219c5468c2d193e026c05a85f30d360d3c27e830906d2185c09b80c7007101d664e89f51a7e1a5403a8c9f0a2a114c2668acd01d625d2043c08f010e08c2042caa9154e032c5ab80ac8017002c5548aa701022a4c64f875f067e032c39c8d5b16da096c64d8c5d0102356c1348b4d17be30ac5bf88a1148e05d2005ca93193e02a419f80cb01021ce4026808501962a4c39c8b6d067e020464f80a90d2e0a946ad82651382013454f8aa9154e002c0658a930e722db464f8081067e356c0548aa9154e0e9c1ce882501aa2f9c0668365130a291c45040d584062f9c14488a1148e2f4a005c9811a1a002c06a8aa90406001c14481ca81ab249c0e58be706ca2d741448bcd0b461d1c523889c810b1fd427c839d08da1db2005c33f010202a4026869703fe002c042805501bd032e54f8c9d01ba098c065826501aa2a4c64f8003067e02a4042808101c21a6c02a80de81c3327406e80cb01aa05ec62e8a93193e000c19f80a904d22aa4040875f019a30aa06fc63d03da249c033823081bb2a4c64f808100060cfc6ad40db8dd2035e64e863d11b903560408c9d00060cfc5498c9f01522aa406580cd0c7a2a9c3af873911f6356c5b68697009a270427c826904b609944128c9b0cd2080c003806714f62f9c62e85d303fe27dc3aa883f0412133c6c140cd9526327c144869704060a9c47d882481972d5c0e5400b8006002c0bd40c582d2037450f407980f2326a061ca9f1ad502de64f868908ae1232059cc23014a1bba04ccc2d184a09a435a8c5d02cd016627c817700b1015e44984868087010c001803f013e3272021c04300ae03b464c4057993202cc64e803f0086015c084811517b2327c5498b3c80af010c3708c9d007e2ca402b82670132326c05980b7121624342b8894a816f1b841338099193631745ec8c9f152630f446540b380ae0cfc1338c9d1652010c370800f193207b404c8c9b18ba030c05980b70eba120c06240b380861b8402b82671932327404c8c9b168e31740598bfd18a903161e5815911e1030e18489a713f902de5948a9902b61fd419540b39932015c13380430dc2026464d80af193a1d6c5948973029232745948392815f1fd43f8894a81330cfc1098ad680af327401f809f0005011601f809f0005010e64e8bfd168a337201fc015007e2bc200ac0151236326201fcc99002a246c0d2849b193500be17080c31935005664c80010006004c5a6802f002a2a8c1ac89a9193e0e9c28a8464802b00bc0858205002a) (ReplayFast.packedGroup 6 0x22003c0010016004464d800d01f615fc003400d9936242c0058005004d002e00581ed1931002e0018001000a36742bd40078002000c0028d9d0065001664c800100362a4c64f80a9067e326c62e8697000a082c401819b0122002c0658269000e297c006820311a2033c1c9889b12460e32006c00100361ce454980050336327c34b833f0152024405080930a02008467d805503a20044012834703da20941ce85ad1202182c29082ed0b9a2d02003c001067e006c5498c9f015200140cd86970e7214040108cfb0142015404981d1012200441a381ed000e00045498c9f00361a5c19f80a9000a024413488031936317410180cf11361afc3608d48800f20941ce85ad1202182c29082ed0b9a08da002c007000a1262003ca930e7200040088003193e0cfc054804103da327447d84f9001a001c28e860300520042006c001193e004447d833f0152010434b850103da07fc46f8059026a00341fa806713b500160028a93193d00160028a9300210016000800f193a001464c400f80022a4c459801080132c0c36240038fca0052000c0030332000437280188003003c00080190012326c64c825b044a20240018013149a36ec2b68a6f01a1000600e80010006005c64c800919362d1c62d8019193a027c0b88cc30a8e003c635816d04b6267c11288090216004c64f8515003232640048c9b0d2e2934677881506fa0e6200ecc990012326c1b080190006007400f800919360f4418f401f993207b400c401d8032326400981ed0b69003e007801c802b003c00a4017801e2792004c7d90012000c00982a3003100260018b25153e002401f89f5193e1a54266800f000634fc4fa803f153e316c0008013002e24f404f84830d3627bc2fd4009801e1f640018a9f00022d1c62d8009134a26b400b893d121e24c46188c3700b6051c39d8bf5174a27cc02440098006326459287d90f6a0024424800f00320004001894d01562c943ec8a9f18b6005c4e8890d143500260018a9f1b3a003c000802d187a327c34d8c990fb2327400187b50c2e00c400c863d03da2c9454f803b0026007c000802d186e30c442a8013193a32643ec80030f6a185c018843f003207b40048369166e13d42008210803f007c000802d187a327c01d80a70d36215c0098c9d19321f6400187b50c2e00c421c8019005e00040168c3d193e029c34d88570026327464c87d900061ed430b8031087210ec53b84e500fa12b44df402f94b20aac03e82ef088a14e436785230d51007e1bc820b003e021c044854702260aa417f82fd13da00bc12c83b70812274439483a08063327400c8c990c7a27da016c00f0002000c54f8c5b1279007e051808b046100763f880148023004464e8d46802300445ab814e80230064008833f1932327c054851901f62d5c0e58dc3116e22f40358c9b008e0114282805116da00c2008c01d1932004464f8019009a1a5c01883a712f5007664c8be7193e1a5c00c80a9003e00840308011057a00c443d83a708ae208c02989b90a5204bc09a802c80230064008801c804f00645ab8023134201b200ecc9f01520cfc020837b16d90056013801d0002005464f851908a62c0c3a78982804f010c00e8b11193a009c54f8035182a330413480371622327400e8b57095603a40148c98806f00dc01c803d0a32006201ec69b129a326c4f28a9f00720064604809719320234403837c806f2a7c48a803d00b6253464d8b57017e330432d8b11193a22ec4c58be101d21e040588c990c7a2fec1b08cab006e060c473818503da0eec58380728087327c00a403791b61c745be860080533274030863d01ae00da013cb57003a2c4464e8c99117612ac5f0823d0052009c0308b85006d009e588801d193a326400180a90a32114c5ab802715522a9c4598714804f02940138c9b034e0b6c12d836105a500de4fb844f009500a6001851908a600a40218078804f0f0c0ff81690131007664c8af100ba22ec00e80030002030c5f088d4803b2c4464e80d3193e1a5c013817b003a00dc58881ff01ae015c1d3803080af2c4464e801d006e07fc03080271936034c64f80a90c7a121c58285210a522bb4622854f1372132402b863d0c06181c12b8d4a80af27dc225805f06b607b41dd4037962232740698c9f015200dc5888c9d01a60e8c64f40379566015a013c8bb131900760128b11193a034c64f80a909961a5c00e87390e82036c4dc83a714e9007600e877d193500765888c9d01a6327c05482dd006e2c4464e80d3193e006c65684cb015218f42d480270e72327c054812b0039009e013869b0fd60d8447d825f058214fc6728ce6806f2d5c04c869b04b600da013cb57004e007c56f826917f101764c98c9916220674065403f800200fc61e8c5b151e24f201fc03f16421f6405e405b83c207dc05d40538dae191c10f404d867e006c6c3404798ba02ca022cc5d0ba5010e60480c48083006c026403d96c2318201bca67003700dc01d401595e232640698b111939003e00d800f002a0252007c01b001e00540a7401b84ce00d400780190036327c054868710860cfc153819f07a900ce4a58c988037006c54980151501006e54987f1007e070a007c0330036003c64d898c8067006c3f88b03007e014c1df82788037326404086e104ce006c001833f129603dc079803d0082)) (q (ReplayFast.packedGroup 2 0x1c64f8cb100020014001825b001232645018022801300040028003000e327c12d833f1932013c5c58cb0800f001464c8361000e00140008011067e096c0048d8b16ae370a004c00101f632c2003c0050002000c19f80a90082096c09d87f501ee03cc27c865f073a183c64e846d00562402002c007000a) (ReplayFast.packedGroup 0 0xc99000200140018361000e0f1c3b18be6800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808800800240000006000a000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808800800240000006000a000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808800800240000006000a000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 157, 159, 173, 174, 202, 205, 219, 231, 235, 243, 250] 0x40808800800240000006000a000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
