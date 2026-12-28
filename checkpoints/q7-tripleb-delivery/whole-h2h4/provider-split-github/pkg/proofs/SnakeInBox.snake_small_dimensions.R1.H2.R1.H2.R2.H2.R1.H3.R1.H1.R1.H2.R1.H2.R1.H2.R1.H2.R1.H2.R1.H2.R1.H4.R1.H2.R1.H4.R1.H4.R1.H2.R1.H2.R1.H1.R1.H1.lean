import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b23544a855)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1c629c51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224447889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc53837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1da2b45288d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x620bc1682b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c631461883) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4781f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762bc568ab) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8bd) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 94, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c22844f891) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822fc5d89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba354698c5)) (.fork (leaf 0x18624c41803) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14227c4e89b)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1cc32855) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22c454889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1a224446889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x85)) (.fork (leaf 0x16e29c4b837) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d639c718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x20238440861)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2d452895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62744d893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1622b41882d)) (.fork (leaf 0x1fa2f45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3545a895)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c456891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a29416825)) (.fork (leaf 0x1822f45a8ad) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43a83d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239462865)) (.fork (leaf 0x1422744a81d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2023045c8b1) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622b45288d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x106605262))) (.fork (.fork (leaf 0xda19422825) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x15229c52889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x19224444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f897) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ea3945a8a5)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623c45883) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22a452889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b859)) (.fork (leaf 0x14224446889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1da2b45282d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1422744d88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2dc5789f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc558a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2744d81b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23344684d)) (.fork (leaf 0x108a0f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c631c61883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c456891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63746d85b)) (.fork (leaf 0x13625449883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x133836))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045f8b1) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e3346584b)) (.fork (leaf 0xda1942682d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x20230440841)) (.fork (leaf 0x1822fc5b89f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3945a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x17a2d4568a5)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c457891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d432855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822f45d89d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646b859)) (.fork (leaf 0x1a228448889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x87)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e234466891)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124818))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xee1cc33863)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1c22844f899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15e27c4888f) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a839) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1be35c4f897)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2744888d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1cc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b45588b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2744d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xde19c17827)) (.fork (leaf 0x1822f45689d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xde19c2782f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12589a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da3345688d)) (.fork (leaf 0x18e31461883) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629451883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10ea1b)) (.fork (leaf 0x17e2e45b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xba16c2684b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10615f) (leaf 0xba1540e815)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1de39c578a7)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17e27c4d897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x13623445883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x107147) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722a452889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224447889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722dc4b837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2944682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744680d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722d452895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc558a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d45683d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043f879) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de33c5788f)) (.fork (leaf 0x19631c61883) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2444688b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622b454831) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644a889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1422741081d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5b036)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x2023e440879)) (.fork (leaf 0x2023045f8b9) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1822844e899) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622b4558a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822fc5b8af) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea354698c5)) (.fork (leaf 0x18628c41803) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x17e2ec4f89b)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439855) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d22e454889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11b806))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x16228448889) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2744d895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd219c32863)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b869) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1762744d88b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b44e83d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69853)) (.fork (leaf 0x14622c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134838))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x17e2dc4f897)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x15a2744888d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622b448831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x130830))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc5a899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12581a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d636c668cb)) (.fork (leaf 0x10a16d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14e29451883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e2e45b897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10314b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17a2c45688d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde19c27847)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10415f) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462855)) (.fork (leaf 0x15226444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x17e2dc578a7)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623c45883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722c454889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13225c4a889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5)) (.fork (leaf 0x17e2dc53837) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b44682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c718c3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x104177) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c436831) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba3544e895)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x19a2744688b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda19416825)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x72064)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x104a07) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5388f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2844e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x2023fc4087f)) (.fork (leaf 0x2023045e8b9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2b45582d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xda19426845)) (.fork (leaf 0x1822fc5789f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d1a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1da394568a5)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644a889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a22c448889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233448851)) (.fork (leaf 0x1f61ec3585b) (leaf 0x124898))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x17a2744d88d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10e1e9)) (.fork (leaf 0x1822844f891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e27c4888f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e42c839) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822fc5d8af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c69893)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ee35c5b897)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44888d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x13e2744d88b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3446688d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3785f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1a631461883) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x15629c51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x132834))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2ec5789f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22a453889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8345d78206895b24c460a892e89572a6c0bdc17b169d12a63b587170fb5129e5a888b111661cb439a8adf15b62d943b584a58ed2122a24fc8a5182622a224ccae515d20c7a249c9cb139a0972245c8b5115e09ea23ec307161224a223cc49f16a5119e49c846688ef0d6419f830f861a0c3c12d447188ae2434233c93d04f50a86150825a810f021c396445f91a6235c12e445981322d4a22bcb55121209144864443860a0c0412d430b85460d82184c30b0612096a175c2eb05e209e221ecfd51fc90d6e1ad8e4c88770d6c725443986b6392221bc35b1c8d10c61ad8e44854f0a9c6b24417854e358a20ac2a71ac1101e1538d5e87fb0a9c6ae42cb8596355a1e9c2cb1aa90f3e1658d52879b0b2c6a843b38596353a168c2d11a710ec61688d36875f0b4469a438585a234ca1c1c2d11a610e060058d2886ff0bdc66b437d85ee33521bdc2f719a50de617b8cd086ef043465a42d785ae32921b9c2d719450b6e16d8c9686270b6c64a42bb990e0c4c15d8c7886d30c4c63a427d969609f204ecb4b0139017e5a5805e86cf2d645848363902627e21b0c351067d0d6e72080011c850d5e69d86591a7905de0bb8b4e8637273c4e8825c862f32b465782e98ada2d42168cd2d051234ba165cd4b1a9a04865a7812116a50b0e69d8b991a790ae66b38d69056705345a742a79ab20a346ad41179a3634645c98cf081bb0374682400b80163454682829700160b2417b8d15022e331c66b8ce900160bdc0868d15022e345c67e8cff19e2339466a831719890a5e66d8b8f19b9045e6828cbd170632fa005c31b022e0bdc66c82c919960ba465d82d719560acc15382b905860b2c14b800b1fc63f8461d400b8016312214bc29718ad0b2e1658c6085870b0c63742b9857231fa153c2a7191d0ace1688c9c822f0bdc164810d05ae0b6c6768cef19ba335c6638cc9197e32dc6528c9706ae0aec1598c7718f231cc633811718c90d5e643860119050c6e17b82c9021a34046818cf1062a33a466b8cc9062f32d46568b7f195d0c566788cdb17123372189c31318c60a0463243138566319a17bcccd0516333a164c10d05d232e2086c2f706260b2415d82b31912322c6418c7718f231cc633810d18c90c4e16d8c9885ef0b5c65342e985d20b6c1688c9a85d30b5c65442db9922000c64942d7993e0a1465042d1854e0b2464642a785720a9c63e42b985860ae463642c385960b0c62f42cb85960b447f08fdf18710b460058c4685970a5c62a42c9854e0aec63d42a785720a9c63542b985860ae462e42c385860b247ef8fdd186d0b260058c4485870a5c62942bb854e0acc63442a785720a9c62d42b985720aec7ee8fdb18690aee0058c4285730a5c62842b3854e316415982b91fb23f5c61842b9801630fa159c29718990a9e15382b31fb63f6461942b380163102153cc4f052f2d2c625400b968e30f2004c00917ae002a14ac00917aa002a149c00917a6002a148c00917a2002a147c0091792002a003c009176a002a002c00516ea001a146c00516e6001a145c00516e2001a001c00516de001a000c00116da000a144c00116d6000a142c00116d2000a140c00116ce000a13dcb4d16922d8213ccb4b168e2d7a12ecb49169a2d7212dcb4716962d6a12ccb1d00150956552800a84a72a8c00542519542002a127c9ab0015093641480068497209c0034249904a001a123c823000d091641080068487207c003423f903a001a11bc81b000d08d640c8006844f205c003421d8fc2000a0fac7df000507ce3ea800a83d71f4400541e98d16001a0e8c689000d072e343800683931a1400341c38d06001a0e0c681000d06fe33f8006837b19f400341bb8cf6001a0dcc679000d06de31f8002836b18ec00141b38b32001a0d8c595000d06be2c98006833f1644003419d8b1e001a0cdc58d000d06562c480068307161c00341758aae000a0b8c553000505be2a7800682db153400341678a92001a0aec547000d056e2a2800682ab150c003412d8a82001a095c53f000d04a629e8006824f142c00141258a0e000a091c5050005045e2818002821b1404001410b800e13fc0024109800e13f40024107800e13ec0024103800e13e400240fb800e13dc00240f9800e13d400240f7800613cc00040ed800613c400040eb800613bc00040e9800613b400040e5800613ac00040e1800613a400040df8012139400540c989b20022063c4ad001102e61c1800881670e0400440b1852a0012057c293000902b6148800481570a3c00240a9851a0012053c28b00090296144800481470954000409f84a6000204dc2510001024e12780008123091c004408f848a0022046c2430011022e096800480fb04ac002407b81f6000203cc0b1000901de057800480eb02b4002407381560012038c0a9000901be053800480db0294002406b81460012034c07d0001019e03d800080cb01e4000405980ee0002028c073000101360378004808b01b4002403380d60012018c069000900be0338004805b0194002402b80620002014c02f0001009e0168000804b00ac000402380520002010c0270001007e0028025000d00760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb2e140850c85930b9416c833c858720c4535887e854f2d4439a8bf90e6104365ac83e307b602ac40a827c80f701ec04f825a81bb3aac17c8eac80170b0c33d82a705960b5c6a482d106fa0ddc005810d05920bdc6948d191a56336c18a80dd19ba346c2e18cae81bb32d466480dd19ba346c2fa8cbe81bb335c6628cd519d633f406e8d1086ef0ddc6728381022e33e21bec381022e0df467e8d13001634aa33dc2b91ae50b0e6c28d830cf60b0c6ba467b85ae35141e9841707630ae46b842d7876219ec1bd8d1305ae0df467f467b9a4e0dec6868d051a4a346c5ca8d1886f70b5c67d8cf9062a0b6e15d8ce085af0aec1bb8ce685770dec33d867d05ae0b6c33c82ba8cfb0c5c659467b8cc6330a33ccc810a76320a33bce33000e38d233ace6d000a39ba339ce7b106a39f2338cf1313463c52337cf7b14ea3df201ec03d1f4a176c7d1403d807a2d5a336cfc5052a3f1a1bfcfcd00123f3a1bec37719d60dfc33182c9198d0dde1be866d062e0dda336c663198919ae72f88151cc107160e28b528cd32d4457186678cae1cb2332c115030a05fa331ccbd0b0a32fa330c27b0cbb0a2c13c465b8fea21fa326c87910fe147c113827a8c93098c18f4645964629c452b46419502299c52d463f96a2195c5a88ae30f461cca31eca5d1836295a31dc73316a118d632b87328c6722fc13d4631937618be5368a5a8c3f167c28a850c8c3b04842c281c48c2716742cf825c8c1f20c45358a5a8c1b2d5c4f28c0f13cd1826301876b0a01181e4838b548c0b1cac5a846038ede1dcc24545ff85fe0bf413c45e19bd637b43bb8b50839f073c5a945df9612271456445dd937a26fc12e45db95ea2d420cac617032a1766311827a8baf03342668340884f10742138b628bab204c49945d1808e036a2e7c11d03891736421884904b9172e1f683ef04f1172605e80c104b510a61d283a304b5107e20f842916c5171e46488cf04f5065630b81950c251716102820f17661e222c6c90916a915b6244838f08fd15864f08b5689bf24cc26f89288a8f18dc31c8b648a7b28345048a07141609ec319863516c914e67ad8a0f1eb914ae08284f68a1f2d5c1f78105078513f61f28b9d07bd13ee2b085e889d31c6438a8b6489571c5c38e8b64846f23bc274421d96122d642678b52835f168c4b0403d9f463e9429e8ae716a900ce4a7894904f5009641c89cf14ad008e5cd817c8043008c0198025004200f45a941839512143a01ec03d169d05c65088a1516c900f6115852a8077141456440399392271c12e4037891621e2013cda11b69008e5398033007200940118021006e00f41408027007612ac0c18b5309f616342a6852d09fa13fc29b821d035e05c42a3825c835f16345ac8581133a14e20c1c023004212ac0138037007600cc01e8003004a2d4c27e84fb0b1a13fc5ac81af1612160411b8bed030615b44994237933a08da2e0cb0911ce203c2dfc93317da24b22b6c56d04f516f64888b54843b2d64544821c8b6f203c2c941b18362067c2f344ab89562d4a2cdcb4f03022e740bd459993fa304c50045978a0221e2283c1b70a0d16562fb86010bd5163e462858e8b272d64584849313f9162e7c782911f2113be5d6820489bf066c27744ab80660094010828109be2d3c2c68b5904560604255812116a2157c27544df8046009401b84fb004200cc01e8027050216345ac8b4f134613fc4b884df0456162a284c22b0a1116467ad8f5d1432286c13d458f8c4e26c22a4c813161215222c6cb4f023e08ac0c0458b96b2060425581210afe13aa2c4c27b0fea24422c3c341178a0cf22c1cec51da515f678f828f1e4111967d7857c843b2d64406821d0aed0a0e23282828b03238c475833c8a6314c47dc457d8a623eda2a2c54516a915ee5818af916c915de4ff8b588ae71e542d085ea8adb089c11a88748aab1e542b6426d84da15522b7c891111621e22b6c69f0381155e5958b030f862d122aac7ff16ad070636681c10d95151e34d86450d9506be0d785468aa7072c0e186c88a8f151c13d4539961214e22a7c59d0ab115360e881c90d91152e4c38971067d152628289288a8f13cc1248874895b20144984237961212b411b81af04f515161918bb9064913ce0d784f28a872d3c22a817a8a83296c6178a588a7f3d6c1f88f5c8a7b3e8c2488fa48a73204c494453790ee305c43a453392962d92298cfb305263ed2296c1b903761b22295c4cd169e06040bd8b9d152a2d64287ca731062143a294ca7310621a7c52c450591d21412288cb291689143e59a89c514bd142e5ac89c506cd14260d2820289eb25c427a4507836a1b2a282c8e704b906060c08b4e8a0706c40e1827a8a0322c44598b6489ff17a45f885e689fb261c4b8834089f71e7c5a844f995f62c145b244f787822ee41e144f592fe261c5aa8303067d13ce122827a89e324c4610892a89df093413d44df9026137a276c8a3182e2282238c47116a913ae5ac849306cd13a6476825c89cf20c452c44e5967620ec52c44e38f2a1a7c26e44df92fe261c5aa847d067d13762908a730d95136613d848b100a22a226bcb57077a0f1403e83ed04f1133e5a7811f089a05da150c2a90541021e042808715ca2d5211bc929046e24ba25ec2890c96190a25cc11f07b512d65728aca89631c3c38a8466895f) (ReplayFast.packedGroup 6 0x163e33b86728b1737c4702454f9be2382a26acdc51bb512a66e28de085ff0bfc6da428f851e364a218cd791b250ff61478d8c879b35e46c6437387fa0dcc1e684311cad0ff63358e8c86e70ff41b987071c390ff61d987051c0d0ece1d987031be50ece1d987011bb90ece1d986791b8d0ece17f866f1b6d0bfe15c83fd1b45001e3cc800709521c5c24587690fb50ae614783b31b1d0a3e1c182b91af502f64bd828f0b1d01fe14280bd010a068c03f42fd85fe22f446182fd0cc10a56474855f050a15fc2a742418f420a544be8a7d15e22d02031c24100c5088626a822083b713540ed42bb85761c2a18bc2bb1a120c5c3368d2087070aec1c186631a1500f62c5803c8d4b162c35246758cea1a923a0cf571ed51cfe7ac8f688e7b3d5c7b4473b9e6a3d1a39ccf351e891cde78184388e6b3b8c77b47339dca3bd2398cee31de91cbe7628ed48e5b3a9c75b472b9d523ada393cea91d711c8e20a8e9686b738441ad47219c260d6a38fcde91bfd1c666de8dd08017002c6d7470d801636b2385cd0907050aee38582bb19c51c2e66f8cf686ff3ef41bf44179f760dfa1e9cfbd1f810ec67dd8fc0817702ec6cb436981763652005c0bb0016366216bc3691af902ee38583b1082e0f4c05d82d71a8d1c2e1b48d808e130da46bf437f9f7e0dfa298cfb10a6100f67d0803c8d4b3e7c01e468f9f361a922c5cf790b1519d67bb858a88773dd421d46719ee610ea21ccf11087110de78784368afb3c342be86711e3115f62be8f24882b397420a44079cb6101a1e7ce59079d19ce72a83cc8cd710c433986751ca619ac73146758cea39c2339c6731cfd0d6e711835a870b38841c243799c3e0de233bce1b06e510c638384310cee38643478e288cef19dc71b47079c061c166f787039bb21c066e186799b6619be6cf83fd9b160ece15c8d768707347c18b42b98cda0ae41fe83b31a7e34741c142b9857235aa336cd070cc7337c679431398e60c4a21ecc7106250dfe21e837f0cda3f2a1bfc37f1fa510f621e86630cda3f22331c37f1fa1162e2c58f8d0cde3e0a2c5c58b1f2d10ee21d8f8b0cde3e0221dc58b1f2910e621c86711e3910e62be8f28886f10dc3388f1a886f15f47934415882a10dc3358e6a886f19d473c44158ce63a1a203c407082a19ac73444158cea39da203c6731d090f3e1e784070cd6399a203c6751ce90f3e3398e82879b0f341e7866b1cc90f3e33a8e72879b19cc740435b86b60f343478e30879b19dc71f438588760e143478e2e870b19dc71e437988720de43478e2c86f319dc71d4373886e0dcc3478e2a86e719dc71c436986d2105405d8d43079d0da615c8d6e862f0c5c20383cd070a350218bc2b91ad90c4e1bc8663062e0dcc18983690cf11bfe4e1864f0c85187e1be85cd04ba14d430f40fd8512051c08c80fc86bf0d545aa8ae106bd1bf614a8b231681139e53984e68df7268c4a883428df30a241c6810101f919f6571867c8b9f2d4c5848b0f0b9e2d6237bc0cd034208b42668151041d151e140861e8a572d5c1f7852a8a7b281c50485470a7914461448145023603f2004c0090a2113ee2d384fa8deb2c245ac8b0f09722d4a2abc0090aad1386228800906de12fc27046f38bd62f9c2f846f1840a2e9410446ef96a21cd45f48732825f0a341f78115030a041409744f789ee2d5a1edc3db16b11bb63988b508dd71cbc5a846e98e6a2d4218fc31f16a91b9e00087e88dcb278c5ab46e393f62d62370ca0316b11b7e4fe8b588dbb001441546db93f22d6236cca0116b1136e14a84da8daf243c5aa46c792162d5204ec5850139095e00082568d8b24345aa4551800615421dec3bd16ad1b0e14480fc863b0c745aa432186422d52191c32316a90c9e1938b54864b0c945aa4469850a01fa01ac281006905f60be8b4e878b0f145ab43bb87762d5a1e0c3c116ad0efe1df8b5687870f0c5ab43dd87ba2d621f2c3e516b10f8e1f18b5887c30f845ac4291852211a20bcc179169d190e1448642838f071c5a941cd839a2d4a35fc9e516ad1af64f38b568d7727a45ab46a3852a2d022acc00916890ebe3968b5086f7277c5ab42db850a156214bc00909c102ee1d780bb1a4634643148d1a81771a8c1bd8d05052e0dec68286a301760b6c67b8cdf06f2198c18b8373062619e41b48c7116ee31ca14bccf119ea0a5c16d40bb99b602ec66e46b9845a083a356cee700663ba2355cb4f028e04640bb45738a4215ca354c39304b5130600484c109c11a9e52e8c1914a919e633c8c8486f70dec686403d807a3ea2352c03d1f4d1a8e1bd8d0e862f0c5c65846638cc6330234bca7f14b90d7e5aa835f0ff6244234acf85151a3e1a179ceab05e63ab2349cee7127e3ba2348c00504f11a3e71382311c491a366fd8ddf1bad1a2e75588b71d591a2619e8b87068d113e54d844f16b11a1e08f83e28d0b2d4c0e681c507c601bc2e5468394da18f2340c8a9093e20541f0465b8916196c13d417f82fe2d3a33fcadf15b62d9233ecb5715ca2ba45aa826b077919ee1a18bbd067917d649d893716c9170e5ab826707da0f02286c34b06d60d1a1efc455026e10621c0c83f0a3221da1bec69b0d420972118c23116a50dde0d681ab04b50c560ad816d10e90be6198893f16a90bde35786b104b90b665ab838f08460ef2168c3df16b1))) (q (ReplayFast.packedGroup 6 0x82c5c8820c82a305440a9825a93871a346df8dc8919f1dd43b8827a8d8f203446746c58d8e302c36248df91ba237c12e49c1889a046c0bb49b982f22e9c0c042fd9d560bf475649b189a62ccc37849af853e0a9412d49ad96aa0d542a246299a3618a468c49ab99b6169466e430b899a0c2a4d4c9b50eba1af24d3c14b134708ac10549998f3e1b2a4c9cf5b12ae3d724c7c31306ae0bfc6c442ef85da0bbc5b1498b932225824c4cb4f0456260e08f817e85e70bcc74f8e891d1d1c5e38b8d9a93030bdc52a4979905a20cc12e482194e620824bac83114b525ce50783f916b125b65358a5e917f1fcc2b0470d933e26442c3400b86ae1c3445f8d87103625b400548bf86d2002a40dc8fb1ae91a5679589d31e590d5e1ab8b50887b1a545ac881b169d0c4e1898523087922e645c88bf16a925be78489871e0d25b616b80ba92cf02dc11988c292cb05044b1c44b0831257610d8903075d256e062882492b308d4124893092af28ac514827a88c311842268a5892ab052c0a68a568f571eac5ab495388c2113452f48038fd6200c373462d8c5a1b624a8c245044e24ca01fc03f0069251e32586ca927f2d5c13d876f0fee092c43f47c98c4614743e4893597ca17aa0cac6250c4e2d92027c27b0a5e0652010c021009e00d2497cb5716a203ec08386550ede07a431d492d889a1062490c8131409246e5a7811f115222ac29d846102ed09565ac8a7f04aa1b823cdc79b0f4a14023edc52114e60df40e0460184c6245a121c879048621da2cac5f70c021f6c2ca4919969e016c5a7845d023e05240bb41c3875e070c37647df96a21e7c3ef491784ea095a132cb5704ca29ac2b04915808600d2316c23f0db51206240847e8c5718b43158b6485eb0bd413c4911893a11fa04cc09900fd020604a8080907b106c5b14829845620f2004cb050011066e49488291266066c13d490f8b0a0712486cf651ece14fc7a48f4e92170a9414f88c892133d3c7b041979b36065c6ce49079b120f32482c48f09b50c5e7668edb1dd90aee5a886eb17ea1bb208bc2bb022e0c5a481c65716a123fe6cd87131b3923f67ad8a2b1eb923ee6cd818d1b391fb645e849d11210b465ac82d117760f8a3e7c51f0f9e1fb247ccb510436220c32881cb0da123d632887130da123ce49e8579125d23c645a87ec91df273c4674009951e0022476ca7314ad236e5a886510f3218ea467c7ef0dcd23362308b4e91970ac4155825a919306840d1825a918f229460888a6918b14bc45248c3842a04cc10348c19d923b3240ccb591e9614fc39e8f531eca206245fce4f04da394245ecb0909462d6245dc26304b522e672787fd1ca10fa61f583e8914724cc0cd892891370fac44a48998ff627aa44ac21904262d8a448cacf185e2b32444c655141a0dea443c21b0c6a2d42441cb510436194431d486b839218ea42fcedf1de102060408468909b3bc477f484b846620f60a582029057016c3aa427784ee095a414c805126609244554827891609ec40288aa904b0d5419f415d8d960574368482394ce29c45b2482186fa295a40fc37d0d9520764098a8911550be617c827890373e142308f86903319d433885310d1e0ec4232841687d30fa45b14445888a2d6240bc343177e0cfa408cdc91bbd1ffe38d86c88fdb147c3f347e994e621e23f3ca730fcb21e4605887a8fc7158c16d42c3891609ec3fb82c28fc315a448947df8ca20eba222c3e9088a0f8a3eec46704f6201449947b58a3a21e43da816d0fb72f942f747d98abe0b6a3ebc0c506aa0d0a3eac56103921aea3e9c203174608223e8c51f10f21f3e0b786cc8a27144c16547cd8ca21bbc0e58b530da20acc28447cb90ee059c43f458996aa11c423385690b111f2628e86230bdd1f1e5ab8a6b13661eba30cc6210af218623e2c42507bd1f065aa87fb15e616323dfc52114f221da3dec57f05b510fe21f84188f7325fc29087b88f77188c28147b98ad61e7c2f447b78426088c104449195ee12445aa47b582da059c2f5419f875e067c31d47b38c4215942f647af96ae1d743b740c396ae195c53d86bc817f02fc061825a8eef1e3c3c987888c6718cc3b887750f5d18ce3b687750eee1dc43198b648f5f230413d444f889e115445047ad8352069c38047ab8caa28ac1bd47a9834a1d7a3d1ca810f3b299452f475989121d623cbc517059504f609e825a8b3316645ac47938d3a1a6412e478d8a320b2a3c5c38d0716096a3c1c11b0d851dee2b386210bd91de613d848b100e22aa3b7cb570d761af43fb865504f5091e35e82470ac11dae4db89b904b91d9e3f886e68ecb1e3c34f87888ec72d542b486ed03661b123b0c49109122b3a3afc0c50bb503f60d080fc8ebb282c506827a8eb711bc3ac4023969e008c0bd475989222b2a354c3910d5108a6114823b16c51d5e12f82568eab00fc061813500691d4e0d28b528ea306a40d3825a8e9f098c12b474d82321b0a3a5c3a1073e096a3a4c185031209e23a3c69f14e618f23a2c3970e87122423f470b90ce21bc2b045db84560854099820e89fb13f45ac44918bb612445ab46838d3e1a0a383cae113762b2a382c041029e00d2381c5b105b51c0615a82b704b519e64e089c304b919de4e0867390161b9a337cecb1db919b67658ed88cd73abc75f46639d163a72330ce8b1d41) (q (ReplayFast.packedGroup 6 0x25825b5c5cb09ed2da64e28a8914bd2d9e211841896c31bb41d785e70256140a4afc95f01a60cfa022cb510ad601125afc22b0405032e0658057006911e623c836289b7121c26d4b5d898e2d225adc6e5048e07a413d406780b2019c0e243e7823e0f9a5a6cae511aa2b324b9c5a10f221e221fbc3f712e609e25a5c8cf16a12d264d38b8510512d1e6cd871b1b392d166fb8dbf09a92a2e0ae8a8b0da128065ac86db184a1b8a17acf5b1eba286c50040dd9d563ab406e82f496871b4c5ee86d08cb319645a84b4196a2158c1d74b3f91e61f7259ec00504f52cee39c83cc966b2d6408f8a2a9657233454484b8964b053428445c79d56171c7564b2196b2117425c4b1f91d62b2258ec49109122b4258dcb4f0456052c26746398c7214742f34b179c2e1e9c70a40bb817636246c84a019eb628047ae48cd919a2a245ac4b1596a22b8c1d74b138b561e5a587c30310492c365ab86570ff60dee1bd8c250ac12c2e26680c50b0d11ae248846b15a102a605280a9064902b605880ad064912e65ac849d09711b965ab86e5181a1af2583cb4f026e05da581c5b10b6a0972580c18b030e2d8a57fc929183a24aa57eca5f180a295255dc4cd0296083a022cb5115ca1e7c55d402d805a01140bc4af9818a0854277c4ef040d250e2d087888a67250c2994af788ce09ec40489328a8f03a42a3439b87360e74553454786fa151a4f1c5150be11c7e38f8de31bad251e5ab8ae30ac122e65a88ae3033d06762f5819d0bd11f362d885b506351ce668289ab022d149641f88b3150214d4463403f807e0a0401a825d0a4a251a34ac7cd16a11a163428b58887310e434a43cf88721ce21bcc379079d0da61b48da8817702ec6d5469593c61a5220ac9e31e85101e20388b9082a3a6257ac4071d292bc62038e92886f3c0421b4aa7819e2a9a251c4a316a51e9e3d38b50954703ec55147e381d61f8a39dc0ed0e7526a64d48b5691f3085447c47638ec62d42300c2ab060218021b1c36316b126162158984939b2d4c58488bd1399086e10a821b12061b42363c82d0d8d27060a389c0955f085410d89030d9523be41c88ee84cb098c13247a9884629d434f863c8e0b13243d440c38846030a33bc8e70ced1c0e2b1870285530aa4382468796b2127434342ad855a2aba21fc8e5087d28062008a008f070e743c146c58d8a2d524dcc9b9169d00264cd80088e2f1c5c6ce443186ae10c2569cb0915a52bbe539824295db1fec535887695d72d5c570824695d32b945674ae787360e7412d4add8422107a56cc51d10f92b5e2148256957b1fec57989129577192c1d74ab996122d6255bcb510ad62ac63cf8668955f0e6c48b44b59dfe10da0f0c9d10969077e0ef81e1067d2a8e5518b56955b0524555c05b00692aa63c5860104b52a9e068825a954b0dbc261834681b7031406d4aa38eba19543724aa18a2a25ba54fc64f0c850d9e4e28a8906cd1a8e57886a2953b0efc1e2865914ea1b2a54dc1a512210e561ca839704b51d163a18745072a096a53dcb5714f625bc35085dc953329ec5ab4a95819e11a23dfc7fb0f7d163e2c78738952714e45ac4337866e1a4c5aa49e59dda15f64f28efd0af928865108f5c9523366c2558d9c951b17b45ec85ee9517074413d43379dce0cdc774484d9dbe213421b4a859d562f0c7564a8396c6111c0c5817a945b2d3c0a58a2c94fb0d445aa449189222d421b1ca8906c504ee09d813f04b529ee32b8a6d0ac11f8e22f87e281eb0fa407880f50b9502be057827894ef377c6fa49998a422662538c0cf0e0119963328b4e94cb0f6c05583e294972384472825c94932d5c57189a89477010451d483d884220f2523c20b170a080a51fc25f058d28ee12d85c9006928d628a82ca946337ac4678dec94030fc41ff8b5904f228645004a2f93c63d02516c45502ed28ae5ac844d07b528a65ac844d07c50fde1fb8a0f16b1288e5aa826914451e0e0a38782944b0ba41904a2396aa0c9c5be8320942328445ab4a1f8f222d4250ec7910ad617a250acae515a927de4fb8b4e94231b945fb86ba94072b941d74a01800609ea4ffc80f0dcd27f65718ad482fb2d3c0be8b7902fd27ee5398a6093f329ac49f45d5932217524fbc05313eb08e40bb49f396122d644ef8b5293e31a2c75849e9893a22f456849e786aa0c1c40b443f8b661ef220dc41b087d176631085d889332b8c24c826b16ad044608886c2930b108c5ab865714f61b2a4b7c65714da1b2a40cc44310491d9e2da869d0a6a1e32046c091011a05ea39dc6790ecd1cde4bd898516c91c2613689790dcd10f621e88188b1f25bc39b457d92de15f21abc3570e110dce45c858e86270d5c45c831306e63a821e7c8b9079d101e45c84068e4722e4391436986ae0da216bc35705ad0a3e1898357051d02ee1ab80ba87fb0c4c1ab83fc87670c4c1ab83b31c090bfe1ab831305fd0ae61ab831305710e0e1ab83130705045e1ab8313022d1c6600587188ceb10f433a403d887a00f2352c43d0d4910ee21e843a8ce310f433846958d2a1cea39cc6950e7110de4b78436887325bc782843893cb1a5479849e38d2a3cca3fec5a70b560972224c9850d4509b63fe826d16a908f6250844906ea08f425f829693c3169c2d5831a93bf047436149db828a052412d49cd96b2083608f81cc82a7) (ReplayFast.packedGroup 6 0x101e390840686b70d6c20347238e421c8a298c35b0e450f4e29883d2876314c41d8472f979a1cba5f6cbcd1da12f465e68ece86d30da45e840bb81762f421c2ce0f07092f3e6d38bce953b2e5c54e458d8b1a2d52551ca8917ed19ce469867288f3127423c495f89a6257a2a3c0e10a8d27060838aa28fc703843f1470981da03dc384473b81d21cea3e0c387026e1094496475b93a61d6a10fc7a7043d0e5e1cb8bec82db1f045aa415b82b605b2014c029133e00ac4cb85868c030e2c300476790661d9a477c9c1169d0ece46e88ee80bf14ec02f427d902a09f21b9c3b306e5306601c8c188db30ffc3a4457786060d5440b41c996b2197c2bb81c90db12ed65ac8a0d0cbe15da137c26f04ad04d615281348353069c0d489ae8c3b2d642bb86e11632187209ac135176930a60e2806f0399153e6fa854e968b375c5a24c279dae3b6a612c30306c1308e4c8881c9787204c5e14c1f824a097260dc3550886205a4b0c99512c12f766f58ded0bc22f7260ccb8117d60972537c02709510ece6df83b2835f2cc441d8995035d07c60f881fb03891e9618d8bc6887b28bc21e476393a60e245e3445788ae070c3b14449964629bc3d28448982f26bc48a49678bb2184c2f747398e720e0c4b38cf0972f2d5c1e28b97077d211e0988846978f2ccc5f144a596a212943cd86ec9733134c2648ae5159519760ca887c8b17162c1b945919eb63d742c8840107fe1972403cb59100e2e6437041d39bd637b40e98bc6982b2d6450588070dc12fb60988bec862f0c5c2be4c1387fe0f120ebcdeb1bda28c40eb81d30d212f4e20a8f528b172b842c54a13942606522f6c5ed0bd127c64f88bd298233a7c6034b9984962e62079c0f301e90fde7068384815f3d6c1fb8f5c809b01340574c0f9b4a2f3a605ca59184e2952603ceb117a530165728aca8cb725fc32d4a5f94b6302452f4bfb90622fea600c0271b952b8601384d48b1b2b842c6457b8af62b521bcce0906f125b64d9896c97ff0ffc20082788c1f26cc307465b8916196a5fec51d10f12fee4d98bfb151230244b64bfb9512183a36ec467104e09ec2458c110fea1b724abcf5b12ae3d72154c481112902d602b80b505510b2e581825d0a6a0b2a5fbc9c516662fbe34f89fa8c8f191c32f86d897db069c42346038c0612924b0c9691076258250ac25d0e0715fc381466b938a2ccc5848a148cc7198c3354beb8fde27fa5f3c93d0d892f8e5728aca978717345e14bb9902617345dc466796a22bcc3334be19bd60c546f647638ec609ea5efc22d019a080a5d9cb3f04b927ee41889fa967f0a0430f4af78a4229cc0e0440f933a2cfa201cb4f11aa1024201840d081e102c4668ba7125a11545ac8b0910260d8c37081bf133a23cc409899d15ee14bc27643c1878a0f042488bb2909703344254bdd8eda2d925ecc5d90de517b60ad85ec869b0db41a6834097af119c49846738fe619ca3e0c56b0f812f563d389a6978f0c5413c49a194d620c4530455993421562027c103009d16363fd858c93532d5c07d81070caa26a25ccc23f131d196e3f2851d0cb52c5e5e3827a8903125424042238422088c10549ab8256179a4c7c8a717c222aa112c211044a082a347c5350f2d1196347846491b336c44d5898e887b2e6421e466b91b219aa189cdb113562c5c189472f91b21cba2c1c8d90b050a3e4d5828e87fb26ac1fe43b3935636c41d942ff935636c417f41179356045a013cdb1004d1c666d88718801736c40058dbd1ba514c65cc853088cb2e642324bd391b23b025e8cdb11b752f3e6d88db8979b23647614097812e071a5e4c2f714c11f064bf87c0978f201c5e3877894a7294c5278788978f2f844534bc58bf617f44504bc3933a2f0629a88a0977b14742a84bbb8a76231a304c8130dc1129630484a50a0111c60e18470971b0cfc5c68346977314d44ce844e8d870dc4066833c820304043614bb58086032a5d9c659075d043e08786c297632ce42d78788975716844ce8619009d2e9e4e989c5125a2d623afc8c90ebd255e1fb828b12ad149e32789468a27149c289454f8a9e0de25d1c53b02ed2e7653589bb14ad2e6e4dd896c950b2a1474d4b9997322d647d58b191f592e667d584a31f59236675d8b991d76236475e4b9996aa0c1c75e468d9bca1a325cacb51115e22d424585650a07140c43e49c396662714568487d8bda2f6c2f8486b83d221aa18ac1d716a505b618a816d183221f2281c3af0a061bb2423c1010e9921066eb8de313850d965178f5285b32104423825c808f0d94023414396ae09ac16c413d828604f25c9c58b06e5011e02382c694232d5c5058a10877709ac1dd4b919bd6074c6f64b8f845a03343e94b8b868a2f041a14b49899a2d225c4c25d14961b9a5c3c5cd118d29f647588e311aa29f41a24b8592e2261c1a342b99356341431482b8870726ac1c14b459b96377c5a24b8395e23a8a303cb5512fe15ac3034b81907220fc12e4b7f96ae29ac35d43838c520e0a5bec34717220d125bcc5650c091b6635786428aef15dc60a86d886d70dac1a7834096ef2d5c13c826909ad2dd61bc8df51c112dce045827880eb0c7c03a832696df2d542b58b6e96e3047437c4379962e0de21b9cb1706e50e1658b83848e432c5c390435b962e0d6a5b7cb5515ca16325b6c5a312e2)))) (q (q (ReplayFast.packedGroup 6 0x1341934ab196ae195c5718246864b0c941748ab116a12b5e56b825a9903195c57186bc98ff09cc59048ed8d3e23b262ecc5d16a11bce5988a89108a2bf22f8c6f30be217ac1748987063d31f67748ee70f321e844a6c945129a2d9263dc7f113fd15de062857689af25c43e4438196b20e0413c426796ae09e413384d697e72fcc1bc4c5196b209e42e58c5098f33bbc2be4a0394062d4263bc19d0915251e32b894698eb0614089817e98e72d3c09b8455113521ae0cf886b04f5139626584e5095f30ac52b41ad8b921f4c0d684ae98e3276c5554c61969e04cc6304c5586ae2d3c6c48d9118a912be10a84ae98df01ac038832098db26444228813114131ae03c8073064131a62d2833c80b30164032833c983317341654bf387060d5c6c88c0f16891b562908a790da92e8e5a7817f14ca1d2259aca6d14ad2c3617480850d89159e4bf856695b322d456c49658ad21bb24acc37506da2c022e3c25b0e02032a2bace890b8d065e2ba82da8323366c6ce8b4f032e0642484cb3111c6177a482c83115121d4a0d7c97111c606ba44dc18900aa008a43acaa711922d7a3a9c813133a2282390cb4f133a08ac5d188a0886710cc48246ef8976130c5b146eb86062c7a2e2c83114ea10945b445b996a22b8c37545b5845a23243e945b1884a259201fc2af007d13065868b56807f2ccc01f8b510982274c46a8be2898300fc5a88b33098223545f944c198d22d6401f8b511666235457484a3029611545a9822b023e2cd4267827500aa016c46486848703172c13983e4862325fc29085e685531484366417b91ea05ea01fc5b918d20e3c5998455098a1a7c3e2814b08320e04634803f16a22d4c15483110cd50aa626280c506d60e3c344836f05510e06211897f0a4229d42b98943121217e42fe87f510ea23544ac430d86de126c260403f807e31a41c784c50296106c22a869f16662d645a8878f0ea603145a985c506d61a1c270889a807f31a422a838f098a052c20c8a750d3e16d42d88b510f1e0e043778311061a00fc07b8c188ddf13142dd836b18d20e3c344836f05522d4a1c0c4c518d21a7c5a8878f0b6216d422a838f0296106453a838116b21c846358311007e20e45a9831b0ddd31ae634838f098a16ec1b5868906de0aa45a945979062165a62cc23118b116e646885b898d32d443c78b570ad6199a508cb570ff2284222cc4590389319e13a86f48c1b2d5c53689b30c193196089827898c709cc1ee4c61960205fa62fc0bf067d31762b186668ca723fc5a3827a8c1b2d5c3298a0d0c19316e32c874c8b132b942c448bd927622f23dfc97f0f7d2c365798b0c97b31fcc54c49098b421e540e08bd88ddf1fbc48486e683972d4432886d103961bba5fbca8b0d792f663ca8bd887030abc1c04b0d96ae29e45864bf395ca2fda30ac61b17e6185229bc97f0a4214da4a1c7951285313e2c28930985b2d6408f8a289577052c55d4bb7828e096c02d84ce9577133420c4191832209e250aca6d137615821fac585102a24c21f9c3f507e62d8a45ec93708ce147c6274381899a0e020c7c18f16c50e061c08b3311aa22f44e98be316a122f650a845516662d4c1c088d50bbe2d6408f8abb117a0b441d5814b08312aee1c088d5159e2b945a84a1587022d5c46a89bb178e2d42270c4a1047613821c0c2af16a209b41c089d3071e2d5c5798a98870313141c049698472133a484c9ff102a2c82304c6ef0da20574304438188aa316c1c08bb70296106243bcb591e9614fc4844381870229cc4b4826d1076148443b438198b611541c08bb7029610621c0cc5b0d3e1f145a8878f04da29cc4cc897f0a42194432586cd10ea05bc4bf85210f1e0e04616845f09f603142bb86d78b12119c36b403f86221c0c50a8289061e02fc02d803e855303140a5822b034a106c1548aba942b117c50a4c5b96ae2d443c7856b0ccd051e0a7814698b304840bb4c578e2217d262ac90718a7206c6074c51822a28a2627c4e90d9928865108f5a989b0dbc1a0457f8afe24a2625cb53093a047c0e24c49893a0f9a106cb53093a083253bca7706f1311e21583de920f10c44838bce988b124c4ff4c43902a24a2620cb59022a0fbc1684147828e096a616c52114e62e0443b4bc9906229ac4d98bc88d8f272c3634bf7959e30b456542c59bea0e12097c12f04f10b0616082c5067d1e1e5788bf68f0b1e143c38a54987f147431185ea943b16ac50e4c1d831a15425d8c51d0bd5181e60e860691873acc3974663818a230a2e3ce9b0d16198a1a7c34f06da0d0a06ec0dd0516171a5b7c34f07d1196e418865a9393110c4e4472185561c821e9c97f16dd0dfe1e9837e92c31e445d845b9967216e44b0493d927a2d42203c385080d2c5e2458b1697cf15a45f34c3d89161de4297849e886f3bb421b4c3b954e142261cc5d910f930de0a08af8986b2bd4751493d8ad61e440e147e1927a1f82619c1cb04f5159e2b3893d12251dae12e876b0c9e1582304c1cb08cd105e5ac8b090c110ec61d88416943b25fc28b8a1c8ce726f43394c31822e0f325fbcea317d33acc5e84bcd9dae19b24e4c3511719268e09989a28767202c1d946619dc23bc218ac6610d16301a04bc315012e2d4a36bcbe90dad245e49e8930895f04ec2574721861a245a323c9c90c8d1a3e419859f0d1d) (q (ReplayFast.packedGroup 6 0x1a3c12e404991d20124473825d0502187a024c8e316a6034c02488eb11aa2d5461082891eda0abc0d98b4f0456052c64b84cd106201f44ce8a2d0a76016c17282c905c221d46348b85193609545a8426586fa29cc64c425596ae29ac4e88f6d0f6a2b8c327824704ca02c415689a916b1034e5a78b5311d230844738f6d106201f412a84cd04560ce40698b1b0a76102c23989d1094e1f040c68b5116ae29ac571864f048e1af4219892f03d211ba219cb510bb21e7c21944a786fa29cc64c8b5088e7239c474825d1eda2d4c41880d3163614ec2a3446f97ca16e2227c8b50aa110ce5a88ae3117221ac2458bbc88173db40a584cd056a0adc43a82890c3d034e7b68b4f04aa052c2668b5311d2239c5ac80d3056a0adc43a828917860972069cb5118422d644e2836310623db447588e3099a2a244ce8417037e207424588af11aa2d540d9856501a63db447588e311aa2d540d98c2116b227141b18a89082e06fc418899d103a122c2b288e711d22d4c5a7807d1026052c390844f115e261c54489c506fa1e7c29089fb15662d82069c33f01a617643cf887c878b06dc60f43399eda2d3c0a5817f0302113429d899d16b2204c22742558092239c46a88eb11c630844748b5104aa1e3c53982f70a421b2c3258c18865714ec26743238e361b32190c78f130e0d5464c85210ffa31dc43c425585ee2ccc5a98b4f00fa20c47b6813704aa0f14226822b06422d4c7b68b4f026e133c29d844d05ee2ccc03e8b55064612444dd89a108d62b44544846f08e630a45d1432396ae2c74589831a86430cac4dd8a6b13422b8c5448ad113d213141cc89110d0e1eb45d1807900d61f0414583230642261c13687cb0f5624fa195cb531eda2d3c09b84cf0a7606140c4883116aa2d5c212838716ee0a2c1958a89118e122c3238b1304b90cae5aa8b4f03123db45ab8425030a0e1c5bb8b53089a061c17b83390942125c477807306562d545a784a1092e01cc25b816508650cae580832b0a8a020c3808aba86730e1c2268b5507c601e403585450bfe12fc3e08339052d0f165a782f700fa2d545ac89c515120d8c20b881315123db45a78137106208ac20583550789102e3c881bf1eda2ccc41889c51512298440986190b761ff40da84a710623db4206840b0a961c3440e8863091615940d886e8894f2c1c29d88c709da122c4cd8565094d18664188325133a2072039c35306962c02035c07300d6071a03cc07900e2071a2ffc35306960fa228ac269172d0f160628b8b133e228429d8177081a102c19f432590c6122c42e819c84ab3db45a7813700fa20c412a8f6d169e04dc226898884ab2d64409822b02fe060429d899d089d01f67b68121023e142c51e836280932d4c5a7822b04aa239c474807d0092238c46a8c2111d62d3c7b6842b04ba26ec1518b5506a20c2c5be824316b22f0c7b6836305ca0c9217ccee9066e0be2192c1211459095602488e711d201f412a42eb924a249c30d425586fa097428a823516a101f647388d511d6238c61088e900922d3c03e8f6d05462d541a8830b16fa09545a882f716662d541448aa704be267c06780d113763db4151835115c6193c3c88ad108522b5c40a82eb1eda0a8c215824315762d644668bc885d70bac1928579129e13c212ac8d516aa238c7b688eb05462d4c0d98c210092095403e89bb16a22b8c32783c5034a2b4451b879f0d7a091c435870b187d0f165a8864f15c62d547b68b4f0456052c15181b3099a26ec10587a70c76067c535870b19210bae4dd8a6d19022ac4545425596aa3db42d2830a8163176413d85790c3501f65a788d511d6238c4748f6d08460a8c5aa80b101ca0a0418580cf0d5201f2058c8d500922e344718c2111d61414418828916aa3db421189bb05460d44266830b01a2033c0698b7d0296326c12186a9133e106440a8b59119a115450086e1089e2ed440381b7036a275c50389d50a5e09ec53085790c322c8c59480b083d7167c58985fb10f906ce266895a80932e344718f6d054623545aa8351184223ac5ab84230616034406780d316fa1aa44cf8c9f00922c8c5948ab3149e290c5a7824315762d6422a881d0ea6201c0aa888504aa0d8c20b8535037e141413d81b50af21864058c4f10a6606cc0f5863a80fb3db41218abb17722d62024c8e911aa2d544718b571eda23ac18582a3193e0d445be899f01a2033c354826b08462d4c61088e7163a0ef419383c500ea196403e80b104f20bac163804906fa29cc4cc8b5085d73db42ff82eb006220c440e8b591635327e7b68423054627145ac8243169d2e364718f6d054623545aa835111d613345c64c9d8f2a14843654243829613341cd892c81eb09745c086130a2e090c2ec85ea81e703d407980ef0b9508d63cf896e844f089c11a887a993729c406780d1154e1aa43a74c998c96266264bc4cd192d15be2d587970a2e15ba477c28911de09743fe853b0f2d16c61c384cd055e16c264bc2af0d85325605680a907c1324e5aa8355010a0c7a161c48b10622ff41614c9196ae193c57187c916b5323e3e4827a991b2f6c43d4c8b8cb213da589c83f05ee2c4a644c22d1192080a5e1ca89178531fe63f8b5898cb008c0bf805518c91bce4e286f2990f05fc0178176895f12bc52c4c8598b22e865d08178990704840bb404d80ea) (ReplayFast.packedGroup 6 0x45998333133a20c441582f704ba09343c485fd16a61ec43e182e916a20c7c1328565130e1f240e4899d10622a245408b591236244445885f883931a9c41387c1039117f600082f7105620c4599878910fa2d4c3d887c3178a189c5448a8116b2244430c867f16a117ee14a8b508bf319fc30c424d8f222d420e7c1cf049915ce4e8831b0a0a1ef2199c26f16a20a5418d426f8922122430c41b5836a2d420eac42308aa10620dac791036a2ccc42e85bb018a21f4174855f03aa2d3c0fe81f9049a073a0eac1d5130e15ca126c4e30cb2275a0eac0cf01a22d54221824d154e075458e864884b32d542468333063906d653981b4849b2a9c3008ab8839f211c5a941b5849a03440da86270c4a2ccc42e8b55040207f40fc81ef0bf62a9c22182630c0209bc13b8b59138a2c245a787c50d2e29744668a870f3a2d443c889730cfe2c742fc85fd18d631bc03a892b039e261c09086fd0dbe09640ca479d969e1d243ce8b528bf72d4c4238b4e849b06d40fc86b10d5e2d3c5a8829504ba0004553884716a506d65a987950d3e2ccc42e8b5503fa07e42dd84e3067219642ec8789169e17e42fd85fd0e9a2a9c00082630602180413b86ff16b213c44e28b09049a24a436f81b50a091a6634c8c988927124c44d44038846100c20c49df8a421b2a42ec0c510b9275e3a68b5293ab12c462b485d90ba2d424dbc51715d913ee27d831a934b205406941bd96a6047c342410f81fe043a0dcc1b9037926864fc8b568f7f2d5c1348c12837b06f431d445197c21142374cc030d9102d608b83831a0a02d4678414f969e053c02b86e88f7320c43df474386061d0a316c7b90f3e15ac5f8831088a328c45a98003172209e2186cb5713662a62117c22f08a20c322e3c8d513ce2d520e3c9c70c59030606080410b8d01de5a7817f16f60602036c06d00ee071a016cb4f08b6047c016499b853231324cbc69f05662d7c5a74969937625a24c1cb5915123052064c6ad000600ea063cb5115ca15ac376408f811e031c0648b62822b0bac08a827893032d5c32b8a6d128e0df45fb46f7932e20bc5b646b9899a1ae437b81a30e0220621e0cb5704d20fb41e046798cf225a6571861892b70adc15a895b0e0114ae295851492b7046c080495185462aea469ca7911a505ce45a849e8203096c3548100820b0614082817288db12442368ad0918b22d4462494796ae195c53682469283276c284493f96b22a2420b4927939a24a2492c9c515122952477c9c51512260246ec1bf04f50f661ec817691a7251c5ab489b96122b22444c57d179a3bba23dc47b15911a7634e878c910b1eb42b2848a8ce7210c339488196ae0e2428acb5704f2172c28a487f8fea2202431cb33063623b242ec5a10f7120ae4e7831b0a6a1bfa2abca970aad1f2e5ab84250a5500a629d80291141155e4d285568f6b2d3c22689828f5b323443f457191be2f8a2aec5050bbd0b6e2ae857105b51eae09b892c8947128c58c8b588f2f20cc3cb44c1871e0e645ac84c116a108163d3879104090c861a8832086d30da46cd80bb05ae35d45d48d9c8f3b31945a7476b976e2d3a36bc6d716a91c863b58b568b8f00446384147828e171a17fc2ff17e51c2e0768c4484cb03dc132470381c22f0a37fc0e116251bee6408b568dd325a45a746c791362d3a344c9b718f519f614d8c468cd722245ab464397ce2d521e9c3d316a918b64698bea8743235433541a78742069c4ef461995a2308456545ff856220aa2c0c8dd0d8d112656f84488af7235c38142f9930e1bea01dc2f91dcd007e0d28222803703a407b8b090075006600d80190321007600f801d0321156e5a781331311155611881c487771244572867d16aa2f2c1dd454594fe1e72289c093013e0f6a21ecb571e7210f225fca89134112de5448bc8894f19fc2bd41978ab6065a219cb57136a2b8c3d743e596a2195c3cf8b1487c3254413d428d851a1ab2175c17f190e2dca12bc5d905d502f64a0898d017907ae0ae886a83ab271418d89bb16b20a045548b5681a72d641f28b9f07c101f62668c3680932d4c47488e71eda2d3c024807d026e129c7b684cd00922d446108f6d169e034c47182af00fa23ac46a8b5516a623a447382f703d610cc282825716ae016c02e853b0f82102c5ac864703aa0484325864283ab23ac47188d516aa0abc2868b5318e62d3c09b84550b4208ac0d980cf034631d40bf88170b02152c1a9899f06de1f2458080b1000a09e40ea8095039d129e4e28b5906362d3c7b68b1304560caa12bc28916663db41578b4f14d62b8c54f864f15a2131423981210a762d3c09b84550d7a158412381bf04da129c15783550d12317c16e83a304ad129e2d087910bb208ac43e817f0aca063413d851d187e21542a84473871e1f12219c53b162507ae0248b511eda2d3c03e813711d2239c17b8b3301a6115447182af16a623545aa8c2111d616843c8897304561f0c62c84cf0d5613340d98b5908663db417b8b330f2213344b985a1055e0a0441f8517162607ac28985fb0aca17ac2a580cf08162d5c57187c68867141432186ff0c8e2d5c3e28391071e2a9c568854b15be1ca456d87c90f6621f413d819514fe18b2205c6a90f890ce653985210aa9095617b825d17022c0c3c6407d91d2239c02482f700fa29cc64c8b5080fb))) (q (q (ReplayFast.packedGroup 6 0x29842a388cd1576126426682a3035e175c4e480e70d5512665aa84c10ae111d66c4836914062c845a2840686b736443248c0e81ab36241b485f30d3e38043b985f30d3e38046c4836912da0d6c1fb8b530d361e7c6c483691b7e373442086b3109a035414a8b8081ab2d545a786a10d36032c05b8359035e1ce42698505169e1a8434f80cb046602dc1ac82b316aa0a541be831b00022bf44648c89119a054c264847501aa19e42ef8acb16ae2d6424c811f190e04723b9cd05022e31545018dcf06b60fdc42047398d3e0acc4cb84ef1912242c18081de8d671ad43598d751b3a0b5c35d45f3906223b4700879f0a4229cc6c4836900162d3c2a08b7316ee2ca461784d316de315408b87391a0a35d457b8c990d9a032c16b82511b22303c38b8b470be6184c4008a311b7e373438f835b07ee37e46f18dd68be72dec3cf8521100209ec2ec85650be625ec39b867f0ee52dee14a861e96ef29cc52b8295150d1dce3b986ec96e723b45398b7314e6295c4e8868f0a092dce5a784d30d1e2dbc62a8739193214125b7ce011b120da45018dcf06b60fdc42048ed90620a54599882b11d9170e2e1874896c31c7c5b049079c020d5c05d8d75120e280c6e7835b07ee21025b6c3f706b52d86531835a823b2d4c180830516b2110c3c588c9023a1a12424ca7310912cfe59989fa90932cc441d8a568baf0a8c2eb4535909214d2065c04102920a940654b2b822e0d5a590cdcf1b961a32341cb3313761a0a29ac5350a8d2c761cc87aa8c932f8400c8b470c91280e0058dcf0e3d041621a810492db002c38f8dbf1b991be6544896c8237046c37c49ff96a221362b58a02887b3ce4399858f109a10f211dc8cd081a1502079c19d0672185c13d402d81e62d3c5a9823b023e00b403685ca9087210c4ff49ab825226aa58cc5cb17fe24fa589cb4f04620484642419b82aa066a259cb8111d90d0e2648576827b191c12e410189660d4c1a14095827a0402041c083012a0c140d18a94852f128414b4b1196562d3a583cb4f045606940a58ab884732d3c22e811f15de08e402e8ba08e1703dc282870a9383147c366443396ae2b8c4da843304f630344e0415582aa22820cec52103392c0e47d8b4e8fd32e043f4456788be159a2b8cb51008a15c21b0c013001a110c1b04aef969e017422e89e88a4f149c5c04ae98f9210ca56ccb5904ea2c82317c9b30c5d1ba64bf8ad88d9f1ba4367432f865e0ca458048a58546131420c485390a621844524ad18536052c0ea493591922dc412d45ef926a17ba55ccb4f16a62d6422680aa84131e9c3c7820889a30ec4268837e9567042c5a54a2d969e0174516463596a21e7c31a4ab1919a11346054aa991aa2ba254bcba102ed2a1e4e7831b13a22cfa534c137174e10944dd8b5688b3128c22c48018fd620043734a6390820fda089cb4f0266044a23ac4a308ea2b2252ec8390d11287e4ed8b5e930f261c40b4a0b96a62d641cc80aa85cf14ec17384ec940f044c5a74a01833a1d723bdcb5712fe1fec3bd8c3f0faa09ea293c52716ad0a36146803a81572d3c5ac8687097202ac03746fd8dfa3b9a395cb5904e60fb406947278e4e1cac5428ea293fb0e0c1e648ab823e22aa4fac831104d27a65a7811f13e923965ab87f71416166235dcd91181d166635d8b5681ff0e3407f4469810a11a20e8c1a5134506ee0dd81d10b31223e1c48a9a8dc72c2446a8ad486f70dec5ab435d86ba2dba30dcb590dbe30ac37146178a422bba088c29b022115566f18df8855329cc15445339d361a2c608404f81f2013a25bc56b0be5013e07d804e87b3176447243d787ae0f6220bc6170c3616142aa418596ae26cc3ae827b0fee2dfa089c113030a01da0fec55f130105ce4188c3c822b14bc0b9406f96a6047c643820d189601bc08a41ef83de06d45ab89bb14da2ac45a841ef819a06d45ab8b3316a62d3c25b841703fa07e40f78bab0bb21dfc3d887c313fa26744dd8b33023e161430a853b0d7e14bc4f484cf14ba09ec4478a6914c614cc27849fd989625a45a849f996a6047c62581c509462b224f4c11f0a761afc2678c0a896f2ccc0da8b5716b226cc4f488e911ce12da4f4cb09036a2d5c4fe8b5091cb1e442fc424b84961eb2455c8e5169d05560aa88aa91cb11740bb48c18a421b223b8c693118115fe472857e882f06d45ab841713d22d3c0da8b5703f207bc5998a1f16a22b8c4b4863b0ee2083220bcb59141a26cc544841693d306d45ab865516a1279e5998b9c93af0dbc63049638a760484516492b933a207242ec18d13111f165c08a5688c7126c23182968d7f14ec46681768d771aec5fc86be84af202412b47bd94ea1eba2accb110f862a1c2ac479d9722032237ec94d1dd106d606781b513a60344354878b16b22ccc37e88e911ce0bdc54486a68dfb1e2c5ac8b33072a274c44d446b894611aa34bc69f12851a4653f86e08c932e443488a308bfb2b6c57d88908bf7272c40687088bf3159443e45bb8f26093653c86571331073e56d84aa836b06d4358868e836b2d440da80cf106a07f40fc8295169e073c38088628223108c4b140ff81fe0442100c4231259064e0c98b6283931ac434741b581a221745aa81fd03f22d3c0e7869f08861a3c2dd81f910ba03142fd81b5040207f40f781cf154e2d543a7881504c6) (ReplayFast.packedGroup 6 0x224c4834917966e1602483c82d15462d6458d8b52905b1a7c5398b3314b114ae03a852a870331041c0415782be055c2cd46cf9116227c3674755853e1d5a1c2cdd71bbe20b41c247118e221ab2179cc3505e519265ba8649015911c66eb875516a504ae095847091db3a3c36046ed95ca1bb2096c629086104a609681290d99064e7738ee9051a0cd419681928aaf30042ab47118e221bf2470c12d02521b22308c6111a090f0e1e883c291b3047c22e81a8867b195c27141b5836a0cf209cc139026e249242cc2af08151b0636b86c0902319445a147559b7e20443aa48578d320972162cdd71bbe2d4c16283850c9220b66df8ae08eab02b43248b748e4f2a045338a5887ab292c46e42cb8cae0b2a095c12b02520f5236ac6570da91b3e7568e9b0f0d18960958bb08bf71954372443396aa09ac2448326821703ec083810b0865162641688d88b03238c46e457d8afa3cf2179cbe905e61c9a2abcddf01590b1e13582c68a4716245aa44b7951231b21eac791096d07561c781d486ef1c043e041bb81da2d641cc84c516a612740d2874307662d520cec14b125903b6406882d01da2a244c740ed833a03b45ab8b4f16a222bc45a858116aa1224181882d139620342628b53111e06944738b09133a15c4451885710b209ec32881bb0d9e2f54364419d81da20b44068a89131e2d3c5a984c516ae0e3c09b8a89000206742c08b5506060e5c3828aa70aae22bc45a8b570b022d54244882d1396203400086e70bf6215442c8b9716a2148c27f856504f6286c1bb847f09460f54370452386ee08120ceca890b022d54181882d101a1314000800f056e00a43aa8aa7098a16045aa882d101a00a400688b3116204dc00080e901ee00d42a5852316a62504282819c8aaf03a407b8504833b2ccc2ab85a113962d4422485ef0c4a129a01bc19d006d23764b880b48f772e4c324837281db03b407b897911b10ebe37683af0f7621f21f3c44d07cd23663f886768b1b25fc2c648a59eb6289c7ae470b88562292317c8c30c5e1c2a395c14b169d1b065f487270c5f2a1474f461d9702218a2e8cb59071a1caa287cb3516ad1216060825a87df2d445aa856b15ca147422b402382c2008a1c1c2af08aa2aea017cb4f029626240178b1a8287196432b8b570912050a165ca7913bd099e1c18bcf1b1227f2101c0cd0466080a05fc4c9017d079e287826683532a5c5a740ad9b7e0de46eb8ae0815302b405483dc817f0fbc30e8b59053e02fc152830f054606a44cb8b330d062d5c1c4891116a21214317897316a2192c1f782a30c3a2d644d781a9053e02fc1ac823103ce01446258b4e83cf08c45ac868316ae0e2424e8285169e047c165868701561a1401681e70ba10b2e5998835119a08ec52a86c1139e0b2a317c3ef16a21e3c4d782a5061e0a8c3418b5713fe23621f7cb4f0e0a0a7c05f84c903521bc43d38b51164a18bc46e88cd169e08ac14f80bf099206a430e8b59023e0a941878299133a1edc24e89af010223641c4848111aa2c440868687102a09fc2e583ef03b6000c62581cd03b2161423a8bd691bb2d3c264829f017e2c94151883514e61502317cb5712062b8c53689bb02ba091c43586bc8c3b1324151861d16ae2a240d4829f017e20d44cb862e8c3b0a64152830f135e06a446c8b4f04562a24142883510262674584815515fe161462584990af200e430e86db100e237246ccb5504d6122464943238a3e0c8a469c4cd030522665c9819115c121c648c825a8afb15f40648eec909b3414426486d8a0a2b4a426c62907f9210e607881b022d20de570881b09a920be2bc8916900329e444c42d9969e08cc516424983e62d92070c0e105b22f02122c245049221ea3b9c6891081045e08b8bcf1b1230c20b6c16d16a91ce628c85dc8c0f10c46008b031ae905b63fd8af30c0e05b238cc71916c11cbe2f986890e3e21045b641bd837a2d62147cb2b051d1c9e75a8bd08e173ad439747039d662fb237fcaf50e4d1b5e57a8ea48d732bc439343859bee0e121bccdf706f10da61b48dcc8d670da46e7400b86d2002a05dc0bb1b991a2605d8dce8be702ec00544a991b212a226ac8d909a910c646c8dca87070e0c218435787060d5a08bc117086102de05b86b8815702ac5a9406f80de2d3a2ebc13712b504ee09d893483ab0a6c0ea4201870e0802014c05b00510eee1dd8b568b8f271c421457f960e2d4a25fc8e30b8d0a764698b56826326cc25f40c1853a030208dc131023508ee41a823a8ae303a438542e7919a0b9a2acc9950afd1306597855888f7274c23d41c79072071a24cc0e50e05099607486fe81d703ac132447581f62aca203c87110de1b2a1e6c51f10e221b436b40d5906e238434440b5905e262a013c0d5169e009c4e989bb138a2d5c5ac8423089a2542013c0d51b122d3c01382b30d3e2d4c1ac807d018a13344838b6f09de045c05a86b30f4e34144268b55035e1ce2013cb53004e03545a78a7300fa2d2448381a1034602d412d800119320a5430f402796a6035424c8c5508ea36241b48dcf140621042038b3f05462d3c466802715c62d5c2118abb070e2a8c5ac4027893231545a78dbf1b922ccc6c48dd71bbe37d43248027079a35d4382861889331e3c5998a73169e045c05a8d0516a608ac34b85210c2226141ac82a31062)) (q (ReplayFast.packedGroup 6 0x53c07380e3016e2e2c0f1830713f10b6e53987671062103434f878f0f9a274451e831b0a0a231c16d87b511ea122a30ac78f0d3e270c5398831081a2674599861917de2b7c56d8a81151e1ed447a861509b1272e4e98746939301e418e496192c20f8a4e3cb5513a61e2c137830519251f8e1f487e2938729cc19187b493730c1404c482793a611643c586eb01311ebe1c3844d0f5d1f3e4668bba87d72a244ba43a194e61f3a178c827074226e2176c155100e09ea114cb59023e0b441f5845d088a0bb41788229037926e65ac870516ae0e24413857b0ece20c42bf886292cb119c256827b119e25921c0cb5908ba0e023d5c4250e021eaa413caa30e0a2d5c5aa8b530a8a2d62388ca8f0e6d0a3e1478c0e8c4b2334463439f96b20e7c56c42c7886a0b1a15fc2bf0c491c3e356870f0e21133e74484ce8c57231441345fb916a17ea30ac5790c5618524c5c99d09d9261e5a1815d186526164ce88a8839705740cf81cb04f51c1638284f492db22d430185fb0aca0a9a3f1c49718591c163f1870516a525862518c4301a51f8e3c7869f05951d5e40a87568d93147c3ff4559961215620b7c16f0d911d460d0838d108d11661c5878b11921162091c79104ca04ac09145a78b4e1f8a028cb53093a047c3a88c4b015601bc3a580510151256e22e81330d8d254646388a9102a2c4249ecae5127917ee5ab875d0bf6122a421c1950bdd1d7e26687c1056e1d7a1e0c3c104f11ebe21189508f0f002c38f8dbf06d114ce7448e9b0d161e1a267ce8f0a65103629d84ce86e70dcc48b43fd86ae36443d783fd108610323c2c8ff168e1e121ecc5a1020e0f622bbc97f0aee17b23decdeb1bda11d43ba8b1680a7014c2cd46e19d3630d43de46db8d8e233435341bf914e1b8436d81bf0649151626485449283015c3c5493584ca218a496c9d10636173451a49179d223a7c4f84105842a012c08248ef845622aa46bc16b09ed11d66f684751bd51fbe04d86f48dd32d5423386e88f7b1a2c5f447af98a6099a3c2cb3d0321189664989ae88ff11341cc8624824b125423f4123824a048c3c4472387121d0a374c56311ae1b1232ec6e5048e21aa312c1370e1516be29d88cd035116ae35e8b4b16f22a2a2bbc6e90fde1ff22a2c3890e45140e5848b4c88c72b9446a891282032d641d0810087ab1d24249421194de02b2098c971130d04065ac8101166604c4266820f8bbe20c4474821082631324080c29516b204040988ae31612270a098cb5902022d541ea813116b22fec0958791041e118a098c50317f604c407682f68a072d644d985a116b20c0c3c881ef0aee261c312879114d62b8c47285030aca1eba27acb3312d10f6608483d8892714ec09089b882032d64095879109261e440958b5916aa0f545ab8101041e118a249cb33138a006c17b85a10f11118e59985a10376118a107c5a114a607bc1078b33138a006c231c2f70f11083e15785a108e61ef42bb84f50c4a03ca080cb59106208445a98b57020220c45ac8a8909261e4410785ab00721e12108cb33138a006c477420f90622d6454488130e0a2c244e2888b14be0c944c7410196b204ac2d7812b0f22040435785a116661e22080cb5507aa124c244830316b204ac29d8b810cba2efc2d089c50aee07bc099822b102e0404107834b0422118c2a2465d97022d54244830307aa124c5ac812b0a761684286857703de04cc11589c50b0e0cfc107836f06a608442a245af9666271400d82f712e51516260879102662d542248b330f12151454182f7052617042b8865d066a09b4512449396b203ac539869f17022ccc25743d5825616bc59c849312c204941ea49078e2609ea449c0fb020e1eba107c1a5041d155e6eb855691172d644098a890dc206fc1b148438862206c60043859a0a045c31482b916561dcc1c288fb1aea10c4162413d827a09ea3dec299099207bc612477f8372067c13d4779833e1ef2107c22b03de083a1c2cc010709124e357896088e70abc2628472881b377c324412b825613343bf812b03fe210a1efcb59092613ac0db8504843b1abc2ae412b8efe08745aa897f16aa15ac3c88ae511aa16840954321855e0f7a10ec2310a7608745ab840d064204dc3bc821d02622d5a3bccb59099e2d4a098cb330261103641889e6843b0c8444581370a7608c410e840d070e274c2048b1306c5103629d888b064204dc2128231166607bc1c1840d099e2d4a206c137084a20c4118821d16b2204c0988a89138a142c370826f02422c4c0df87bf137210343a4870d051605543bc488b864204cc421c831166624945ac8231052a2d4c415811f0d7e1a9a391c30309122a6a367c017002a26bc4e4461184da09ac3d6432186422a8c5ac853b16362d4a21ec97b116221e219ec5af122d0c863c883390d3e29cc094892d0f2203ac19e89071df21a7c2908a7302520ce44188f6d11263a6c6c486111aea30c476b800b1656364442186b30e3e14ec1908303067a2d5c2448b5715462d644478b5286433e644168b33111607bc0128321087a2a8c5ac8831105a23341188301060a1b3c4ed8b4e8d9f05dc08f8b52887b10f419f82a50c3d10f63f28ec915461a2c74486ad1b7e372442087230e5a160c21e86cf058924b65aa897f0a472d5446a85228c3f0a5430f49078b5e245a449c53b113e) (ReplayFast.packedGroup 6 0x99a06cc7a7042a07aa05fc05516a608ac0d284c9148e04cc02a81ab03962d4c11581a516ba053405f84e514e620ec0d68b2d11a203141048b090bb6175205fc055029205145a981a5017e1324062830f102e0364378420d9bae1dcc1ad855483972d4c02a81a516ba02fc5aa83430de606aa0d6c14b029a12ba0d5c4c9017e015423b850f16a608ac1cf81ab035a172410481cb08ee015405f8b53073e08ac0d585c90de22d646258585041a127408f850f077e265422e83890d0a12e45728003102a13c449c8467119e220a0e5cb5712062d5c5798a6d0bea26ec57581ca8beb2d5c4de88be8bb729cc4088b270481143e5aa847716b2015406286f10f4e08545a9822b164a15141068b5714da2b8c48189bb12de057412388cf0bc6181223bc1a516a50f6e54c873914f50efe02a80c509920efc2848b52877f132406280bf097e0f6c02a8ba516b2312c2c28b53023e132406286f1042a02fc0a28149061e29cc1a18b550f4e0534164899d08ba15f41df8ab50c861de40bc43db834a2d4a05fc055018a132405f814b0a122d4a05fc055017e2d4c53980c509922a2459289c512e90efe5ac849d023e06945ae8a7310621424592895508c2143c1ed8815158224a205fca73017e2d64418899d00aa13240628b53045606945ae8b25189618f4273850f0b0a2c4440a8ac7158224a21d0c83111e102fe2658b59017e20c402a80c5077e11dc5ab8b53034a2c942ed854511aa1bc457287a70c862afc1d04477877e02fc3dc43bf80aa031426583bf0a122d4a1dfcb55099603145ac814d02662e945398b53034a15141048ab516ae195c4dd815d0cb902fe02a83bf16a602fc0d28b5d0de50efe02a8b53045606942fa8673133a01545a981a516b208ac6258585017e211424e811f18522d74106814d02660efc02a8b53166202fa1dfc50f08ee2d5c34384c900aa0694062822b0de208241df45f58992291a1dfcae5133a23442be88cf077e220c13d4477908a1c9c5ac850f11a2195c5368ab1181617d425c8a8f102a12c449840bf8456132406280bf0a1206ac0a484768ce701545a981a516ba19cc3798b5316b22d5434a854516ad1a5602a8b53034a08ac3398695166219ca34ac69514da21144dd89548d2b1324523443f8abe10fa339cb5500aa13240628b0f16a602fe264822b035602fa055c8cd0155143e4e983890a1d0a8622682a116cd06ae0a281ab148d17d64b587a10d451396539883b09c912c62fa879909621b422bec939095915a633981cb8cae2bcc62e81ca8883110455d43bf8ad21dd437643a194e60e8434a899d0fb902965ac85cb18a213f405283be83970df453681ca866b1a2c381416f8d16230a0b3c16702dd0cb67738ee9065a0cd444a43f99e962d647b28f671eb63d7447e8f4f07f215f2336cec916aa279463c8ee71dd20cdc3368331113215d23b4c76911b51d8e2c7876283cf2d5c21a81e68b872d5c21a81570b86166a343cb59093a000c2e5868709fa233440a81548f9b03243e6432f865e288a02ac33d00a91de647a877891573b5c3b3481b8e66198439a419390361aea0c7c1930006063a440c11710360a3a387c7410e1d204645e865113aa2d0a28ccb430d9a192c28c85048c2b3cf420a8615121a1b6e25986da8e0b1cf442f84b3096a0d94382475f86ca1d7a3b1c85f0ec500f601e87410c3a14fc7a447cd93ca19c479e890c8f5723240de47a587b612841f4478f9d361a2c3964779864609ea0c7cee71dd200ec19a832d031d1d9e2c68edb0b1e15ec3b1c73d096a12cc1b2837f0ebf3d9436a47558e621cfe42f87358b1e12d438fc73d06ca1c3e25987059eca1b6e1d886d58ce21192352c6ad0e1e204220ac4150e7d19d620a8f548c3b28bc39f4615945e3d522f9cee11de5163676f87348af73b7c779452b8be61c7a005c00b0e3d12ce7cc867489533e6435244659f321192238c96d16ad01460288b5888631de45a843ef8a562d521ddca83169d0cce63986da843b302410e4329801a305a193cbdb07dd04160998104825b045c09642f388e22d42178c79f0da90b6e4558b4e84d323645a740e58b1a2d52070c0e501c104461c3811084ab2b8c1dd41e386021d520c5c0e30951030600680c082470bcc37040e384ce10c202ac2f100aa2ccc2ef81ef01c612fc266820e81c70bc459980550bbe23a44e2801b05ee25cc0958904816f2d5403a8083117501565a98b3316b202dc0718055052a23bc4ad814b01d6048c30e40e396b202dc22e8b5305e22ccc3828b5704560a540718aa911aa1d8c3d284a30dea0a040de82751191038e5998b53045602dc5ac811f0e0a2d5c5aa83550c0207bc48c80e300ee078c0898123052a0c6c0c58187023e11745ab8601066604ec1828083110209e42e5861904e609a41ee8ae50942125c0398817064e0ca437741e396b22ccc14a870516ae078c4e9838701d612ca0f1c2f116b202dc5a9870516ae2d54300835503de038c477853b04562464464829508ba06f425181e313a2273c12a41e3852a2ccc56488e701d60952071c9db03fe0c1440b40b7816e1c145ab8b5316b22ccc14a882b0ea2038c3a384cd0ebe00543d540e3870e272a05bc2f1166602dc46a8be30af62a1a05bcb5916aa02dc4188767052a218a05bc35516a60bc4599822b018a052c16d86151636))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c290871d0e6e165a023cb5506aa2d6400c80bf00aa0b2c5a9822b023e011c59888e31592128c04e81a116920dd204ecb5506aa2d641ad8374808f077c1a181df16aa0314023800106020c2c128829506f9011e5ac8b53023e128c0ef8055003208ac5aa82cb02fe0a240d089f30b9e30a45238b49097602745ac811f05320b441148381075a011a04ec4a316b2047c614809d094606f457e82950b99027604e80a105060434466820082ff2d645a9811f0946111405f81df1df235d416b8055018a00641158dbf0176009c764853f1c02096c4d784850042010406580351a0a14ec4ce811710820fdc3c785830542133426184bb1eda362461882f30dc225a476b858d16aa3d2c79c858f0e7a12cc1bf84650ce23d941b284b510be3ba40c7891f02fd0a8605f802700aa38043c78583133a2d6400c82a112d23ce416a4343817e2b2447388e906fa03145aa830706160d0a1bac845069e2bf21adc4cd05410d3e5aa8b59119a0f8c64385cb00f20224137831c868729cc31e420190622bf20decb59023e23344fb81bc82ff0b9c0bf41df9df20154062801916a62d6405f8b55004e0d5476484d316522c8c5af84ef002e242c0d081df119208041a08485060e008402080cb133e00d4682853b0f1e160c1a180bf00aa00642698b5f119200841a0899f1d92009c700878f0b06010401a853b16b2080477c811f15c63ce416a4343959a0c3e5ac811f00aa08ac00c80bf1c0220c416a8f39110e180c48d88c7102a233437a42d59b7e35d416b80bb022e21041fb8f6d16b214fc7a58ed71062362461882f30dc216342c7870f06ca12d442f8337051a2c6445a88c5119a1a0214fcb3111c62b2200bc011002e0a7c40c41e597d20792165c26d04d62d5c32b8ae3142908fe16f823e83d72d6403f808303d50b064718b31138a226a0f5c58503d50afe74786e11d3e1d9c766868b180d0af66eb8a7684a329cc31e423f96b21e94069421b8b1e1b8438241eb8b9625820f2c7310ec5006600c814b029a048c42441ab9db6198421b83cf0e3d039e63e86fd0d4a1c544e040998966217c1bf84b50ebd00664188a73029a00645ab8657133101664648c6711210066539801909a6048c4aa4019817e039c5a98a73029a052c2a08a8916b2047c6c4868b00321ee479c88d50d262b944668149174a026444887ed0dea09d416a82df13b6232402c81c481333a2402a8e010f0e14c46ba82d716a603146df80bb041a0fdc35c8b59023e14fc7a58ed71df2052c7b68149028a02fc74d8b8311861cc42c7870f06ca12d442f85330e063b1c267881903561bc404c8d05022e30c417941ab96b223243f6851281cf2d541aa81450292110c00c8a73029a052c2a080c515122d640738817113e223430084d313b6255414289d1063614843f485d30f19039e53980e709a6048c4aa40e780aa03140a480e70de22d4c464800101d6187a073ce9b14e601540a6814b017e15045448b590a7e3d2c6c4868b1d922d5400c8e89119a3b5c77c8f6d1aea0b5c7008dbf017614ac298872d0b062d4c6eb820d01320fdc6828533022e30c42c682f3099e3b3476d85f3096a10e43878bd30cda279423a879c8133084c10c8149018a051440c84430fae2d641a7837501320fa44ed809301a50066539814d03ca01540a580bf029a05240628a730a8223341ac801901ce2b9446a8b530356134c091895483cb01c45ab41dd8946243a0d5c6f11216232444887ef067d039e00c8a7301ce134c4aa8123852a2a1a073c055028a05245aa80c50de220644858b5280e3195c4cc401994e605340a58541029205140f281dd00e206ac79c8a8900e2077410981e504321e9c5ac8b531b7e0d6446680c5151e00644cd829906d6086c1a04019933a01547008d7505ae02fc5a980bb0296362410683f716b2047c29f8f4b11aa1a4c5728359004e3b5c0628ef914e63db40a48ba5028a053474d878f03d6267402a8e011aea0b5c05f8b530176052c6c4820d07ee1a2c5ac811f1bae23545728a731eda05245d28145135e006407380650fda0712073c99d00aa235457280c5174a05346ba8e010cf6039c47a832308ce103c58686f507ea2a5200cc0270f1e3a6c5ac853f1e9623543498ed7018a3be461a88c30e62163c3878365096a217c19a8123122e3b1c22189b908d2020c6828585186215f44b085cb07da00640e541eb90320d0476386430b061cc42c7870f06ca12d442f812301ce23d41918523079a1f744be897703d61b3210dc3e905be034a0f5cafb0955039e6c482d71b3605e435d80e71676155a0e5c4510b1506ae46a8ae50f4e29cc2a080c50cae26ec3fd8b9d0436101c32288010fc22ca412884b1151616f455e823f08861f5c40c82e9133e26bc6278a9480e335d416b80551b7e02ec0ee821303ca08643d38359017e009c4668ed7018a3be4539814b1eda05240a2814d1c022d5476484430fae20641608817133e26bc15f82bd1d3611a404284911d562a242c289ad0e5a36245ac8f4b00e202cc2c1853f03560dd41f484dd0596322a0d5cd05022e30c44208dc907ee06ac79c8b53023e32540c88211024616342c7870f06ca12d442f857b1dd23b6c4a48ecd08a2245c5c98ae11bad06ae3d3865702ba23e40d58033100a13c20d6c9af147506ae3d38215110e067c4c341938326) (q (ReplayFast.packedGroup 6 0x1e9c5268a4110d623840b38191161212fc4484191914e20344f78175112102960038b57017e2b8c05289bb0c31051e1be863c814b2d640c8800716ae23543dc8055018a134c5718019028e2d4c0528b5e83232cc45aa805509a600645ac814716a6077a0baca6d040e05fc4ae817506f905fe06c8206828f01542698019018a001c5ab8ae314da26ec32b82470d7a2d4c27787a701b221ac5268a4111c2059c463410d9e7a3d9443b84a908761194268409b89a613345cc8a570d421a6c46f40418f3e0aa201ac4cd09a62bf200ecb59023e08ac22e8919190e1eaa00aced7003a23fc17e80c903c9004e74d8ed7057d004642083f71d921b845aa8e9b1dae16343b3858f1d9a1cf448b84b306fe11943388f6506ca12d442f8ee71dd20cdc19889490322072a006c1ad04b5001e091800d017e043400680bf00220034003801916a60c1402a81a316922d6408f822b14e60a14418899d12a6208464388e703d500465aa8ae50c31003602a84d3000e00540098019001a21d45a94007817e0044584809b00aa006406280bf09a62d4c0c7822b0022140c5aa835505822c245448813106201040a38b53002202fc02a801909a6140c5aa82c103be2d4c08f80bf00222c2402a80c50032134c160850316aa0d540c78041159a2b6c4188813151229cc27787a704562c8c594803507d61a8434d899d0ea6263c2a4853b0a0217dc30580070301051e285888b0242024c4658c1b0682016c171817681372b2447488e706fa026a086cb091592239c474837d01372a244fd4093933a066a020ca73060e23a4473833f06fa1c041f5403589a611345288046802f031400b890b11920104014803480b31d0438784b31eb63d741d884010f9a1192023c0c50e022064386802902f6066a008c0bf008e2b9430c8d7505ae01540628019008e2d4c6df80bb11aa2b945ac84d316be13bc0c780931d8e00445ac804715ca23545a98055018a00642698b5f014a015405f8047018a00645a98b5909a6063c1ad8831076629cc1ac8b3116be242c1a0899f067e009c0498ec709de1e9c5728b4d1df22c8c594878f0b0601645a98055018a00645af890b09de008402080cb006a341429d830e80b3096c04d86f5119a25d41be85630386231437440118c86004441883a1017e1ee479c8a7316a62b945ac88d50fda2cc477c805509a61a4c29f8f4b1dae38040698a4314a230b447c83f10db9004605f845d00b2004411440d39aea0b5c2958e890a621a2c74d872d0b061cc42c78b531eda1c3c6c48365041a12d41fb853310bd029605f80c108ba0162049c0bf008e2d3457d809306aa015400c804716a603142698b59031e2d7c598801712160d6c242825b068201044cf8a73006a14ec02a8019017e2d4c26984ef0f4e2d341d98831014a23341738975118e214c48f837d10b6158c23140a59062235437a8815105e262c4c28a4115ee122a049ca730f720d545a98ae516b2235402a80c50032134c3f6818f09de2c8c5948b311b7e047c349853f1e963b5c1d08079148629446168701145623e419f819d161620643868319075a0b7c01089f50516029203cc68b017e1ee479c8d7505ae02ec29580551c023a242988a731df22d4c1158dd71eda36240bf820d013a3a6c1fb8dc90e5a2e0c6ef88c30e62163c3878365096a217c38184cf16ea37ac6f684750eea196a023cb59003202fc53980471662238c41d8ac912a6128c5ac8b53023e29941f1805504562d541aa80c50402321c2668c51031e022403c826f0e020c741d5819c808f00641418055018a00642698047031e2d4a023c0470d1601540628019017e134c5918b291df22d541aa8ec916b235d47008b530456047c2778dbf0432084c0498701089a06cc5218a511616206438683010042375c06981171a0a035c0a340d39b92377c069836b047d034e7448d7505ae36fc05d852b0a621e9c5398b590a7e3d2c76b8e9b13861cb435281d70b061cc42aa83f70a66217c25a84390e7a2dd42678ecd1db627945e98f6509521344232843b10ee3cf479c865715c622e447c89f48127006402a84d309de1e9c1158dbf16b2047c4188b2316523be45398f6d02fe024c74480551c0235d416b80bb0a5614c43458e9b0e5a160c6c48b59017e2c8c59484d30a7e3d2c76b8ae315b63ce404e88411b920fdc299858d0b1e1c3c1b284b510be15ec7738ee91db60cc44a48ecd08a2375c53b84ce8127043418388e911ce0cfc4ce837d0a8208ec47c85190d7e262464381770e3600ac26c825b0516024c58c80d2821b3a2402a8e011aea0b5c6df80bb0a5614c43458e9b0e5a160c6c487a716b2047c115883114e614fc7a58ed7003202fc56687ed1bae083457d810d07ee027439885331b92217c6ef84b508721c3c1b28bd31e72279432b88b9162a18fc76d86031d9a133c5ba8475133a246c2f2864c85072d4c5ac811f00aa08ac5398b5506aa03144188953190e0804266818f04de1c0419f819d0dd6128c5148a6518a20eac04489c884a323a44738b81104108a6115825b123108061158b59023e29cc4188953017e18f457e86a10d36141456484a30dea0d3c40a8709052a0df20efc0c50456063c0bf41bd813a36220c7c1a116bd05fe48c8c1a821b11145ac8337065a116c050cc8716320f8a04eca731aea0b5c35d8d9b1b3a) (ReplayFast.packedGroup 6 0x29044cb801710160a541be408194e60154019800716b200645ab89d316a608ac06284d315ca23543f6811f070e2f2c0408149040e23e4418899d16b2296c46683dd102a20bc245891a8103015470080bf1e96134c5948b2316623be400c8f3916b2001c5ab83870a7e3b5c019869316a6274c5a6807b1a0a35d416b81170ee60fdc6eb822b018a36fc6e48ddf004e1e3c0388ec7133a2b9446a87ed023e2f2c1c5838d11921e2c2218819136227342348209106208ec47c858507ba15f44b28815025224c44548901010101e603c8ec701a5020631982ba80e33db46ba85830e62163c3878365096a217c370864918623622019c0330a6a03ac282406385ae36fc05d40339aea0b5c02a8f4b00323ce45ac8b570a7e001c1c38f6d00e22d4c05f8b31018a134c6df80bb13a62b347648b5507160e3477c8b231652380476b8afb14e600cc1598a4d1482265c6c48875013e08340658027002e0fdc682891f0f1e045c6188ee90b060bcc0434033817e3b5c6ba82d700aa3d2c00c8f3916b22d5c29f8007070e2cc42698dbf01763b2477c8b231652274c70080e7017e01c46eb800713a62b3457d8ed71aea0b5c02a8f4b00323ce45ac8b570a7e0e1c7b68b53166203142698dbf01763b2477c8b2316523804013807b1a0a045c4208dc907ee377c3c78583014a2fd40198149054a008406c86e10b1a1cd442f8ee71dd20a344a284e90a361b32019c0a50ca2001c5ac80bf166200645ab89d300e22b341c38b5300f626745aa82cb00aa08ac06284d3023e128c1aa8bcb07160e345918b2910ea23243c58443103206444e6846901021edc0428831047612342c289ad015219041ee881504fa24c413f8287006625340ed806300061db40ec805f011605e2073c0d31062190407340d99aea19246188d88814b3b2405f802700aa38046ba8f4b00323ce45ac8b570a7e001c1c38f6d00e22d4c1158b31018a134c6df82d70176274c566807b1a0a045c42083f70f1e160c6eb8dc91bbe267476b8ef9014a0524152820700421e9c47c815d0d5a075c3988b750435029611580c509a62d54003838b071a23243c5844313620824234808511f2067c0ae8585135a09ec01984ac80f7047c11580cb08b101c6052800716b200645ab8adb070e3db429f8f391e962d4c6df8071017e01542698b31056636240628997148229345aa8ef916462ca4700809f002e202c14a837c80e335d416b8055017e2cc42698dbf017614ac0038b5900322d5c5398adb1d9214fc1c38f391d363be45918b291e96274c7008ed700e2001c5ac801916ae2d5405f8b3114e601ec3928ded0ca22fd476b8d7505ae01542698dbf01762b6c2488ec9070e3db429f838b071a3ce477c8b2316523d2c70080270596064443a80cb1a0a045c4208dc907ee1e3c2c18dd71bbe2dd4370858d0b1e1c3c1b284b510be3b9c77486ad128a13a428f86cc80e33a240de868b0a62210439683f700e102961158b52813f3b5c6ba82d7017614ac7648b551d363a2404e868b0a6221046e4872d07ee160c299858d0b1e1c3c1b284b510be15ec7738ee91db60cc44a48ecd08a2133c5ba8ddf1bad021e398821a80e3160c038407b9aea0b5c02a80bf1662134c6df80bb0a56001c5ac801916ae29cc56d8ec90a7e0e1c79c8e9b1df22c8c5948f4b13a6380476b807b1dae35d416b8055017e2cc406284d31b7e02ec5ac800700322d5c5aa8a7309223b241c38f6d0a7e0e2c1c68f391df23d2c700802705960644523820710ea242c3d380cb0042057468281d7051a045c4208dc907ee1e3c2c187310b1e1c3c1b284b510be1b845ba8ddf1bad01ee744868b0a621cb46c48583013a298c038cf6d0a6620c42c686410b1e039c3824019803208ac5a94019810e2b8c32b8055166203142698b59000e274c00c88eb11aa2d54412809f00e22d541aa80c5071a0e9c1d48191014901c64a38a9903ea01c4159817480e329b4038401995c6015406284d300f60acc10387a712ba2904526808714da2b8c32b800713a603640438a4d13b219dc00c40d9928e21ac4708167118d01ee0438a6d15c6195c02a8b31018a134c5ac800713a62d4c03d87b906b2036405f8b3100f61ee41ac8055018a134c571800713a62b345368657071a0e2c081811f094629b432b8149119208242b48609038a26742c284ac8207291c103817f0346242c47c8103021200341a088310a76267c26c40d9928e05fc06c81491362232448580a3067d01ee5368ae30cae015459880c509a6001c4e98b5500f6015406284d315c6001c536838d074e0e2c1d48191040e25742f18aae80f7251c0bf80d9028a05244d88819034601ea0c8cb550292276c2218c92810f021c1158b52810f001c53689d30df60ea45ac838b074e2b8c02a80c509a6021c47588d519262d544ed83550149021e0038a6d13a62b8c32b89eb00aa03142698191017e2b8c00389d3159a128c53686fb07522d641c583a70cae27ac06284d3029a05244ed8b53023e23244d8820912ba23e40cf815d010e13cc0e2827b06be01943fc831e8323081c3d3895d033e06443f8801883231e9c47c815d0fee09ea052c207063e0ba44ae40198abe0df2003c00716ae02fc57180191376186200cc019000e2d5c05f89bb14da2b8c32b86bd048e02945a9805504560314269820702fe))) (q (ReplayFast.packedGroup 6 0x1ccc4f2858f0c29004e764801280433b5c2c68edb0be61cd2006c4b5087210545e984b31eca1b54268400b8d662102003c0bf000e2d5c4dd8ae300a61862003c00b138a001c5a9805500a601f44188a8915f9002e02a8b530456001c10a813302a6068c05f805316b2002c22e85ff11921e2c300827516aa1bd457288d5159d002e5a98b59023e0154003813315f2130c25d8053045608544188a73005a29cc41880bf00a60034010828b0a42002c57288d504821f9456788b31162122c3b484f880171a2c74d805516a6001c6c48dbf06d2002c700800d1d1214c43968dd700422f842aa83f71706230c1aa80bf00a625a479c8b590a7e3d2c03e8f6d11f63b24025804d006100b65aa8ae511aa0ecc04d87ed13a6018c230898907c62e8c0c38169005a01ac1ae80da809b06bc77c402180aa2d4c003813315f229cc4188b59023e014c115802115ca23541d9809b0fda274c5d1806308c100863458e9b00aa2d4c003813315f236246df8369001638040068e890a621cb41aa8a73106202fc02989691e722d6429f8f4b00fa3db426184bb11f63b242c1804b00623be419d802113a6273c026818902d6057c5b540638d6e1ad45a0837c809b2d4c0038a731062014c2ad8461087e0df2025c05516a6001c0998a7310622d64115821502a6068c03e80531656048c682820112a625044f440319d12375c1b48ed70d7608346e483f71bbe14cc009858d16ea163c23a8b910e7a032404c40218266254c1378989065e1d22006c35510622d4c5ac811f000e015403e80530456085405f804b001a022406d806d0946048c019400d800e012c1aa8b5300aa08ac10a813302a6242c16388b715f229cc41880bf00a625a45ac811f001a2b9446a809b0fda274c031400d800e012c1aa8b5300aa08ac10a813302a6242c16388b704d6041457c8a73106202fc029896916b2047c018800700960d545a9805504560854099815312160b1c45b8105106202fc029896916b2047c0d181a115f20314475830108860034010853b04f2172c46382fb014e233403283dd094611ea018c06911c600c4251806313a61d6c4a9804c806311ec3b085c30062079a034c04b06aa242c163826b020a2d640628133068a02e403289d312a609bc026c04d13110196025835512160b1c45b8b59023e130c25d822b026601942e184970a761894630406596b2047c222835504560854099804b121609ac16388b700c6022406d825901e203bc377406396b22e8c3e785c280a701545a9822b000e134c3314047831208cc029403394e6295c564869b04a100a626687c0802f3d2c5ac8b571e7214fc38f4011933a18aa003c0bf000e004400b89d30a05005e418801716aa004400389d3017e2a2457e841105822c2458f81b2802f2d54003805509a62cc40628355002e205c051830513b62d4c50f84ef031e232446580d71555009e1b28058802f00444098b0900aa2d4c1158a89166203142698b55000e29cc00b814b0822102452881b3169213bc0c7830700d21e9c023401794e6004440980bf16122d4c11580c509a62a245aa800713a60fac15986a10d36265c28281a3159a2b8c5ab809311161e2c01483d68023004405f8b5715c6001c4e980170c31004600b800713a602fc00888d5180900661b784c3052d0046418801116a62d6408f822b16aa001c1c5838d070e117400b89d315fa225c44e89190f1623242218285010a020c03f89ad0b0a13c41988a731042255447382eb124d004605f8011002e006405f8011000e274c00b8b59070e29cc31e86a10d36237c602401996ae23543834011802e02fc00c8a73000e274c00b8b59070e18f4350869b002208dc37b4011817e01540038b53002229cc00b89d316b220c44a9822b12aa047c0bb83870c7a1a8434d850515922bec7008d7505ae36fc05d8d89041a0fdc77c8afd151e3db429f8ec91d361a2c744852b0a621cb42c18b551e9625a430c8f3915be004c04e82f31862341402b8826803325a45ab401180222d5c05f801712d100460038b5916a62d541c3801713a6004477c884515fa047c4668bcb017e0a7c25183dd102a238c4ce82cb0456271c5398281029218f448d869b10c2216c05a85b31711004600c8f39017e001c5ac8017070e2d546eb80551eda14fc16580271d363d2c6ba82d71c02271c0658d051b7e045c6c480bb0ee630c41fb82f30f1e30d40b78010803302fc4b4801796b2001c4e9805509a62ca459180c5002e00645a9806300aa2d4c1158b31018a134c5ac811f00322b9400b845d000e274c1ac80c10532266c40b836b06822354051899f119226c450f82090f6e265c10c828500ca071425183cb092e23cc1778b63006606640204033852210b401940638f7229cc5ab8387071a0e2c25f811f0456246443a88c9133a053410489751022225c49981dd126100ce5ab8a990fe6260200cc01700aa2cc406284d316b22d541aa881706020c144ed8b53031e08a200bc055017e00cc59880c509a636fc3498ed71aea2d64003801916ae018c29f838d070e3ce477c8b2316523d2c4e98e01169a2bec03c80bf0066001c4e98b4d00aa2d4c59884d31b7e375c3498ed716b200645ab83870a7e3ce477c8f4b1aea0b5c700802700f6341408b87731b920fdc6ef878f00e23b1c0408b3116a6031426982b3149a) (q (ReplayFast.packedGroup 6 0x6cc5a984c902dd06ce5ac8b09036505be5a880ab004a12740b781bd0e462d5a0dec831173a16244dd86b10d5e0bdc3fe85050fb208ac2c289f882df20c43c88b5501b6063c2b5897f11aa2b945ab88b50aee26ac1c4895113a205ba0d9c8310f222d6408085a1102603d454489c5037d06b65ab846f0cb9063e5aa897f0a4502ae264802516a22d3c5a9818f0156212c4d388290f4e16940d6819903660c0c2b684a3036906b65ab810b01b600bc5ac40ab815606640d6418f96a62d3c264802516a2063c42589a710521e9c2d28175005e2d640c8883100d106d65ac89c5111506ce5aa856b12fe235419385e8835b2d6453980f4834f1e9c5aa856b12fe23545728456833315143168b54832322bc24585d90bf101a64098a89131d01865a78cf106ae36240c98d0500e218a43038ddf106e0de42678ecd00d23b2202fcb570f4e20c45358a8911ca176443e8565002100be18180d1019e10a45a7814b0456132422687b5163600bc488809100be121c0308221043e058c0ac8b1d0f0629c20c7cb4f16a600945a880ab106208ac26481750a8a2d6407a8925164a05342d2820b0f4e0c9449541758c5a2d52055c831169e08ac2648b5702ea29ac4dd8b9d17362d644aa8b2501a2033c3a580aa831b03ac5d941858c9e15942dc40db96aa15ac06d417f9b7e29ba023c133008d05d641886f8804b00943168b5082df1b1448e8ad482b72d5c3fd8af312fe15ac53589b3038e23941bd866b0c9e259c28e85170ace1f1a06cc7fb15e625fc2b58a6b02b603642b087d50c9e119c5c0891315da145c22f415b8a3a056c2f74129898a2d8c20f8128810b13140a08223010904a61a9821709b502160a0822f055e0c0c262856d071e106c24a8b63042e0212081c4c50282088c11783031052033c0688429024a035a012c1af004a0abc5aa8303098a143401284c516a62d3c08b8b5506062d4414a80cb16ae2b8c117822b02062d3c5ab814b14d611541ec81ef02622ba450541039052269c06780d10f4e10a41c1812515ba040c126412589060492065c4c5169e11541818b510ada0e3c239849b092a03ac5c0822b02960e0c41e8087134e0234048853b00ee151c08c825d000230ea043c0cb010d045e2d285a1105104161be824c81eb20c45b44025804a2d3a041c27b0aca13fa012c08309922d54181810516ae12245a88129004a04cc1128b530a8a08ac284839713462d6406780d11876085c0d78b09138a232c3a2839504c61a9c286849b092a2e5c13b88cd16c6045c63040258f3e137432c8a73004a2bdc075829501ea043409889d3138a2d643008511154d04a604184c916aa0c0c0828b5709122d440a68295035e2d4c2a28b2504562d642d280cf01a2054c58489c5072a1e9c09484c9164a033c1818b5701a21d1424a849b072a053411581530a8a12244238225042e30ec46582630a1a2e5c13b8b0116c6045c03b412981d61484539837d04a22e040008571100630ec136874d023217c432c80770bb21c4c460411787f6048430d410d81d629cc3e24105937629ac31e89bb01062d545a88b53169e04145ac8295022e020c5a88b53169e05340d782950456054c3d38b55020a2d642648b250b4a2b8c4dd8a6b021a2d3c0a6822b02a6085c2648225164a03440678b5506060e5c1ca8745090230ec465849b0e9e143417083ba821b042c47285d910fa15940c287c9021a20e441f884f0e41045e075825114ba0df2086cb5914d62da2082c54509920c0c571814d164a08ac22e80cf01a2054c00c874b0f4e0a540d78911090e120c4c480f302070f6c3f8837c81e70c0c58081590a1a069c46540f18c02046c5534083969e2d445aa869f010620c45ce408396ae12243c881ef08920c0c2d0829507b225cc26481af16a608c409587b10f8604c444782650f922d6418d86a7119a29fc041828901d6191c09986c7000a09ea041c29506361a9c53f84490a0a2e0412e84a714ae15c431388690bd500160898b5903de205c1a9834b000a02f4404827916ca05c404182930b26232c09089d7036903be337888881cf309c2f940e59dae163206dcb5511aa039206cc97f137a26fc12e8b81136d035e157850d083e0c82069c6291a0a33c46e48881169d032e0f78130810b108404240c594e60faa05fc5d9142e02fa060ccf11a0a01c441b40bf9426176205cc60110e102d636087548153141404f40a7906214a42d78934814b18043b5402d9e7200b45ab40a392fe2ccc29087950d3e1d1c27d8831105a29cc2b7409f9146137c245852f115902760c686230a5e113a03ec36d00f902666ba8cf10c52062c2a784d51bad024e29087e681170abc26685868063134c5988030811304cc14c805b01a22452043c7950b4230fc079408586a6136a02cced71e922d6476d85f300b1020605d852a80b33ce425a83650b1e2d5c39a8059020e0bd203fc0cd06e2161a03ec34b069101ee764806480f3163439a80210ee2217a038ccf1109901b6245887f04f501ae5ab8f390a7e0432034c7fb14f214da031c9e500aa2f4c79b804d0e1d015679e867500aa018c36d40659d9a0082031cf650a720fe202ac61d0e8214e47a540538c4221f2026c53f1525004e79c8b5716b23d2c29f8012807b3ce45ab8f3d0cea24343388465007a1342025c2a3184900c677c8734805b) (ReplayFast.packedGroup 6 0x27477c8ae31e6e38047448cf106ae2d3c6c4822b02de22045af807102a61a242d286070f4e14ac06c868d00a611244dd81bb01e614c476483f711f63db435c80ad0b0623b40278b57013a2d4c06e8b4f1c0233c41ab8d050c5222043448d8900e2181c34683f7137603cc08980db1bad013e267899d10623b340ba8831133a014c5ab88a5144223f44c980cb0322004428e86230a5e013c4bd8551151e09220bac0211e9617ec40e40f396ae26ec5718b4f045605bc5af89a70f6a1e9c079844d02c6056420c851114e103ce07985210ca207120b7c14d0266093204ec019013a134c4e98b5715c6186204ec09d13a6044e5ab8ae30caa1b940f480fb14d606b2056c28f1802380405682ff1aea23ec0bf4107969e08ac77c8e0111f6044c6df82110192040e4768754813b0274202841116a6041c5a9809d082210144e98102820f20c44ce8b4f134e20a408b82430f4e2d640c8881c820700645ab80dd052a03cc3148d051df22b8c79b8e011d1233c41ab8b4f1b1220a4115888111f6045c121807102261a2406c8dbf16b23d2430380c91d92210438c82110a722c2476b83f71d1e23b435c86d70c5e039442f873500922242079cb5715c606ec3cf89470abe167461c409d8032274c5ab8b5301ba0a540dd86291a0a3db45358ef915c63cdc7008e8919e20d5c5a78d890456064c344852b0a6201c4303868d11f604cc4d187d307ee1e9c6df85a50d72084406c80cb1d1e3b245ed80a30dae18bc476809d1c0233c41ab8b4f1b12064c3448b5716a603743148d0500e2181c34683f713a6375c06d409d899e26740c88ecd103a21ec5ac8f4b0fee00842ec8f5b10fa0f242b28989013a05ba06ecb8f17be0acc12640db969e33c41ab8d89032608ac5ab8a6b00322b8c7008d0500e218a414a86070376377c47d813313461f4c08980ad0f4e169406580a3010b036c14a8b5715c6032c0518bdb1d1233c41ab8b4f1b12064c344852b0a621ae474786d70c5e037406c8ec917d2039406481bb1eda188c43e80f310aa3b5c0818085023e0b6c03b853b1839040e5ab8ae30c3103ce5ab8a6b1109036e029816e81972d5c53587b3187e268413d8b810c9e091a051cb5714d6213c293408596ae29ac5718e8916b20094472885f0ef6028a012cf3716ae2d647a485390061006600c8b330049017e5aa818f0ad625fc2f6402f87b2323a00cc019004a2ad45a8805f005e04cc5a7402f96a200942658ab515862d4c00c802f010a2d3c1818b5f1346034406787a7037211e43a24085803203ec5a8802509962d4c5a781a71345017e3cf85210ca229cc2a9863a805f041c07d8b570caa29ac5ad81ac8033017c0178b5100322d4c0128abf158a02145a88b53004a132c3168b550606006402f8295055e2cc428680ca810b14843cf82950c5a26745aa854516b2204c451848b00d220cc4bc8a391512141c275405f804a00645a8802f16ae2944126402f80322d4c0128b5100be132c56280f3010a00ba02fc0db16a600942658b8f00bd021618184cb010a0abc598850c81e705045aa83d30fea25fc2b581b30bb22a32017cb8f169e269c41481170f4e00bc0c88b59106201a206dcb5700322d4c0128b5101b62cc40818b4e80bf00945a88b5701b600645a98ac309962d3c4d38829022e00bc02f8b5880332d4c0128ac316a2006453980f302ea0acc1f5819916b1075e539879f0fa2020a0bacb4f004a00645a88b53099618b45aa8303158603cc24480eb052a2e0453985210f3e2afc5628b5f0b4a034406781bd072a176443e85f10aca098c308827b1876316c0b340f3852a06ea00cc02516a62ad42658b51003205d40798133169d05d6418899d169e04cc5af89a3033216943d38b59172a2072079c01916a22d4c01284cb16622afc5618223169e2d7c11589a3072e05d40cc80d1019e085c1848c3b11960e543a282630a1a1d3c13b812509362c045b183bb00ee10bc22382cd02420a441fd86de80332d4c01284cb156a2d445ab8a6b01e600640998b4e81e720c44ce8b4f02662d7c11589a30b4a034406787a7172a1eb440e87f716b20ebc48d874b0aca2054588801080332d440128ac516a6132c598829516ae036c5618b4f16be268c06880cf03ae085c5a7822b08ba006407941d796b229740e3c37d018903ce181811f0e9601dc09280f2838b2d5c3728a790a9906f612282270b7d06ee5ab829d0fe204120d9cb5512fe15ac2d28bf1040a0c9c2f340538aca014a0b7cb570ede09ec3fb824a81572d5c5358bfd1341020e290879f0c2e020a051cec911d900960b780ab067200940558b51169e05bc3c881b316a202ac5a7829502de009405181bd16ae06ec0e287fd14e61a620d9cb59020206cc2d080ed038e1a6414a87930f2e09720e3c325146628e446341c58eee20c40958a730d3a215a0dec5890b75028e34180a316ae2d542a28b5282df2d440558b4f02de2d64012881302022a244c5416f96a605bc2628b51015612741cc81bd038a041c07d8399093a131406d8a6b0caa1d0c524857e838b2d5c3a1893d16a906f60b78b53004a02ac5a88399169e04dc418811f0f2216841ec899d0322004411585af093e2ae20b7c4c902de03ec5a8802501562d3c0d98b53037a2d5c1c4849d0f221d0c5aa856b12fe2354572845682df2d4401280ab169e)))) (q (q (ReplayFast.packedGroup 6 0xd600e8b5100160f645998b530f222d3c115872b0a42267434f89430256014c53987b5106200d2029caa316b100fe53987b5006b070419184d8803b002c00e803f169d007600e82af06e2014c5aa401d8032002c5a8801d143a15ac57285a1166615cc30c401d96aa013c5a8800b16a600645ab801d003600745ac803516a5006e5a78b3316b2271430c8adf16121bac44d801b0b4208ac6398101052a1154260826505ee15740f789730512191c26681310f6200bc12b80bd02e21a44002401d969e013c1578b5700522d4c00e803580322d440058295166603ac01a855c803b013c5ab8b550c020e1c00c804f16a2002c5a7829516a62d5c59980eb0e56007401a850509460c6c5644053899a03342c3404f8032002c27a8b50809b099410e403585022d3c115803f16aa11542668035170214ec04386ab0885002e0058b50807b0c041564035907e151a00bc0e71db60152005c00b002e168c005401796621602006c4b50872003429c803c8017048c00540138a7e0192005c04d1df2380400c8e8919e20d5c5a78d8903261a242958531002e134c2668f6d0892014c74d868b10621cb40058017099a014c418801909a62d3c026804f02662d4c11581530f4e00d43458e011d1233c41ab8b4f1b12064c344852b0a623a6c3968dbf10820fdc5c188c31b9208ac47d81331062134c08f806b04222d3c09984cd1eda134c77c8e89002623545cc401380262c242e289050a760f5c2cd817708da05641e1403596b22c2444d80f510262a24492836311ce23a41ef83c5024e06fa005cd750a4229cc0c1809b006a00cc4fe843d1d922a3c57d8a910b06002c2ab83f7002501ae6c4806b169d014e00b84cd0032134c5a7804f01b2005c00c8b4f02662d4c11581530f4e13342698053169e08ac099811f02ca01da06cc0eb14e6060c1288b591592128c5a9822b023e27346148099029a18f204ccb4f16b2117464382eb0b96318a029cb591136239c584829510620d8c0da899d10262a2449283c5115a0f7c2cf8190802f362467880d91aea27f4539879f01d638047448357169e064c344852b0a6202643458e9b0e5a20c45a9822b009a3ce477c8019052a267429a862d031a1414764880b0dce160c00587eb07ee14cc072858f002e2d3c67883571b12064c70082f2802f133c76680e7096a03745ac80171eda052c3da8117081a014c2768a450ef1037607585350a0a0a540c6880b10621b9c4ce8a730a421e7c5848a89022a207442a80830a5a153450240d99c023a246788357169e36240c986890a5614c404c868b1d361cb45a9822b009a3ce477c804f003223ec5c789a30fa6341403887a70b4a03440678629015a21040298e8f099e0fdc36b862f066a03644ce8b4f026608ac58489051512140c29d817316aa06d408f878b0b3605dc0ac816307a213da06ccb5900f603647b6407b96b23d2c29f862d00f502665a980f101322c2406e879f052a03a40788b5301d6026458480dd020503a653985210a5a1f6c2a680e90b6d040e14a8b8101532c244ce893f10262a2429a80a881bb29cc290879f01d62d3c115804f023e246414a862d17022d5430080dd16be0b6c03b88750b4a14ec1c6851100a6151c32c850511821b240de8906813303c4290879f169e2d4c115804d1e72013c00c8b59123218b404c8b551eda0124300814b055e0e1c4148875048614441d683b7077230b454e84a314a22b2204ccb5901d62d3c02780191d120a543168b8116aa3b2430080dd040634147008cf106ae2d3c6c481930d1214ac2988d75025a1a341fb86b90b063b5c1158b591232117408f853f1e963be46438875071a043c2e88dbf0076074c04c810281bb18b45aa879f029a2bdc06e40f1969e2d4c115804f003204cc4d187d30226033c068845d01e204ec3c58b5504ea1bd45a6411396b22c240b2807702420d8a06ec14d029205140eb8aa7088604c204dca731062026a035c07114e605944a9817c80c72d647a5853f0e7a01aa030c29502de03745af404d80322b8c02684d30c3101365a7816f16a608ac0a987a719e20d5c6c481930d120064027804d1df23804744820316be341403885a5019e18a414a860700a61a341fb8061169e05bc5a9822b02a61e9c5af85a500a60a5406780d114d605b402780dd1612036c082885901e220c44ce881307d62a241b181b5078a122c45640619d3616240c68b8311f602b46df84cf066a03cc5ac8f4b16e23b5c1bb8f6d1bae05b47448cf106ae2d3c6c481930d1218a40388d050c0e1a341fb8e9b170614ac29886b90d16230c072806101ce3b6c25a843900c61c3c7738ee90d262f4c4a4833108a219b2079c99d1062162458484991512045412e80110eba197c49040dd819e03440b68b5908ba180404e878b154e03ac08285111702239c1da89a50e75036e4738a5c81b3175c014409d8c0204ea034c55f1629013e027801916ae2cc447188dd0b5a16a433c404f96ae006402784d312d1013e5ab804f16b2042c5a98b4f045605bc5af81530b4a1e9c0348e011d1233c41ab8b5716a603746828629169e2204344852b0a62362403886070d1a0fdc35c8019009e2d644da8b090a72042c7a4829515c63cdc0dd815b1d92160c76b810700922242034c191106201a202ac4b500a9013e00c8b5716a6037414a86291a0a) (q (ReplayFast.packedGroup 6 0x2d3c09984ef175a068c0d08ec916aa3804380870d00aa2d647a48813151220740aa8909161222bc5188dd71df206d46ef819b0d5a2dd476b804910be133c18b800c80ab2d3c099814f0f6a11345738163157500a614585650781004e7648e01000a1a2c74d8b5119e20d5c6828629052a00a47b681af1df2004c0028ec91c0233c41ab800b00523db402a8b531b7e02ec069868d07ee14cc3458e9b1d120204298872d0b062eb479c8b57035e3be4418899d0c5234145a88b4f1b1223ec0998071015a133c766807b120a27145848813151214ec03180050052002c7008f6d00aa2d4c6df8f3916a22d5c74d8ec90d163a246788357010214c43968583035e3be468280bb01a61a341fb85331b1201c45a7862911f602b4267807b120a14ec5aa8133175a047c1eb859b03520f440ab88d680c73d2449f888b06c60bb4010812105163d6c36c8180802735d40c6812304ce2d3c6c48b531bae1cbc1c2858901ba06ec1fe872d0a663ce45ac8f4b099e160c0094055805200144188b51052a16244b489bb16522d4c026802f16b101364dd85891062112414a899d09322074079825d0c060612017cb4f02de29ac1be8a5b05e2233442e402996a600bc76480050d163a6c7008e8919e20d5c0058b531b7e0204298872d0b0602ec5a880d30d1a0fdc2998028805f00bc5a882950b120632017cec9000a1a2c74d8e011d1233c41ab8dbf010214c4396858316a202ec6ba8267108218a468280e30572062c162853301ca19242678ecd01ce3ce41e78b57035e048c6c48dd71df2037400c84b51e961eec1b2857501de018a014c1410342068c3808bad133a3b245aa8e01106206bc77c802716ae3ce42128dd71bbe00a45ac8f49120a27145848813151204543de8b4f0a76222c49f836305da2dd409084930516133c0d481890e923b3420485910f7e00842488049112100a60148b4e804f20c42248295133a25a42c48ae313762ca45288a430d1e231412e864f153e009c457860308de1dfa013c99d103a231c2068b58804720c4539852116a221e445a8082800b2d44316800b16a600145d784d316aa2d444b48b57004a234c5ac401b96b23d2c29f88aa800b001400581a516a50016011801b16a22d3c5a984f516ae2ccc224802716aa002c0fc81f703da00940d08b59020213042ef89c5009a09942d0829511d614144b986a7021a04c432387b1119a29fc1998005005d009e19e80238016008c0d28b528047002c5a9802716a21e7c075802316aa00945ac89c5052a2e0407480a8804f002c5a98b55004600945ac8b09036a3b5c00d8b5316a206bc77c80551e723b247008e8919e20d5c5a78d8903261a242958531001636fc42083f70d72160c5aa81a10346232c03f80710c5223ec68280ad11da03942c78e8f004600947a48b591b9204cc5d68a071eda0324083885f1eb63d7425a83ff1432009c2288edb1d9a0c545c980191bad0156011801b16aa2d4400589bb16a60a540128b5901b6071a012c60100d5008e5a88b571376008c0dd879f0abe19a2011c00b00460ac415588c916a5008e5ab801b16a2002c4b48e011d1233c41ab8b4f1b12064c344852b0a6223ec099802315c626ec5358f6d1d922d5403f8d0500e218a4600868d07ee1ae42c18b53175a02b450388ed01ca01542d2879f125e3b5c064885f004a01ac1348301059101560118e0119e20d5c5a78d8903261a2447d8b5500fe01c4600868d07ee18a46828b53015a04cc0058bad140e2d4414a801b16ae26ec02a80a30f3e2d445ab8ae3137629ac497808480ab2d4414a8b5715c626ec3cf8b5714d62d4449780ca80472d440328b568037006c00581a516a5006e0d78b5500aa2d5c0058b53175a06840d180730016068c5a7814b08aa1334157807f16a216c4205801b004501ce0528b59138a2d443cf829516b203a407581028047034402d8aad004613ba02ac05516a20196598896880ab2d3c5a884f500aa01945ac89b50a723b2467883571b7e02047448e010a6202ec26682af16aa01fc3148d05110221041fb86b90b0637245a8816f14d62b8c0058b09112236240388b53099a0abc5d681a300e6102c068805b155a13bc0b0854280e701245ac8f49099a3cdc4498ed7020d01965a88ae300160abc266805514d22d540b7806516a501ae5d68919119101961578029099a11545d6898909c206840d189190ed6061c573844304ea00f406b850d04da037c24b8b7f07e60f9a02acb51049a2b8c4dd8a510c31014e6788d050c52135200ccd89169e18a4060400b969e2d440058b330f2200644f0805300162d4400c89cf052a0bda029c7890256099414a831a803300640058b330e8d013e5998b5515ca15ac50e8aa911aa1864362831b13c2248c3ec4035966603ac3b28b81025624d200cc00b067a006200ec7310355002600e8b4f089a14843c8844913c220c4004869f14e60aa430c843d0296073c4c4401d8efa1e04290879113c220c45398bef0552186421e8a81151e07cc33f401980162ccc01a801d169e013c5a8800b0032014c41a82b700aa2d4c5a7822b026e0a545ab844d070e046c08f8665081a1ed4643890504ca0c6c34286190946128424b846b15ca2c7c5aa8073016e145202acb5902022a243a94053969e013c5a8800b003a2d5c26687c116b204044098a891315) (ReplayFast.packedGroup 6 0x25544a98011190e27a403a8057023900ce5a7800511d2239c0188b5716b21ebc1be803313a629cc31e403391d2239c1be8b4f000a00340188b5716b21ebc5a98b510066048c086403396aa2d5c5a787af006e12342478033119a139a01bcb4f16aa2d5c1358351086a011c09a875108860fba019cb4f019a008c2ad890b12b229f2018c96916a100b653681468053097c01e4023969e08ac099855b02ca054a00ac8eb002900360068b50802b238c185400d835e3be40918e0119e23414314801b06ae1dcc1fb872f1bae2d4c7648f4b16b200145a78d890456047c1fe86ff0b0625a45ab8f390a7e1ebc7b68029004635d40068dbf00321eec74886d70d8200544558ecd13e20c4c6f58be1106229cc019895509460262006cec919e23414314801b06ae1dcc1fb872f0dfe160c6eb80051d361b8461a88ab002a0032015cb4f045602e2014c8cd10622bf2011c4350ab6057c12a8618803722045a7400d86e63b32005c6a1154100265a78047025d0016005800d03f62d4c00581a5001a2d445a9800500362d3c0048b091062191c5998339036a157409c822b0656099200dc01b16a2003441882950392218a00dcb4f16a600345ac800506722d4427a8b570f820ad4005844d023e08ac0d4802b11910026599820e800b00345518b5300160694002800d16a22ccc0918746800b002c5a9800d16a21e445998b4f045613d45ab8449009e00144188b59070e11340048b59169e11345a8800d09ea2d5c1c38b530f222ccc115811f000a013c4188425026e1f2c0d487b5190e14ec014848b118e28cc51e861104de057c1de400989c603ac00485210d3e29cc32c814b0eca00dc21e804103de03f40fd81a3131204ac0f987010e3a099427c870d0a96141401f8b1f032e0c6a009c83111662a04463400d801600340d28b5280232d3c5ac89530141003600684cd030600342698b51002225fc57288d5076618640f08891160a2bec5a88449000a0a54309831b0a2e149442140119c0236fc00684d3099a06bc77c80050d163a6c7448cf106ae0204298872d1d92160c05d8b5112d23ce45ab8f6d169e36240c988411b920fdc299801b1d9a133c14a8831089214845398a87087a00cc3d18b0517ba0af2006c00d11aa2d44572856b089222445828afb094a20c4049400d80222d64002800d16a2271406e4011800a00345a88011138a0372008c00d16a235d46788f4b0046002c5a8800d00222d5c1c38013019a2d545a78233089a052c1038b530342068c11e814f13121c042218091033a01f421087e31079008e7b68d8913fa00745ab853f000a3b247008cf106ae00346ba82670d122d4400e8f3910820fdc299868b1d363a2429585310e5a160c0d78ef900423b3426782f2803b1e7c2c4865700d20412008c24d14a225a2006cec9000a1a2c74d8e011d1233c41ab800b16a636fc04085310e5a160c05d8b4f1b12064c42083f70a6603946e48b51002603343cf800d1eda00c40058b51000a004c5a98dbf169e33c41ab8d89032637247648e01017621041fb85330d163a6c74480810a621cb42c180e5001a3db4066879f008e375c6ef801112123be400e853f0046012407d8475051a2dd42678ecd01ce12d40168ed71db5012600280110092002c5a88005002603345a98b4f0f3e00447648e0119e20d5c6df80bb1b12064c42083f70a661a2c74d8e89010214c4396858301ca37240068dd7003a008c29f89091df2377c0238f6d01f20424518828d16ea133c76680e7096a00b476b8eda80632d6448489c516123be40da83630062375c6ef804901ca3b2407c828b021228c45ba84cf1d9a0162018ca8916122714224858915c625a4307802311222ca40db88e908e20f145c3402395122c244e28ae300aa22444758023141a06e4490402394d620c424582c305f2207200ec00516a22d5c4b48b29009900460058b531b7e2d3c67883571b12064c6e48dd71bbe004c0238b51000a3b2470080bb10820fdc299868b1d363a2404085310e5a160c072800d1eda1e7c7a5801101f611d41468b75099e3b3407380310a7e00744188b510b122b8c4dd81c30abe00ba00ecf391dae0072008cf4b00162d4c6df8b4f19e20d5c6c481931b92375c6ef8013008e2d440028ec91c0202ec42083f70a661a2c74d8e89010214c4396858301ca00347b688310f3e00447a58ec9000a1a2c74d8e8919e20d5c6df80810a621cb42c180e516a203e40848a31051a2dd42678ecd01ce00c429f80551e72206c0d78ef88023018c29f801116a636245a7800b1b7e33c41ab81931b9200147648e01017621041fb853316a2004c3458e9b1d120204298872d0b0603940068f6d008e375c6ef8063091620c43cf858914d626ec3d689dd162a157c017401180ca3b342678b751bd637b42f0876d0022008c540871080cb3ce47a58f6d000a3b243458e9b1c023a2467883571b7e0204298872d0b0602ec5a78d89032621041fb8533004206bc77c4063800a122c4188b5108923b243458e9b1c023a2467883571b7e0204298872d0b062d5c79b8ae300ca25a44dd80ab1df22ca44bd8ed7002e3b342678b7517ba2a04008401781ca163c01080171db602bc19b89e480ab1594418844912d229ac45c82a71652277430187ac80632d5c79b896912ae00c2024ca8910620042006c831019a))) (q (q (ReplayFast.packedGroup 6 0xde00780050112133442c402f801e00bc002403581a2033c4648094805f1aa4201402d96ae2d443cf800f000203b4015cb510cae0f940cf81fc804f001400782a3083a1102007c00f16a1009645183e080472d5c5358001136625c441d80051846216c43288b514021662007c1af001e004e14a80eb1702148400080051512204c4ce8535031a152428285c710b6219c2ca88ac801f2d4c5a7800111a6004c0028295004e00941158133001e008a013c001138a001424c8a89102620c4062898f0d360df442d85050b8d00962908a73052a00044e2800516ae042c14e88e50df6036c42888670bb20df42f786310c2627b425e4023800a0a640008351002f2c244e28a8910262674418893f002e222c04f8307068d00862ac8038802f005c17282e319050076297816702ba2934456401b9116066a00cc79f052a184c4f1825c802718b45aa401180022714281400997b22d5a001cae50002271459886e2800300040018b59073215fa000cb5900062d4c0008b5703322d42000c683000205b45a8400180062d4c0d28b59169e08ac625811f093a073426480050a8a26ec1818001156a2d44008806701a20a545948b23157e2b143a58013133a00244ce8b5114da1e7c32b86fb0c6a251c43586330a5e2542004c585106a17341448aa70eae24a2000cb51052a00244188005000613244dd830306a20002009cb53169e08ac0d28b5908ba0e7c63f89db00dd00463cf87d3164a08d45368657128e146c2d5400196a62d3c1158b5914da004459a895312aa000459280d10025005e1b38b58802701445a740118a6a1774016400d82821c2a004c56b07c9000e5a88b4f001a134c0018b590d3e00245aa88d515522f1c5a984a313c2047c3b2812b03e216142d3892c801300145a7801116ae000c00680090d3e134c5ac8017003227843b2812b03fe1ebc5a98aef125a23a42af85fd0d3e1e4429485210082004c54785e903e61cda00cc003001a134c30c8009000a2d6400c8003001a134c0088b570f52001200cc2550cb2138a00bc12300060034269861915b62b7c5a7801116ae09bc5ac8b53023e002434b87c30f6204ac0fd85a1000a09ac34f8791002e000c00684d3000a00443d48b56802f095429086590da61b2c1298823032a26342f8841709462c7a004cb53002e2d3c1158008802f2d3c002801116ae1ebc5ac401189ea000a004cb5916a6047c004400d800600345aa85a10f2224f402f400d96b2000c27a8b57169e0a542d080050f5e00d400184f516ae2d6400281af169e1ebc2d08b53166608ac14a8791001e00344ce813316a61abc35882f70a0a173418d880b1236216c373400d8f1204ac00187910b422ccc3c487c30f620a54002882b0026186431e867f10e621bc31385ea8013000c5998295014d000e5a8800d185e2c8c3cf8023000615ac5728b4d018e1f7c00b400380223ce4006800516b200242698b4f16623be43d78f6d000635d46788d8913fa14fc1ab82670d12008c74d8e011e962d547648dbf0e32210476b83f70f1e160c6eb82f30dc2163403c8735122e217c7738ee9066e25244a783310f0a072a00bc97f106214845398311036201b44d586390c6e004c27c401180060072004c003003a2d5a001cb4f0266000c1198b59008e00342698005185e2cc40668203026a081c3cf801113fe031c5a68b530cb2128c2da811f12160d3404b8017086a116413085cb17460f1c22284fd08b6023c1388008802f2adc5ab4011969e000c00684d3019a001409a8b3116aa1b3c2da8b5280072d443168b4f001a008c5a9800316ae375c5ac80050f5e3db429f8f3916623be46788d050c52006c1ab86891c0236fc38c884107ee1e3c76485831d36134c7a58d8900e20bcc00c86e101ca008439a8ecd122e2e4c23a8b9101923b5c42f4003800a2d6400187af0049000e0118b5316a22b8c32b879f0c760034617894714da1bec4358dd7000607a445c86531e6e2cc476b8ef919e23414314801b06ae1a247008dbf0e3221041fb878f1d92160c74d84d31e963624008822b16a2052c0134011803201c40568f6d0dc2005c0728ecd122e2e4c5c88be101920042012c00d185e2d445a98b59052a20c42c4802f0319008e00684d3000a2d645988299004601fc5aa8b5115ca1b0c475856b0d8a24ec49b8b53045a2ca45918b4f04722bbc22e805d023e0acc0bc84ab0081008e011862d16a1008e7008cf106ae3414314801b0ee60fdc397802316a236fc002800d16b22d5c59882991df23ce46eb8b5309a63d2c5aa8ec90066003c3008d75006e3b5c15c80531eda0bcc37f85830c0214fc5a78d890056009422e822b023e276c3dd80ff190e3a4401d80b480472adc011403782a20442018c08910e9003e14c803306a20274007813f01a2010c1948587059e0b1a011c00d09a62d4c0118b59169e2d54012806116a1008e5ac8b53000a2d54011803116a100ce06783608063003461782950375008e5a7811f045611741a882990046156c0d4806b02d605a41698a3e802302bc39f400d96a218b4006400b8f3e002a006c033169e00c45ab8b59000a1ebc5a9811f001a08b400889d3159211640a4805702ee23344188afc80232d44091803300622d5c5aa8759169e2d645aa800d00622d5c5a980331592128c002811f045a09ac1a8883114e6) (ReplayFast.packedGroup 5 0x2714007800500322d3c3d78363024224fc0da822b133a0044544842310260024248801b072200d400a8831013d006e4ce800f00022a2440987bf02e613b414583d48013003c0018019169e00143d780011612271449f81b5133a003c54488130c32293c5918b29100e0bb405f85790012252c278401980062d5c5a88001136a2b8c5848011001e001400d801f0736006200fcb5316ae2d3c115800f029600141518b51000226d4571819d0f6a10ac53a879f0cae00b4218401b801a2d5a00cc015159900360008003136a24fc5048b09036a2d44544800f12d2293c5918b290a7a0026007800500220d44151800110262d444ce898f05da15942bc847d12be1e6c43e4003801e2d3c0a58009000a07545a8801116a6000c002800f02861e7c000852114e603b414a881e800700240078001161205045a7822b00062114002800f000207545448813133a2284206800f000a07544ce80011512204c070802111c6006a001cb4f001e05040d28009071e000c008800500960a8c1a88303001a009c0f7843316fa0494229801f016604a2004c00900222d440078b53169e008c20983a507462d5c5368005001e050c61d869f193900265a98b4f003200245a885a309ad0066011800f08260e941d1839913a600640048b5716a2000400280310112040421483d914d60354132828511ca04f2016c51b0ffd008e011800100222d4c5848005001e00640048b5716a2204c4c8879f02862d3c33e8a6d0456168c54489b3108a222c1b189830242258c456816701620b62011c00116a60694007801916ae2d4422589b314da1bec5078b4f029608ac624827300dd00665a98001001e2d5c536801900222d4400281430f3e2c2400489b3096e14ec4708b1b1116260c13d85651629006600485a316a22d3c01c802280132d4c0028011001e002418182a30a1a0d44552804b03de0344067842916fa2d440d2812516ae2b8c000830d04da06940078429000a0a8c5a7814b08aa0e0c11589a7084e023404882dd00ee046456b400996a600245a8800116ae2b8c4d9802c80132d5c0088005001e012c06880cf08520004584830316a22b8c151849906a22df400688cd1366267c14a80ed04ba2d3c327847f0072222c0cf81728007003c266800900062d42004c011000a003c151803316a215ac000879f1612235414a80450012148427f88f70b8216fc12e881505021aa400c802e80132d4402280088033078c0a8400980022b945ab89b5142215ac30680090bb20062008cb51007600445aa403b800a003c15184c7169e052c5aa803b071e100a01dcb5116aa15ac5ab879f0ccd00e63d3879103a1)) (q (ReplayFast.packedGroup 3 0x40038b4e8003003c266800300020b0400880090016000c5a8800f052a001414d803316a6000458489c5169e052c568803708aa08ac1c883930d522a9c140805b0f3e14840458015133e2b245278a51146e2c8c594817b0d961b34325825d159a17f440785710b821ca401284ff049e13a2005c00300020b045a98b4f0456003c0a58011000a0d44004829b00660004005800d002d002e0008a89133a204c0018b57136a2d4457180091612003c002867d0706002c53a80c30f3e195c4d4802b01ee239c436801d09bd0036007800500520e743b5400996a62d440098009001e001400c8b4f0f5e0032004c0011612) (ReplayFast.packedGroup 0 0x16a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000080a00000446000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000080a00000446000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000080a00000446000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 173, 174, 178, 182, 205, 207, 215, 235, 243] 0x808000080a00000446000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
