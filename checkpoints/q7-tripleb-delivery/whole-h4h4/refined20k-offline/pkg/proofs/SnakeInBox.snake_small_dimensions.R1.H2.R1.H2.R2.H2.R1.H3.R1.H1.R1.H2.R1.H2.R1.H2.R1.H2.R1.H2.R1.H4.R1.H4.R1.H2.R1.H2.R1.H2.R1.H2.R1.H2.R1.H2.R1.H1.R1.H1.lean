import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc576)) (leaf 0x1822844e821)) (.fork (leaf 0xe615429813) (leaf 0x6704e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b21642a849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12689c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1736df2a0)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb215c23817) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 55 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x168eca592)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xba15422815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1161f5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1656c3298)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1aa1742a853) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d432835) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11718f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14f86e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639c718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15687c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642b849) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1111d3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c8e8)) (leaf 0x15629451883)) (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2b9)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1181df)) (.fork (leaf 0xfa1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x176ee65ca)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1ae15c29817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722d44c839)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e8ec)) (leaf 0x15229c52889)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1558fa)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c31847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14d86a)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x111197) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1538f6)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1706d929e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xbe1642b847) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15787e)) (leaf 0x1762cc49833)) (.fork (leaf 0x1b21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1422744c821) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd578)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe616c2b853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2b5)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1141df)) (.fork (leaf 0xf21d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1622b45582d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61bc3584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 50 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1696cb594)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431845) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21c434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x181efc2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a85d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x165ec4298)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba1642a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16f6d729e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce38c51863)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1887092ac)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b819) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1b42682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x164ec2298)) (leaf 0x1c629c51883)) (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1161bf)) (.fork (leaf 0xd619431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bd)) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1942a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1776e75cc)) (leaf 0x1da2b45582d)) (.fork (leaf 0xee15c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2ec598ab)) (.fork (leaf 0x10c15d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16c6d129c)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1857032aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1686c9590)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1aa1642a845) (leaf 0x15222414809))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646b859)) (.fork (leaf 0x10116f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x10817b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1508f0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18bf102ae)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce19c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1626bd296)) (leaf 0x1c22844e821)) (.fork (leaf 0xb615c29843) (leaf 0x73066))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x173ee02a0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1696cb29a)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1aa1742a845) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x10a16f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xd219c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3584)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1aa15429845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac33863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239454869)) (.fork (leaf 0x15623445883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a6ed2a4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c718c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14f8ee)) (leaf 0x1762b4558a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x102169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1568fc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a25449815) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1646c1298)) (leaf 0x15629c51883)) (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bb)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1776e72a2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1ae17c2b847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc29833) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11218f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x10815d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 51 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x1722a453889)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c436869) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x184f022aa)) (leaf 0x1762dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1686c929a)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215422815) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x114197) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746689d)) (.fork (leaf 0xe618c29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224446889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c71867)) (.fork (leaf 0x104a07) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x150870)) (leaf 0x1762b45582b)) (.fork (leaf 0xee17c2c857) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43b869) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1578fe)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14c868)) (leaf 0x10e1a1)) (.fork (leaf 0xb615c29813) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc35867) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1c619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x116a2b)) (.fork (leaf 0xfa1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x176ee62a2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1ae1642b817) (leaf 0xda19416825))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc31833) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d18f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0xf61bc3582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 51 0 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14e86c)) (leaf 0x1161a7)) (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437869) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1b432863) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15587a)) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021f43685d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f470881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4586)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xea1742c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153876)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16fed829e)) (leaf 0x1762b45588b)) (.fork (leaf 0xb215c29817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x188f0a2ac)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2582)) (leaf 0x1c62ac51883)) (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x118a2f)) (.fork (leaf 0xe619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2bf)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x152874)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11518f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f88f) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16ced229c)) (leaf 0x1d22e454889)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x185703604)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b21842c857) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce18c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x168eca29a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x10616f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10f1f5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1762d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x172ede2a0)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18c7112ae)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x115195) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16548044311a09e1a3c828430da0be06bc830430b94a229e451b430994a20bea183c87710ea05ba182cbb1181d0c0e3de8bf886032fe447687bc85ff20e45954215842a2fea17dca75146d0be64d589ad181d0bde0f78c0285eb1544633855285df267460042ed97f223b416942eb93da21cc3b242e58b0a31b42c342e393c629b451e42e1976a226216fc9eb02dd0b661e38c0085ab06bc36342d397f229443de42cf86ca0d7c0b642cb8a9a1554043859102e10a561b78294858f119c2318170858b083c5fd42c380122d645d68be0857f267c65a89a2857b2ac4559816e857726bc4d48176857305040b78ab5156619f433242b78a0219ba14ec7c117f10a6e5328a6f181d0a5e3e28bf8852b0da40b640ad97fa1a94056829e8523102c204816c851326846004285879a0f4c0b84283a10242420edc1db1db90a060ed8eda84ff076c76c427d83b63b5a13dc1db1da906ce0d98df484f306cc6f94277836637c2134c1b31bdd099e0d98dec833b06746f34263833a379212fc19d1bc509760ce8de084b706746ef41b98372372212cc1b91b8d095e0dc8dc484a306e46e1424f837237020efc1df1ad109260ef8d66848f077c6b2422f83be358a0e7c1cf1a9107560ea8d38840f075469b41d783ae34aa0e4c1d71a5106de68d81b703923432102c1b71a11080e5fb874484032fdc39f41fd97ea0d020fdc0b309ca04da0fcc9e314da28ca0f8ceef1de207be4a4833b1801076e76880011da5074e1058bfa833f2fd40cd819e83a32d4c5fd80651801072e6a0809f1a8506e66de81a51b7d06766ed8ddd03372fec0cd819d17fa208c60141b59b9631246e641b39bd206a46f5411982323652005cd6d001607740ef8da3036635646b48d79001636946c68d7e836736546a78c3b1aa1002e0f781f103be35ac0ee8d5d03b635340ea8d3f03a606d40dc81cb03a206cc005908f211a333a005c00b19b906ce0d98cea83a3074467a41cb8396340a0dcc1b91a2506d60da8d2283a7074c69841f19ada35f20f7cd911afd06de0db8cf7032233e20dbc1b719f5077e6af81a71ac107760e781db1a95073e0ee81df039e07240db8d1d1a3e345c6858d0d1a0e33ec0838cf883bf075c69641dd83aa34ea0edc1db03ae074c69741db83aa34f20ebcd250006349a0eacd33032e34d20e9c1b5039e34820dac1b9036a34420dcc1cb037234020e5c1d1039633ca0e8c1d103a642348458ccc83a7002c66d41d1836633a20e7c1b50392343a0dac1b9036a33fa0dcc1cb037233c20e5c1cb039e422c8448cca839f002c66c41cb8366339a0e4c1b5036e33f20dac1b9036a33ba0dcc1b9039242248438cc88393002c66b41b9836633920dbc1b519da06dc0dc9085210633120dcc00b19a506de0d98ce0836b06d40db9087210a331a0dbc00b19a906d667181b397ea337a005cbf119a100260048c91001506c60048c8f001506be0048c8d001506b60048c8b001506ae0048c7f0015001e0048c61001500160028c1f000d06a60028c1d000d069e0028c1b000d000e0028c19000d00060008c17000506960008c150005065e0008c13000506460008c11000505de5fb8bf3181505c65fa8bf1181105be5f98bf7180d05b65f88bf5180905ae0058beb001105a60058be90011059e0058be7001105965ef800a82c72f74005416197ae002a0afcbcd001505765e4800a829b2f1c005414b96c6002a0a4ca950015051e548800a828b2a3c0054143929a001a0a0c91b000504d648c80028267245c00141319222002a097c829000d04b640780028257203400141299016000a093c8090005048e3d5800682431e8c003411f8f3e001a08ec7630005046e3b08002822b1d7400341138eb6001a088c759000d043e3ab8006821b1d54003410b8e2a000a084c7130005041e3888002820b001c38780048207001c38680048203001c385800481ff001c384800481fb001c382800481f7000c381800081f3000c37f800081ef000c37e800081eb000c37d800081e7000c37c800081e31bbc00440ef8dda0022076c6e9001103ae373800881d31b9400440e78dc60022072c6e10011038e36f800881b31b1400440d78d86002206ac6bb0011034e35c800881a318bc00440cf8c5a0022066c6270011032627b8008818f13cc00440c589e20022061c35b000903061ac8004817f0d5400240bd86a6001205dc351000902e61a78004816f0d3400240a586960012051c349000902861838000813b0c04000409985fe000204bc2fb0011024e17c800881230bdc004408f836e0012046c1b5000902260d98004810f06c40024085835e0012041c1ab000902060d4800480ff069c002407b834a001203cc16d000101de0b5800080eb0594000407381920012038c0c7000901be062800480db030c002406b81820012034c0bf0009016e05e800480af02ec002405581720012028c0b70009011604480008087021c000403d810a000201dc081000100de03d8004806b01dc002402f80ea0012016c073000900ae0388004805301b4002402780d20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x76c12e849f1d81097623f8ece84a30a04128849f1d7d094623f8ecc845f09fc117849f1d7908be23f8eca840f09f4103849f1d75081e23f8ec8840b081413b81d71ba6097a102c46f1bfd072e0e5826904ba09446e841cb88de37f20e4c22f0896072c10381c9040a12021f4c3e917f905ce0d281c7032605ca295c0011286247221dc1b117a91026000843a880723445ff43e1855e0604204840286df19f41b74377834a0dda1e3c593078d0f7657a8af707c20f721dcc3b917f1149e22c8c6d08b5149622e8c3908ad148605d80c10aa1145e0f38c4503d1141e46a8bfe8197069c06545058afe300a281c8a117f913f644e8bfc89f7227c5fe44f991362ff227bc001123906b60d68b6689eb2ba460144f395e2300a278caeb180506be0d78bce89df2b9c60144ed95de300a275c99d1801139e0d886ea89c71ef45fc44e18f7e2fe226fc8d717fd13764698bfe858729cc161430f80020c3a26dc0b517ee1e5a15fc2bf180113660d2817289af06a4418408b832e022a018c191006108461088bfa89a3160460144cf8b0e300a263c1ad0c6108361068bfa80fb000c03e42fd834a2042151c2a317f90a961528bfc85430a845fe4007800e0bf2153c2a717f90f061e08c00898b06c45ea43c9879230021dfc3bf180100260048be08987065c3b244bf91aa2ffa12bc8d117fd091e00486f283af095c5fc82471b6235fc6d38da91b661fcc6ca8d991b0a35b40eb4247848e35fc6c28d6d03ad12ee5258a3489730dcc1bc816c86872fe43948342896f2fec0c68219042912d6174805f026d12ce286816c8903120468c431186224152258c31120a5091e1238d9e8397072c6a2444b8896354a257cbfd01660ba414f44ada0622d5481944ab830a023c13943d59e820f547a144a99cf622b473e44a79cf622cc73e44a585e213a43f381388947294451a44a192ea1cb45fc449f9d6e0bc475a449d9d123a2c73d8e7d1cde317c733449b9e8226c47a1449991322ff224bc60d18022d6c3038c02892b06642c3421384262fea249c19517f512465c38b81181d123e191868d0a991236191867d0a99122e30581bf0bb5122641a883d02dd0bc61788bfa878b0f146004487907e21040b744858a12178c2a644178c26105a241c1910e2d077659c8976839f2ff440f88a7113906e64ec89d502dd06d62328461181906ce7a083e51e85067651b8cb91465002e0da8483036606740ea8dd90372002c6b681cf1aea35fc6c4400b9afe07746c68da1001636ea241c46f1c0506d670a8e13090606d4702448383aa3754131827904b311bc70041d584b2120c1238da103aa07746c744839b6e091c6ce8d951b6a36a46218da6848f07546c58d6d03af06dc6b841d5836e073c6bb41b7848e120c24281d503ae12040db44858396351a241c44b1aa9120668a80671a2d11fe76180071d8911f677e80051dfd11ee7e184e91f8111de8138b412051092683881b120e5077e83c800920f507760e78d7b03be112c0ee8d58839f092423b81cb039d11de2258d5688df37dc5ff88431bf107c677881f118060cfc777429f853e2ff2228c4ff0595113e0c78219042511365fd821d00b20b12225cd4f016a3542224cda71b521ffc3fc817680932fe43968bf10091083e528871f12dd082e5fd820b00fe083a223c3a1073a10ca222c729088729444b7443f834e05c221eca510e5225ba21dc33306e60c3a21bc8a9114e0aea21ad0070b4a4022211cbfd07d21086055817085530aa45fe441f80a2015c137441d80e601b4137441988a602dc22c4417867215fa20acaa3154a05ba209c061077d10463f68176881f08cc11a816c881b1f0c5fc4409986a09ca203c1bf080b060410c81ea88070abc0c0827480cf019c5fd43fd8bca142c2a643fb8b22164c0b843f98a42147c0b643ef8bbe179c60643ed98020f1461583c886bb27044e5817681af001406c80d706b90fae33e85090cdd0fa614f82a501020f9e158817087c31fec3fe8c0e87bb2bec57b8af515f205dc3fa87f7181d0f668038afd20110f5e1eb850716450f5e5918aaf18050f1e0c182f48787164c0c18552867b0fcc19e43bd94ce29cc60743bb9002200c60743b98ede1ef21dbcbfb18020d4c3058315077e082c05283b580fe05c216fc9ed05bd0ece4f58a348763415c35a9058875f27b451a43ad916a22bc60743878c060e1a1d5cbff120621b446b43a991da234a1d3c68d08550e9662682108683300c49e834115fe2c1460743a3955a2aac0b7439b857625c21c9c3c318010e367188e46871339ec15a8e7c870f0ce41e542e197fa207c170437d980620841be434b8a020d2a182cba706090bae3b382ea870b294451b438197f6085462782c486fb300c5da82bd06f72bac65a8aee86ef205c4084375a07606b481e437194a20bea1b7c5090cd90db67c784691f210dae803900916162c340bb436987e6199a1b3c3f30cd10d867b28f7686b73f340d58fce86a3416c1a843598cfe199a1abc5090cc90d16310834486ab235c5ff43539802182c1e1430d861a41921a8c30d20c50d3e57b8af5181d0d365d68ba3181d0d2e33e866c869319b462d8662868f2bb4601434397f223b43df434198062ba46618aec867b19f4333433b8d020cbe11b866886571a043344327885e319c218431597f6182c1624313a00e)) (q (ReplayFast.packedGroup 6 0x1a9e3538bf88e0f027c3bd83268e0b18142ed46e396721b8a381c97512ee1cb45a081e488772cf421d4335866a0c3a380c0390061050e0a184ee8ce31a54338866e8dff02340b846c59ec23dd47c386c48dfb0aec0bb892d12ed1b4636889768df70f6c0b846f9a002166435e86f7a022404c1898ff51ff51bd649084f68de73fec806422d9c5608b471642e59806063c2c982e48de339ec45b8e7c8ddf1a1c27346ed9ede1bae7c18f98836f35fc0db438f871e0e440f246e99e3e3cd2373ce2b044238b223ccf8f08f23e42372cfe91ff51b8e5a086d88dc3394472c46df830e09b236dce7b117639f236cc1870aa51b5659f8b248c2b18545fd46d39dbe0c9477046c58b0a16942c38fad0b1209fc36246d1992e25d2366c92f03b91b2e3518bc318051b1e7c38f9a8913122459246c58b1e3f8435e86c39fda1b067ff90108d7f40c430a90328d7b151c23d830d0a9209641a882788d7722a40bb46b99cb239ba35bc2bb02ee24b40ee46af97f21c944b88113022a326c20646ad8eda130a353c7250fda1032350c5e509151a763948b4912dd1a5e2578693033613ba349cbfd0d6206642574113822a044c270468f948a29541a74689969e2cc459642a385463134152468396662cb20a6c14d181d19ee0f38c4703d919de19084630865198e43b86390c6a0c1a330c6a90691196e354833a8c9f095c65184de8c9717a40c3864b038a0792325c5e9030e0c6431d81e48c8f1c7c241463f85ba137a31ecbfd055e0634154463b838605b21bdc37b180518e641b883302dd18d639084828a3b14745578c028c672a8454c83490d46300a318c17b0c5f065426c462d82f606ec26c437790660dda315cbf90ef21fac14e46299486293c1a74627953a2a7c0b7452b924e13da114ca9d0a55088e1118229058d189657c8afb02ed188e17884de8c43087401f851685532ff41538c3d05510e965fd83a50589187641c8b3b165d14ae494852a8967142c259460f98062ed45fe460d830e17cc191848f1902152a303c317061d180619b830e8bf7060c0f545f78d02025421545ef848208fc0b645ed8cfe08ec33245eb86360c3a2f3c219043a0b1a2f0c1c104ad17760c984d88ba3146c28c816c8b9b17cc0c385c183c631440f245b9843208740b845b390722cfc59245b18cfa19ba1d5c2dd075516ae01f821d03d116961b68f9a8b473f9c7fc427d9fba3ee413e45a19f2a3e922cfcf6b1f0916767b58f7e8b373d1c7ae454583e23cc22a1cf1b1e6111fe78d8f3688fb11fc23e45419d023a5229fce811d3514f62968e6a8a77395473545399caa39c2237c46f1c8d093e1278e228a6b382471145339c12387224fc49f0a8a3e9a24fc49f0a863e5a24fc27b0a823e0213dc27b0a7e3db213dc25d0a7a3d7a12ec2070a763d22103c1f1093e3cca0f8c1f1040e097413d8ee683e307c478e42078a66081c29c8eac8a6714c429a8e968a6314bc2998e828a5f14b42988e6c8a5b14b42978e568a5b11bc2968e4888df099c2378e3284cf093c1338e1e849f096c1278e0a88ef13a4541437d81f203d41be42eb832e1e0c175437596ba1d32179cbc513e10a0e5e2879883972f4440340e185e60382027c621009d068e35b81a283431b6c0d0404b8db2012a0dbc1b71b32072c23b8dae84b706dc12d82831b350c461ba83108ab30dd42ac45478a8e15622ccd005202d165e80190168b23401480a458fa00640522c6cfe31fe516267f18ff08b0f3ec414045859f1a3e822c1cf8b1f4116067c68f9e8aff3e2c7cf457d9eca3de22bdcf3d1ea515e679f8f528ae33cfc7aa456f84ee3c9a0edcea103b515b675181da8ad739e474645699cee3a322b1ce791d1d15867278e608017002c71f455d801638f20dbc55d036e35ca2aecd6f1b0d077e83481de84f3419c0ef4263a0d241b212cd06720d907560ea8e26840b0754712400b83aa002c71441d7840a38320eac55d04b209e413181d703aa375a2aec2051c21156e1028e0e83bf41ac0ef430da0ba0c32188d04d062115668258310896341242584549a08e12c21bad02506e9151e811837489034084240447ba03e1202225d01b08950a067df828084ff3ef413f435b9f760d6c23d8fc686b70d6c7e945459f26150e7be85419ed214fe7ad853d9e8a14ee797849f83e23c6213bceed04ed09a6775826884bf3ba412f447d9dca09720f8c27b093e11f477181f11de511f623e8f00893f3c2c78641db9d66076a128ceb104a108be757822e88ff3aac103427b8a7209ec23f8ea9093e3ae223fc47f1d8d14e674985359cfe14ce73485319ca614be722852d9c5e11be70d8267849e381a12dcdad0395093e23b846f04ce096c6e78dab049d11be2378dfa88ef365c141cd6f1b05072668381c8849334140e441df8506077c124907683bf077c83f4283850611dc124907488ef077c83e437586ea40e423b902e86eb0dd48214481890240dc23b902c89030dd4820444b889640d423b902a88970dd481f4281850211ec7e5428186b63f5a13fc27f08f63f2213fc35b1fa909f613e847b1f8909f61ad8fd084ef09dc13e81f11df509f623e8f0884ef3c2c78a426984d209dc0f88ef884ef11f478342699e163c4a12fc25f04d207c477b426988fa3c1212fcf0b1e21097612e825f03e23bd212fc47d1e0509767858f0e83b7) (q (ReplayFast.packedGroup 6 0x125e37886db02ed124e5fc8a510e52138214dca4b146907d62de85b5058901d62ca85ad180605c45858074838f3e6c8088fad1ffe09fc0d2c7491fd9065619c852482f3182c0e9416391d22d14262410989321df40b8407f863a05c2020c17f0ca618dc03f86570cb21914020810917fe21b45fe817317f5057e631842e821305f40af8bff17f207d40e384d90336058c0bc84df02122fec1788493013e062c5288a3513c6275c29283b5085a13bc051849702f504265fc81a509ba29441698a3502120b7a0bdc44d02e1058e26c88e711ea23b413980810bca154c3b885ad02e1057e5fc8a5103ea05ec26c81a509462fe40bd8bff03ea13640cd81a511ce238c47a88f304da027c0af8493146a300c4f182df032a0f740b1829a832b2fe438f840c82bf07d426c819b17f605cc2ae850302be065451b44a389ba28d424982df13ae300c08484e309c2027c090842f085a18941928c63022625d214dc3b50e2106562748173032a126460180b515ea0a6c22c41c797f22dd41184195838e18ba03fc17f00fe071c5fd407f832a194c32c807f1552300a1dac2f70a490b5e22c8c6908ad07be0f5802d076906560ca8b6b09462fe20e1cbff0c720ea20cac0410c8a196432b8653032a2ffc329865910da2ff40bf82d682eb03dc079817517fd06560e1817b09b2066c3c189e316e2065460184f103de14920cac19517f51e0e26c8b7b0aba2fea307c4e51801171e032835285af05cc5fd4209816611620fac1c717f5033e5fd80cf006f30045fd805d0c160e4c01b8314839f239c3bd84e282f315745fd417591ca18e426e409190da2ed45bd407f8926136203bc1950a0901d60018176808301dc2e385e502ea1b2436786370ca619640bc8091092e1e0c5fd85f90c0a08242ae81f5036a183c5fd8193180601d40cd8bff10c2000c03f877503d20b5c02084df05a62fe43bb8231070a12945ba80b50286073a3c1c17d09b102463c1807504da09bc048878117f51e0e0bd84d882f30b1c5fd818b02f213623c0c5f90369073e0e7817680ef17940ba86c90d9e18dc329865900ed1dfe553852a84232fec1088c2904251df6178844c8463294451a40cf80ca0eda03bc077038e2fea03bc07702fe136203bcbff00ee1df4472877e80ef01dc03a826f04da020404882dd058e06d43bf823117f207a4013876714a2033a3becbff10c201dc03a846300fe23ac26f82f117f616e40c581e90efa0b123bfc07517fe20e426e886d17fa05cc5fd407f80ee01d401681eb00fe0b1a3bec027058d033e5bc8a34819303240678c0c8ed72ffc17882e90e76193a307cbff11ca21845fc82ed14a21db426e83b30c71157603a8173032a183a0bac5bf0ca619640ba8bff0ed615740e187708ed71dac04f8bf905a61ca439684dd17f607043be417582ea0b1a176cbf90e520bb23b8c2dd0ee11df610e85168eeb00d401581e88ee7137c17882148ee305ec016476b96f2128c5fc4769816604e23b3c35505e20b120bac1c302ea13640c58bfa8ecb060c2c985568ec7107404d842e8ec304ec02a81368ebf300424d8f4a8ebb13943adc0b308a510463f584108eb3294451b475784da02141384755818605c21abc67d06ad1d4e2f1848e8e2f01bc034826a885310a463c842a8df32fec0c7821904211b1652d8a61181d13de19284f68493092437c46bf84921c5c35f8f511ec63d2c36241d7895a38645fd8e050dce075c7108e348d7b092435e45878e2e161a13ec6bf0e2e09f2225c24908950d6e38b835a8ab712b42ad447d8da611f20f8c4ad0da607240f88f3684bf1b4c12f4531895a07242988e9a84d31b4c134456f8da615ba102c4ad04091d4625681d6849f0724256824e83ab12b40ea427b83921b4c256827b1efd081e25686d30392081a2a2c1c9095a1b4c2a2453d895a072429e452f895a0724297425d839212b4369825d1eb91d3e0e484ad0a623a52237c4ad039211ba133c4ad0392099a12dc4ad0392096a0dbc4ad039206da296c4ad039214b47384561801615822a3c2490a8d0c4612483108ab309242ac44818492120223dc24908f5163635f858c8b131afc2c4427f8e2e09fa140c7171f660a023a6c6bf1fbd1d2635f8fe08e8b2984262402d83ca00b40f5474383320a9a3a0c3891d111cfe5988b37181d0cfe60181770c4a24f41a342f7867e0bda236c46d017a05c239ec20d18aa085223acb2109b911b6236847518191cee4368bfc865f1aa419747399b521fcc6d346ed9ece0db4376473797fa1ac40cc82a087a307242568e1908dd0f3e1e783d118191cd65368a3e8e67291c51a473187aa3cd4397cf171e3d1cae35f87171fca3cb46008f211e6a3d447b18f731f0e3e6c7d6827f1fc23fb43918fe91fbe0d6c7d48f991f063dbc7b087279e963d341ea8f170a851c8e12490010dee16642ac847b0e2b0c342a483510e291c862438b2289132cfc244471b8c16186438ccb39165915764768bf8801712b42ae800b0dce385a005c20500151afe7ec851d1fb512b66e581891b9909262568c030d7e2fea0e4c1c917f21cb412447179f6e3ed45318bf88e2b41bc0ef47138f1a130a388cb7516e213ba20bc41718050d2e351834a8bf708642fd470f89d229c422e470d8662118c2924143828613b2385caa116f51a9e5fc87ed0e4a1a9c384cc9b09c1) (ReplayFast.packedGroup 6 0x21bc297474f9ada21bc3a7446f9ada21bc23742679ada099a0dbcd6d036d0e36437838c8a5b21bc6b6852c8ac321bc2b0400b90de002c7278e62861b0ec4186435187620d42450c6151ec1227e4378e4c913b21bc725489b8c2a3d8a365c2d1043607aa2f6c487165d172e52f872d09c5170e0c3867f0aad16de25d89db0b8616dc2e585c9076e15ac0c386610cfe22541a485ed047a2ff42ab86310d461b2c6448c0309da13cc41082f7061e05b40c881b88d77229c35d4899949628d2053c0a7027122560c3867f0a9909765258734840f21bc30a8d6d040e166c24e825c8e2b0ec42ac8714911f0e24732488d8302194c044827291173a1c728853a910b069c1ae4881967620e459246ab94ea28da34cc6990d561e7229fc53f045d21fe0c7858a90fb2ce45508b2490f7030c43cc08f02e1171e0c387fc893b3cac3c28f2c87630ec424e8c0320ae2f0c82c43b187622ff224ed0570d664162166ce75093908962e38c008447088c11281b4852f0a7464a8296822b04544ba42c9859a0b240b845dd83822fea0bec17d0bb921be72082391c851d065fe8e671ce61d0211ccbff10de08e45fe48779e8227047a1487582ae04e2435cf991029219e0d28ffe90cb1424431c6a9067918ee1918484838b071431d48598a8211f2429c3230cfa1552428c59d0b41212e33f82729087142433f86d89077060c0f4417f98021394032817e906b1aa4257417f9802182c1b183be82e705fc0b9425b9ada096c5fc47f19cb639bc3f84833813e0a721b3c6a906cd20c6523882f837228d2416c6191e710d5e33e850906ae3174336482b8f6616f236cc5e50db10cee35483f30d02199c643833a9053217442f816e8e7314242b5425b84b606dc39c8d948ec70fcc340809b0ec6119c631842c80ef300c2e8833900ed209e41f82fc8eb71ac43ad475d86721ac43ae482588ce02a42934823845e3a1474c4035806a00a409c4819811205c240bc3f3101520563d18fe89023114c63c8454901f1c0c5fc480d8dda1e8a405c2c70e1a11640548170901305f42a6422f8f8a08ba0e4c7c5039111f63e2847c84a31f14128456d8f8a15b20edc7c503b5081e3e282068a8b1f142a2425d8f8a0972403caa90cf32d4c59642499fea300c13e8fff049216647f486bd1fca0f6480846738ce619e43ce4803807a011414f4801810205c202dc45d00b6114a370c3f714690356744849d09521b82069c0d501a6154a3fec68d04d91fee5a08abd0a3a15323f8c3891d091fbe60184ef197a13d23f4ca4714751f7e806900f07b23f942d14075a00e402458680748fb73d047a181b30df51f6616e84e28faf09cc13782dd013e138a043c0870aa91f567a0835d1e851f4e600861300ca0efa3e5c82105f91f265a08b248f8f2ff45d488ab09f91f1675382dd1d4907560ea8e191c4118567ac83f71ead01d6803807520110ede1db86150f8730045a98c028f830c842a547a7804e07b23cec21f04363032261c76f09851e6e0b883e701361e6c3ce87a7019513465968ca51645105e60184170c260ce464084d0853706e414d4009977a00223dfcbb510b62e2c385478197861a8c27740dd809603723a6c1d103a51d2604f840c8da71cb44b7468597f21de43f5840c84eb4034240422b84e630d413a4225844a08ac163458d9cf60b2473e4431886230d4219456b8cfe19aa2b1cb91035d05862b585631cf639f47398e6718be3992090c4e10242138a0a6c161029916264bc871f17f1161e7a089c91e8512b63048780893f06d4606868508590d6e2c3835a85030a041ad425f85021622117c22f04bd08161028e3883ab075471d435b8e92163213ec7491fdd09de1ad8f951f55072613e86d3039212b424f426984d21b4c13b8f288c6709a4792461984d23c8a1adc35b0e9909fe7d7827e876f18645fd4037806e0eda28ac4b902da12cc28a46318a3a18ca28cc1bb0c61125660186a509290cd628c83348eff27ac3bf40758b5e01d2285c50b07e20c6c204473d8e7a2fea327c64f17fd08a64ea82288a6b156c29a47bd949628e23ddc34f07ba23dc14e47b98e4a25d23dbc3f9061d1ed60c3826a8f673eb413f47af8a3a2aa433244e78bea139a3d6c81905f91eae287851102d904f609e8c29027d1ea62c385888f1b0f6460147898f121e3460647a780a2015c138461d95322d4c30e47a59f321e8e3a68fa906b51e8647687908547008400c8bfd07ce029c151479f85462ff23cec06d00e609c23cdc06900de09c23cccbf9053a324c206479790d621a40b747959b5205446d3477180d21dc23c9cbff05ba1e4625f8cab09b91e3e189836b18051e367a087831e851e2e79689971e551e267a18f4107be1e1e24d8c008f0b3d0463b8f4287c70f7c1f18c0c8f0726c41f18c008b43168413e477d981a17fc10f82c48ee301bc137466b8cca31ec335473397fe23fc47184de8d8720fc5568b228ca707b461381ea8c5f1fe45fc460184da01ac13945eb97fa39942548e6f1d0916f623d87490d851416808847a889f113c5fd43e7855e0f9a267c5050172133a2cac9e113ca05ba1ffce7b1cfa129c45e8c0e866b0ffc18b835f06691146346832108a11276745849d1cca39ba1f5c3f30d520faa2aec9e314e228ca1e2cc01078a31a41c9451586660fc42f544d993ae1cca251c5150c01)))) (q (q (ReplayFast.packedGroup 6 0x155a131c0af0a4d077e13181de936b1aa4148866e82b7056c6d448578a7e215c11749b39f3209fa4d8c8e104fd2646378844892cb18cc79c48b192ca1f521fcc3f90f8909e67968c011e42150c79a8f1707aa24fa11fc6a90411064e5fe86a9047e064a12cc25904f10cfe60188b1067d0cae1f9832a8bd717ac489497d990a19924a8c1b70a65252e79c89219e9e2272225cfeb1ff6404c23d831104c6077c490844b06264032234c46908b1252678b8542921b0fcc0da84588fd329b43f448d1887e404229cce511cb214e44a848a19f123e6a2a1c47f127e228424d8f2d0a850d468068350913739442978859111e1d3a056c24117fa0ba40564077976e1c2a009c27d1ffe0c4c80885991219003e009800f00ed15b6079897c84d315b413441db83b609a22b7c56d0add0c360ed856e84c70c341314259861a09622bec89b0af9227e44d8f74913b226c7b94205840a227a0eac1d5113d094674f82508d6b38dc44e46b38d66300c5e186b517f91e663cc8bf8911725245ff487b92962ffa434c8d117fd20d64a58bfe8fbf1f7c5fc47ad906a2ff22e5c5cb17f11146010801d08a114464c88bfe82fb14440be4297953e1eb208ac29717f10446088811486ef21a454f882106ed080603382008a6314c4445454180e621ea23ec54108f926ae3d4872a90df21bc80449a98cfe19924d3c935202126960de81bb02d91d3e3a7847c8b5316a42d38170934723cc471834e926b24d4803498796064022053c151014d0a9e808904512190a7e14f8057054d1fc6742853e8a63261c3f8422f8a6208ba0e7c1cf17f10f861f086810f35232635488c8934329b4519459b94e2166a36fc67f0dbd1af62c786bc933f1eac44a499d871a14e22a0c53d071215023ddc7bb17f1266e0d28fe91ffe3fec808900d132711ec1a846eb8dd609fa0ebc1d7113922867a688a09323240c4a5498b9e3e25524c3c8571d0923f659e88fd0e892616198852485ab06d416a47199b52055c6d344b195421c621a8c31108960c34258826306a2077a205c4e5081525f607c829a8aab1554623854e8d77087403e415b9b4e05660ac815a82871aec4448887028525ae1d18b2292d33f9435f491b8936246a4b3cb0102ed25960d487da90af12a473345af90ae11f221fd00720120dac2d785ad087d258e224854482fb06ec0be4147828e05943e88476867f041407f8103067d25862d68554921f3ffc39185991fd23f941ec890e91a3240c468495d84fa3ffa101c0670405215e49485408f5b215c3d645518aa2320c2a548c19182138a4adc2f71021255e34a866692772fec70c86e70a5d1e167028bfb1c321b9c49d475f91421e143af49559e6a24fa4a9c0330a2d254644583891d09253e5238a34929b3a74128494b90aa239c26f49498f2e240c12b484b830e212a4a2ce35113925065938cbf164524de28088948817102c49b43698d020da249fcf4b114107ee17481fa86b308dc3548358927b291c51a493b8a660e32316c23b047a05b20c5c18b0c5924e602b807305ad24de05784528327064c257493591e2402240dc81f15f6206c45384d68d831ea43d986c084e309bc622827092670e3472d49318b72145a0fec41908a60bdc0fe492b8ff62c9a494c38d0a75249616384208b0f3d047a18587138a303a491c44b124312c41a8491f9e423cd2393cf4b11423dba1edcf4107b63d0a2fac72711410ace1a68b7a855b00e428b41558c420ab415981550bea303248ecc01065a0f3416c44978592001424b491b9ef639cc06a8e9d04a218647378e850af23ce474c8f4f045e226c78f857d1e6a1afa445ce5b111524660028448922306948228910922f00e40f24915845e396c74c888b9cca17ac737888a8843117422c832d0841244e74c822e92233ffc487d011121b11ec38a415b82b6303225ac0b309690d6628e8aa906b1242e10e802f0a2d241e199830e92032a6438c48fb8d2a19d4334473f966e300c39f834f175213b247cc67f030e17cc3d5854c91ef147454c88f58be62252360c58f034a1af636086bc91e316b42d7817091df1c944b848eb95322d4c38c48e98f5615aa470cf711f060db47cc47ad90421eb20bec23f02f9236e601881f161a13d23e2c7c502d9236646a859c8b37291c51f45458a8a081c2cd88d787aa3c5a46ac5430b35234e5ff883910c21372464c63d0845231e00284108deb24e437a48c597fe20e426e48c384721372458cca111612306088829c917f10641f448bb9496138a45ac487116511e6240871488e711e40b88f8f08e63e42459cb39165d1c9e7968c011e423cd4393425d939a0972458c0ff020622aa457c3bd147d22b60d385b884eb3fa48088ffb04ea1c52446c2dd11da2232164ce7b059239f2455cc030c4a13cc1bd893d103e05da452c81f06f51e663cc840d0e5a0792451c5450b3521be5818b09181d1f7e38f84e28f8b0a4420447bd98063fd47fd87de8a9315241a84615939a29c43de45b78b6e275c25d43b185ba1372124c3b10491072630a8d6d10de0722391c3b10e451afe30a83b10d7d1cae1d886150e550f464378d6d07a11af61d886bc8b3718542cd41f190de35b43e281f08a6335b443785308afb18542be43618c2a0d82127cd6d049d09ee30a8d6d10de1f1413d45459ada21bc2a2453d9ada21bc29e452f9ada) (q (ReplayFast.packedGroup 6 0x85c04a8ac3038a05b40f2802d03d600e4407808912f625fc40584f28587048415d41f997f606fc302870d089a05ea030cb390c8a195c4f184e514ae01045bc89ed13d6031404b86370cb2061c5fc8a51038628dc0308bff13da27ac24383b080c309b413981f9042e02542f48c530b6a05b44b7897700c21cb44c1867b0726022437d421797f209b404a81c502da079401c86d283f318dc32c826d0c020254506417b97f616e40b8818f042104264eb84ba81c301ac52e40d9831a085a062cbff10c22fe44f880c513d627b424340c594a228d205bc2df0f7d02be05480af008205b204bc097016e2ffc4308bf9000227b424389f0816f2fe45288a3481432ffc46f88ff09bd027648282c2812f195c322809717f2028404c809d083602dc60084e5018a01945fd40c5877e182c5fd40a1802e004400a8c87018a2fe432b86450142294451a89e308c60ca429240a18c6e29f404b8bf90136027c322865901b2294417b8bff066e028206ccbff012e2fe404d809f0cae1914643830f0b7617142ea81f905da0e1411884e916e22de422980b501662fec2dc851704221cb40cd82d309320b74178840502f503163e28c00816f2944171852481432fe451a8bfb037e16e41c28a6714e62fec6018b7116ea2fe405083b70d2e13bc279882113461f7c16f40a1980608440cd8b530e21025e26c86570c6e191432c86c90d9e321c13880970636028204bc31b085629342168a53072a025c5298017000200542f48295061e2fe405b8a3513da2de40e18bfb037e16e4310851702e2011c3ec8756812f04241718b7116f2118c0708463021227b4062827101b210e42208bf917f616e404b40e181c20c3a1cac017002200543e28c00862f2fec0df860b0ddd028631b865709b210ac08484d90cae18dc2158a53085a19641388a4d190e1b3c3648645062e278c5b88b790812118c1ca80a101c10e56600811b018a09c406c830f087211045fd82710b72025c5fc410994a628d2070c5c50baa28dc5fd85b909d2114c05a80b30422066c0408108812f00040e18371037e294c00880150992132c266804f01c2036c09e809707de145c0158048862f005c00080150bd20a5418b815f14ba0c3c21580b7018a294c5fc849f072a28d408d8b7903862fec0df8930893f0c5c00b8015052a0c3c05b85e9000228d408d8b7903862fec0df86210b7205c42a082c1093e17e42634a7f85a209ca53ec18707f9264e7fa8feb1ff61ef4809899294f730041db81d1077e29e663783c094df24bc535cb3912dd2996593851f99822c92204c51f081101b6036805108b101c6038805508b1057e0af842c94bb01cc0af8a4c94b7156c5fd8e191c42282252cce590e8239d406a4a57803e006405482c708b11dee5fc877b14960a72526c07300d610b2524c2dd0472137231ac63502dd29065a08b3f03d528f619c805a94771e5438c81708a63096c2ad8e21128a396c2968531045d262e78b849b13151d6e19b875a9473404438ac47b0e2928c624387908f7326bc3dc48578a5e215a3a7ce670e9d21be4379006945f0c842dc43b997f2297c1dc46d989fe0fec36c4a11896628424ddcf17137514ae60083c118e60b62116c9430a55022e04a808a844f38ac7168bfb045a089a3eec0b50fba04da3dac8e70d1a026c16e87b4811f023c04182a0945b2ff40c684ae94570b740c381e4911f2ed43598bfd0166106241dc3f71469201e0c884b289d7116427484ea8ddf087402e83a48a7f0b1c2f3883a887723cc5c1843a8a7317c4377438d9682179440340139fee004c601422f84b6156c71089450a660e3429c8e510a5e08bc447853e944f08e43274a258d460ce420584b8944702e41e04a218d4a199a50fc57f135528764ed89d711911bee1f286fa80f7020c03d8550810f021c2a647e9939a1fa250dc23717f9286615e87ca814b0e4c05283be942f23b426e498f85ee263c1df4a0b85e2282a13cc3cd04f11e7e11b879e942b08e426e4a1387ce0aaa1edc18d02e1085e0df85b9042d09e619683c8836724fc13c83db03660b2442c49a98c5a26a24e9c0a713a508ce0c8830682e708cc0b94a1182da103c0b948dd91da2372507c2e917f9089e1138170941b010425c43cb82e20a1402e83ca811b020c04682109417066c0e942ab831a0aaa28cc23b0a3128263738944940f300c4cb898f13cd13e627c84fd19562ff2502c0630789280e34f8c0c919308dc3548666905308ec11e84b88e872ff4352874287db239441484dc817723245fe40a3814602ec1f6448b8bd2122a007cc030d46003a4fbc0a301760f024c3c987200d27ce02e83d3078917b659c8a990bd927c647384dc93d33a141284957890e25aa0adc53d1b52369c0ab815a92a714745914675843a254a288c1b704b636542888d808b5319d44ab415b8f2a16a40ad49e789e632841a3494b8c32252a4efc487164d0cfe6018a99067d277616e85ca8fdb2fe439287ed09c1274e0ab817093a3121c4a049bd97f2297c4de49cf8e4a13824e5cf4f0af9272642c84a91135271e28086a30ccd271644d853d095221624e1c96d165927064978894925724ac591491b9e5630047328bfd1e2e246a4dfc92f12f11afe37486be937b1f7c0dc49bb98023cac24d88d493731f6c0d387d4936f300479683d512a9149e2f281870d1a) (ReplayFast.packedGroup 6 0x2324421889505da04542e589bd17fa02fc41087810cce19b45fd86cf037e1b2c2e081e90496090c10c821d043e16e423680a909f505765fc848509ea179408485090cfe061c09382bb145212ec3ac83f3143a25fc4bd89c70cce2ff435988b909e605740d7448597f20ef417c88e3090a0aec0938239046e2ff447f84de89f7054406544f58bca2fe428484f5160e08dc5fe881f17521d644bf897b15e513d615d81a70ef228a4176867f030e08dc5fe8ba911722fec0df81af171e210c44a80bf0b7212444ee8516835f06bc57b8b0905e9049e084867f0a1212ec3ac83f3143a25fc4bd812717f912165fc87790fea04521deca730eb1047e5fc8a5f039e042433f8509097628745fe88f3135a238c3ac83bd175226044bd897f07e6061c16e89c704da212c04f88bd081a049c15d811f038a208414d86471196233427d41c58fde13d45848552824f207c33f8509138e199c35988db0fde210a006c00d0c4a189c0e28bf90a12221c33f8189090a0e743258191113206e450e81270e222ff2325c2dd11da192a313c56d17f107165fc8191053603ec3138509110e03ec3138011001a2fe42f18813007207143db481381f62fe452f81210cfe0644284887312f20aec40e8899143a2ff43cb83a3104d189e5a989de8c4b06445fc8a5f125e22341dc862704520b4c090897902de26bc15d862510262b3c4fc8898911b2fe452f892f12de00e447585e5002200340e287b6910f2fe452f896f10e71794061485794be2e545a288f3098902ee50d80ba81870c944e040bd817a030c2a548198bca0f1a407c76d02291336266897690031a5450144218d5210823f9c1bf0e09150634685408fbf137426f8bfb05e201940e081d28fbb0e2436d8bfc840b081471581d50ea2381462b8e2c8fb30fdc4f7473f997e1cfa1edc3db17f51c0e42b822e8da31fcc4e945318da21c0a237c46f0a6103d607a8a188f8b239c44641f588de07d23e0ca3117fd06ce0d98c0080ef278c03b44c981e613223dfc9e307ee295a3decbb3111d1bbe3778bfa845b2a7411647b791da28aa3d3cb5314f510ee530843a84f309e46004799942e2ffa3c8c9f117fd122e1b1848a8e7727cc600444b8896264a30dc3b70c35127e24f8bfe85c727b4171450d85e21f720b9c50d02e51c4e274898e8e231e445ff470f970e23f237fc09b02bd1b5600e8019044d1b4e011801f044d1ade18e846308611ab64f686ac8d072d34341429d853a0b743cc46a794860aca34bcb53116516d65a985ec8923154c2da81ea85671244159465998020be41de82be891f061c2f9848e8053084c01488188793300416c8c2d0791195e346831b14f9191602085090d4118de04a823504d9177e7fa8feb0f7a3fec809847880d701ac02882a08aab0c842aa45d592be0aec4ac81208b8b0bc425f45bb91e21f040b8451f8562147a2dac02d0dfd166e02e82c48b132ffc243825705e211322a0c09b04dd149e15d88ef0d6d147e04d826a899b32544b944cb8b7205c43d382c48993121c32344c78636153a0bbc17706ba23ba257c9cd0b350f6e1d2821300ba0f6a014c2130052074a256ca750339127e25f8ca904ad126628f8b2688d3282c22bcc5104191106600861300ca29e43e943ed89d228ca0bacbff10c205d41f644398f6e05b2138c09b04e1106e41c86d4881327944d043ef9f1216143d4858f0a8e077c2a4847b20223ffc0d287b3072b0db47cd4017802e004414886a908a50cde2748a3686530bc41748bff0e76095a187c9c513222162171c8730e250b0e5fc8a510d4d0aae17b894708ad085e2608687064610ca0fac531122504be2748a6d08b1049618c8484818b027c17640af855e0aaa013c02b004e04e2020c04117fe2fe452883b3015e137411889ed090d02be5bc8a34808303140208843190e179444a80bf030e18dc32c8bff05ba18042558171015e06fc5fd40af805a23b45fc409797f605c42dc8081042101fe04d8a5d04e1018652982c702be10cc04d807e808301041188bf880a7118c196870e8083278c04b86570c8a2fe45288a3709d20104231870d0832149411f80af065a2ff40c88c0105be29cc533812f06f9010632289d70cae278c030832517f2294451b84e914ae01044f68b7913d6070c06280970c6e1964364805305ba311431f82f117f606fc2dc812517f616e40df82d104aa10b4256844d05850496138809f012a138c0b6872d00be07d40f440538c8a195c4f18bf914a228dc2748a5713da2de44f581c3018a025c31b865905c602540e282170c8a195c4f18a570082025c04a816d038a27b45bc89eb03861b24367803300a6049410e8bfa824b145c2ef85bb00622fec0fa82e7024a243210bc171030209cc5fd80810112085c20342e3818a19642e342c39002084210bc5b5042101860308bf8825f300c4f68bff16f227ac4d1848709b90186322865713c60184600838509d2295c0208a7313da2de44f581c314a22dac5b88b75018a025c31b8659190e179410b82dd0c7e0ec41788bfb037e07e4601812f070a299c53984e913c62dac5bc8b7116ea195c322865916862d14561837b033604a425782df0e66221c0c88c0f015e11a40d7412f8e8a04bc57e83dd0a4e1384190872d126104be5288acf06f6049c09782df0e3e0b0c2c44217830e179427485c71096))) (q (ReplayFast.packedGroup 6 0x17544e0488f82c2223a4e9c94d03b5223e44781da81ab03544a649cd9cbe1d024e4c1b70ab5270672f8e5b059926f65fe8e670712237220bc199082d26de5fe8e6509522372303c00b1cbe058206ace5f1ce603521f8c3f10c0d264e4818834932339945fe800b0ad205842548e511cb900d6013803503c5234e16e85c080e302a403881388e9f2d4c480452f8a5e1d3a3e5ca5110e51d3647288d288d307441db8bfb041a31443a642fd97f60bc40cd8468839b0c8405e842c831306243e582fd17fa066c17481cc8e9f27243a7413d8ee2107c09e498f858e0ed2123c609048d117e011845e83f701940fd497d9ef61bb24b9cbf90e5204823afc9b70ebe24fa1f5c04107d508b64f5822c92c302a4038813c92b32fec3ce81bf0421255633f8501046e28824a3c681111a0104289866e91f3005447c493d847a18b447cc31911f124c65ff88390e1106b657a81ac874f02541d3492d97fe1e5c434491780ca0c523d0c1bf0046007c00d860502f51c263d08bfe88871cb4221440d8e12103248acb4d16662cba45bc2c702e20cc422e42b5916e0ad45fe4457876e18144a041d388ae074a46bcf2d180215c42bd88d70c31117e00e832d08bd09b62f2818704da027c14e490d863e05c22b2c1a50ac923be33f88c8914f229c0eb437398020ccc1b948a791da2ffa1b9c373077d223e52c894c911b19a4643866682f306fc0bc481781ee03cc447427394a20eba08fc325023d02160c0808504e51bfe16386ff02e11cfe39f8b2e8f87210414d478587e614f432d8e648ccb253c4ec89d5111913d627a85788bef1db424345798d5215e2152cbfd015601cc152457987e6249228dc4871645146647188f3181d100620085f6825b146c28c4127824e1994601851d0a1204b22b8c5710af2127479c46f18d46205a36dc1d70f861e1412d8d7e802f13940598333002d14ce12d85328c4b08e426f42bb94a20aea21bc8a7086e189215dc6f10db60aea37eca6d0eb10aee15d862591de1bf2250c6250941241e710894491fb3a444a647c3846e3a4448a433186620cb43e148bb91762fe246fcbff1206137a007cc030c26003a46ece731d11236e38c849688b33004795849b12a90d2e1f9834a80e7015c039845885b3300416c83c1076e232a409c8f30e891e9e70c8bfb1c0a204a208c4110ef10d361a68c0f16fa2dea269c4d31819183e5a9860f0f4d1b1636287ec85ff2d4c596415f96760bfa036c2c702e201b40af48cd96722cba465c3631281231e0408272917322e460146078666181a27ac18d043213d2044c03f043a079a042c085011207aa3bcc8e70ef11c2e5be870a917b24b426648b9903e22ce6018afb153213c2345ca6d0709139e34584e6911f121c3fd488d890e209a443cb4116761882262cb3711e629545c184c490eb300479687db0af521ce51b8cbb1469215e5288a36904f2ce424c481d8b2a268214bc83f052d1d361db874c90271b9c11747fb96a62c8a180c72906011fd641c88dc8fe7298c51b47d38be61f4a3f4c2c702bd1f4e2fd85e7058e00fc33d44f79562250c27b47798eee0452390c05910e91c7659f82a08da30b7c11842b78cfa0ada241cbf90e3a120c27080670da21292382c5e30e091a4611183da8b372fec10e859a8b6f178c2db85da8cc3231c0b8464b8c021242246c67d091a0c8c57e85568917122c5fd440385e2100a009c7b30f460a0400946478df614aa313c3b716a60f1217ac67d11e2189c17a818302e1189e190896087532ffc41c83a88c4b32c44b841cd841a07340e9417593d627b45ff863902e9175628887848b9717a410c85168acb3ffc2c88a388aab17a42598187122d0fbe1f78f6f116224fa22fc3f3058e117a148c7ab02da0a4418c8906856f1a8c15b44fb837224f2067c0cf180113d65fd8213185a0852150c839093101be5558b2c80ab015403782a089e7279c60144858d460fcc3864415882a22ca1e3c3c702490ff62f482950fe50ee62fc860918190d2618d83fc848736a43688da6838b300427283390fa506c62ee83b70ddd06be33e850114410576554812d96a62c8a095caa916a61c82093c97d0cd104960b883fb0aa9047e396839d12e9030e35480b305d2106409c807102e100365fc80c309761d644c081270c8e06e41de812511c623cc17c87e9001a257c64383f312f625fc2748b410cfe06bc08f818709ea2ff411c8643157a1fec0958ba904ae210c0e28bfb05e202fc2b28605037e113402d817a824f2c6c0064125801a2c6c5fc800d0baa285409340c3825a2fe400683bd1086030c5848b0d0baa23cc47182f88187003458c8b3d17f2042400685090ad6030c4ed83490d461acc3308bfd077a0492096cbf902120034284856b0186276c1a486a30d6619845fe83bd168a2af4561812589ea0dec17c881f11c61752061c89917f100365fc815d01861dbc09289f5001a1c7c1d1412591322fe2061c50902ba1794061800d17f21cb417681870bca14240d78bfd097604b416e85c117f500365fc8a5f12de00345fc8a5f0a1206c4439897917f2061c2f1867f0ada12ec4ea811f0c5a16d409241b197f20ee433f85090976275450e8bfd090e1c420d7c67f143a12ea096c9bd025a1c420aecbf90212142452f85e502ba06c447984bb0eb20fcc42b84c512fe25ec34889f9030e) (q (ReplayFast.packedGroup 6 0x52a0a6ce911389052e3f886be825f0e841cf8516819b300c3418b2d09de0d1c59e814c81970bc403381bf058a172403382f1029630040df8381058a0edc39e819b11ce1d644c6829300ce0bc40a58c010eb22634274806914c60bec08782310bca06fc16285f90c120edc39e819b0702239c139812f096e02cc066868701da05d40f3872d004e047c06540cd8eb213a417d8c03033603343b486b30d360a340ac84ef05721c7c270429386de1acc23a84ee821b04344e7428396921d52130cf17121e1af43d1886f12fa24fc79a8f1f0db62d2c3aa412f98062ff45da84ef057a042c3c840cd85e212dc066410f930228da066ca370166129409782c702a606d203dc5f300f619f44298809019a043c0cf41a38be601ec33e8853101219b4066819f0d3e043e0d1861f0c35032e163897280fb2aa451a8b230d86042c16f406f8d46144c336405580aa032a034c8e709b61a04220810f0e521cb433d82610506043c394807d020e2944217833700ce0bc4220838118061c1c1db89010cee3f9447380690e5a0c9c21487cb05261db44ab806f1682145a149cf7b06da3d9c78b8e190016075c10281610dce38144818d9512a224cc166856f1d22253430c83610afe19ec80c806705e20e0447382930bd63c7c438849d1f0e3e6c12f8529064a3fd4601849b0a2e2d0429b838d099a401c82289890b1e1c5479590111e6a3ffc49f8a308a5330042ff86170a2e17c416881b4852712dc14981710e420452049c0670f9a0cdc0ab876880fb019c178844105061c1c33b88e714a201a45fe84b702e2043c39687290cf60984193842900fa019c17884410702300c5fe810f0e521cb421485170a520e34464407d864a30042ff86170a2e17c45a081b5099a024c37d807c885f110408787290e5a179428b406988ce01a4217470788820bc44738067058a136a26ac9f709d228da034c09f05e2019c0288069022a1f3426a44db8bce29441788067064e1c1c33e8677022a16e43e6815100a2135619b8138888307043c842838506087410c85e70d1a10cc18e86fe829f02a40a784d5027110ae14a85da80d72ff4354806a82ff0dec27882f702fd0cee191867d08650a0e08782030e5a17cc3948516840717743c841cb98020ce42728440821f1f2c087414b837e0c520a4c2370675043e473810f0bce28aa087ca290f2220e44738a3314a2042c0e082f100ce0e043b98c03033619f419386770856119c192818712ea25bc520810f1682052c59e81d9024213843b681310f9a052410187470e96072c141880509b61dd44f980bb096e24143e38c0e9467027c1694a2994521e42518c1a512fa09fa514c83903820c8c21887d304c228a2515ca510e0e138a514c3230cfa10aa286c50d1069149e5288b390a4d174e28e85dd0ba62c8a512cb41164d22764eb8b7a8b5f2ff473383890b5d1cc649087311139071e7c381c70e2928867378a1f8712208a4b9c433085a2fe404f8a6311ce138a301c4e914da02cc20c44139802180c209480f907e2c9222dc8e7101d115622a8c7b08b510462088bf889ef287c2848c0113d613dc2f28894873725cc1cd473594a21cd250fcc0112861dfa50dc5090bca087417a4703852a1c0a50cc5e5112900265a88008942f17940164a0d837e17a431048e19ef623823edc6a314791e1e3ed87869417272c058857c940706fc5fd4271856209c224ec921113a02c624e8f34811702c41fa808a8a570cb429546f58dea05ba4fcca51146d27d62f287b683b30b7427140c18b72076419080c10a9527ce2dc81710056145a4f8cbfd01661a4c62c87368d6b08e4178825684b7096c35a8e190a65074e0e98bfa85270a4c14c82148d231a445fd49ef933a208c38289e78712245a4f2c6e71289243e13e890e8d23119c2318690930b0d8450f476985d21da23cec9650e55071660084b9038911c651281c488d716e44c285b908d611c43ce440b8d460ce420549c193822ffa4efc3f30d4618b44a349dd8d460da2209c33909ca104a3a0c53b0e81104e60084b9082605b24edc5331251274e0dc8a34939b06e425d49c18c721c22022c4e914da1bc2021c043008a04da109cbfb04260b140c7899180b20b1a48bce6512511d563948a5112e1153e2a98c650a9d021e42980870ea90b2e49a85910a8e077c2a4847b20223ffc7fa85010595244e5fe8e67071239bc4f44417882e300a447c67f143906de0db86b51c3225422b0c561111d23e629a853b02c226dc4e948a98a6a14ec0b0874113a5120e1788482831306245fd44f589ea2fea1a6ca9b069910de4548436849f2724127489d9ea2227244fcf51113d15f67a8857c8c673d3c44f45718c6615c2438c6331e75186630c85708f93186479d42519d0e0942382ce87122508161028e5e8017081400541d583aa397229dc1d51cbd14d60ea800a87a30f4429d425b84b614d22adc25b0ab506de0db85348997132c5fd470389fe1c12148c2cf052111be23787028f4317943e4417982f22fea3bcc91717f50fae1f588648e9b1de45fc42b787e60ada34bcaa90121058e5cb81628c0f2a6434b40f590e203d2288c74d17fd13263d08bfa881b10345fc4011802223e207bc0f70991076e5388595147d03567488e19040a2ff473289910a22076c52d80d48bab386410281d70c0e3a440ed894d139a) (ReplayFast.packedGroup 6 0x38640eb8e05203241147338f2d18020db47b380671b2a02cc27282e9145a25447488d7f08be090c7d187cb01c205442ea847d00f63dec46b89651fca261203dc901076e019c1d282190dde1aa41f98a5100f508167f28f671b52369c3ca87190ff224d41f7420391ce024c26f42019c4227920fec8eb0c0e13dc24341e79ece056c7c383950b0a1b020e7c1c1093d0546733815117f903864e487410dce0532035c23909bd015635483f30156119c03580e100a9036606c817082bb2d4c0ae83d710c5053649989128127024c000886110aa08e4284886317f9024e00088610472215404983f3035e2ff2049c00110aa2ff446788610472300c0498b5316461474431409380023a440a689c91c3238844f288550e8225345fe88cf1806126459f86e71c0a254473389331cde287c7968965115215c459c8fe510c21f2c1f986a91ef64064822823905e2019c7d18759039e29442748f6701260db41b084631afe28b42bf824308fa26aa0e7c00110ba0a6c5258107039d076e1928974838f21344b741ab96a625aa0d1c325064613320bac93f113d05a652881da826b24fc2fa88770269059e4d0840913c2274203bcb8b00ed05964b2873082b73c7c076415993c2121a0a8c9331441053e499899c829b1f8c6ca414798061ac420b41458f2a1e1a0a0c0b3096e1c84061413588922712099c8c1028504be0e081bf02b904361c0821d0de103be0548151027103b6438849c81d7401c80489870f1e2c2436240e59d22287a066c7690d9e1b241f9823f08ca118411182c5042a0ee40c681530185032e2ca873481732ff405986a90f3d01a635181f8808f2d4c36140018002253c2b689d5090e1e42005c0471175000600083f7046100067d18001043208740348a6306da3d9c3738e190016239c03380cb1e2e033482280b90eb208c443984e90fc23dec0618d9517fa399437889c9021a12a46018e210ad21c744a28e05040a254446e89330ade39bc4f4861906c215fc07680e509d2086410e87e10de23fd46018f7b02ca179c10d821f06da3d9c17880670cfa10fc075820106ea2a140a38477022a06ac04f8801085a01c451740ed98061c747fa8f671e2e399470c800b17fa12a42b487e11b2a27247108945040a23742b78e0512a224cc73789e90c320d8447f8d7f1ef6059480c9045087e03b480c904511d626647f28e91123503b67968201105a1d2c1ba82f3150a051c23b8da908b6059c0b481450f0a1f642c387f102663c7c2668f35167225a2075d019093623ac4cc8fe51e561ea4416858f1242071a074c62f0e9902e60008219043a01a453182f111ce019c4398a3709d21f840b280c30de22ff460188ff017206ac063814f0b7205346008995131a04bc50d847509e502e6000821d00ce01a45318a3709d221cc10c87e101862ff447f88e705e2059405c80eb01da03a43b684e305da1cb40c385c081d301a403382f114c6000406580cd10e628dc3f08165043a13a410c80c317fa23fc05c80ed01d203ac3788c0311ce043411885e718a203bc1928135021e061c2984135980208040bc860b0e96066c26a82f30b721f640388141026a1e0458f8790829b13a403389990a55052e7bd8f671e2e18641b0857f1fea300c795882d12423e1c7cd87b30502243c3d1897d127e3cd478f8e91104502e62748219043a1bc460180c317fa179c10d821f100201c422e83b5116e16e405c832d1802299c421812f82c62a641a784f2819b01a453183b304e60332077c42d12e61cb439482650b8103362438790819700042f3821b043e086410e806914c60bc40338399073e12f426080cb00d2298c07740cb9002032c2f3809281972ff448180cd10e60cdc0388525019616e445b8c03017224040c3855081df28d41d789eb090e1e42066c21b043e200410c821d05e228dc27480cd0d9e321c33987e904a6199a066c21b043e200410c821d048e19cc3f482530cd1032e10c821d0d32202a049c873146e13a4104407b90e628dc2748995124a3002000ce190016032c03382f104060e04601871d03ae08140b082c5076e24047f28e05042a40640348a6306da3d9c37388e71f461d64439807d0fc23dec8228d9512a224cc1668d7f021a052c07280ef00f603bc3ac87e109d221cc60183b705e2239c03384b70d521da406180b3047e137404981530dae042c22d81b50dba255c2ff8345000207f203dcbfd1cca12a447f8e6f13d209a40978e651ef60edc60189011fca1c74702819b1fea40647b3849b131a299c4cc80cd1e5614742bd83610afe1ea40a6839900f5053678b882d12423e1c7cd87b3121e06943d18fff12fa166449f87151e6a404478f9007086a056c3f8412f9e5a235c097820106c23c5c1ba857f105a2a143d481471b5214f43f8814d0e55052e4738a6300ce0bc43ac87e1021a35fc70c838118061c740eb82050dce38146ca895112660b3416283b700fa41144398f7b02ca3e8c005816112023f947fa821520323d9c32d8bfd1cca12a447f8e6f13d209a40a583b71806240433e904514c621cc7bd87591f463f940cd8ff520320db47b3849b021e263453389991e5615ec1b0857f0f52033428e87af0db625944908f871f361ecc0d282610732068a0a5cf2d11ae0d840978f17105a08041ba8a85028e11dc6d4874d02ce05a43c2878f0b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac0ad8f871f36004c7968f1f1e6a23e446b83610afe000427280651cca411480c844110f60bc41a78ff51afe053454c871b058a088440d81350dda09fc140890f0f463e8a0a6c36d1ef63d9c78b8e050ea236540db853b136e25343738951126617ac0ad8f871f3623e446b83610afe3f9412f8f2d1e3e3cd44168e6517fa000415f9045203235fc7d18205056904761f98c030c261a8c1a58194822b39945fe85f5127e04d44e28101049102ee5fe8855051a2fe2009ce050ea236540db853b136e3a444a688f90dce2ff442a8bf91c32254449985eb0ae202ec7b383611ef60db42bf88e700262d4c00084e51cca0afc82290191f461e44220887b10821ccc1788905069e3fd408e8b530be63e8c1f984e500ca406433e8d7f12021d647f287a9029a006400f80ef0fd2027c08a414d864636540a68719030e23dc2a888f1140d05367f283230cfa0db47b386e71c0a3dec4e28f2101da3e1c7cd87b3034a1884165411d9e2e24043ac823102b63f945338f870f523e6c3d981a51ffe166438a9011201221bc59e8745165a220c1d18ad115aa047427e40bb97fa2fe442a828c811f1be41e5401380022ff442a8c030d462fe447383f3032a300c309834a800300040098c01011e20e4472815c811f004c60182bf07e608dc0d7400197f2239c15f83f306da3004000849b1e2e38143a885350dce3a4400986a91e56411480c8f7b1f460c243ac8d9509d2180c17480b3036e295c29d85b902c20c342bd80bb05d20fcc0cc81af0eb609042f789a5011d02ee6018ff500d62d4c475804705123f9414589af1ece38641b089510afe24cc3d482cd129a20b44908f871f361ecc0d28fff0b321c54808836b087e1ddc3908114811f017c10a40879c0a386417486e71d221b6c0fa80af1475015642e883f0f2100a605982e90d5228b4047818304821eac2ab40019c0a0afc600801306ea2fe447386a9008e0fcc145815d1c3207046bf85330baa075c1b68f671f462d4c3a886e71d223cac82290191ef600a400980b305d2300415f86a906ea2fe41f983230cfa239c5a985f302fa215443d87110882225c44980010556119c2f382a507020cf4147821500b20b1c0438183153212341bd402980aa1d040a681510ae209341b08f870afe3e6c3d982810052365452886aa805338140db86e71c3225440a88e6705d23dec0148ff5121e1e8c37682bd08fa1c6405d405581661aa4231848500d60aaa014c0b305d20c8c33e85f30d52066439b82a500aa00a42bb852482bb230c0ae438196a617cc28e850f09de250c243819702da00e428b42a58bce19f4280876513220e02145c8e7095a292c145819d066e08e442a860305d202cc1528a2d02e21c843bd4375857e300c280801307e623ba146c791107e0a2a009cbfd10aa004c47288c481ab0c246ca40139c0a1d443738c010026011c7d18bfd10aa3cac15f904520323dec7488e1903ae03541b6853b136e25341468e911c0a1d446008bfd0026075c29d89b7129a0db406a8e190dce011c7d188551cca3cac15f904520323dec2f98375180223ac00943759fca19f41918bf9132611041458d951ece254449985eb0ae209341b08f870afe3e6c3d487b3034a1c8c7f487a30dda0af431082cb1afe0dd2146cf1711d6126c30c882d1fca272c2bf87a917f2264c1458d951ece254449089331f0e17ac7cd8f1f0f663cd414643758f2a2712145c791113221040dc401397fa004c42a88e5118909367958c0112ca0a2a044c841107e13ea009cbfd10aa004c3c88bf88027300c15f850118023e8c70287510d463cac82290191ef607040eb853b136e0db419e88fd0db603542b889650026210441f81b909762fe2009cf6705160d847c3857f1f36004c3768bf9131630041268088815702ac23382d6857f2fe4430879117f220fc42086d08557300415584ea85130afc14484e912b50d3e0328613089e04321a5c5e709be137417881c104250d167fa8564812302445c08b8710c2027435388ae864f140441283c3078e016408642f58bfa06d2044c67d0be61404191876507e61f4c0448433008a1fca179ca45115d0af67908f350ebd0ae624d88a2852f249c2fb428d927e069414b872284a7094c14682d6856b271439542978dda2052082ce7d056a39ea010c02300421e1a081c103020a1f52149c01900361e1a145c49b12410a1e78b894908fe227a132c8e10f4509867b3836d10a1094e143828b03a5058e527816284931e544584247a08a25f43d1834b0491003e6008c030816003c0e242438a260ff20fecb39148e26fa0d6cb4d166206b2079c62902c60d3a05bc1fd052e03cc05b420980d6082411c82b68413024c47384de84070b7c51a410b83721bd2035c06b0126239c25f84df0216217414d40e1a00e4024070836a82971e5438c82f480d701ac5fe8093106901f64ce8a1e80f725b4270406b80f6024c473806b07d501ee1018c0300f6239c049806b16a64064354849b07e60db40338fa30f961d641848a510e3a01f42748d951c0a075c70c9045067a0ba44e489511afe1b9c0e7853b0a3a050449988350baa36a427082cd0712244c29689c30295080e03d89990eb103865858b0d082101ee101885517fa218411c886500f61f943ac407b8126080c430885517fa1aa411c833d0a3a106c0e786e71806) (q (ReplayFast.packedGroup 6 0x932050c24f128901a678b806880cf019c0e940999206193a049cbfd033202b2048c3d10fe102260da84bd0675021e78b8c011e56126c4a5406d909a1112034cf1f08b1017e19284a2805302243034013941e27c2000c0131806000411c88550d2500065fc80130002300c30284ff05ca06fc47384df05e21d64274844d0de1004e5fc801311ce00040148bf91262004a014cbfd07d608e4462401380da00a4009805f17fa000460080b7010d00a60098c0117f20c240008bf914a2004c19b802910f60bc403488550142239c388806d0bd20fcc0df8b1b164202440008bf911ce1c44590801318022d4c528833710f60bc40348093120a2154050806d0bd20fcc0df85c9146e1134533808702c603cc2798943090e1db416988c10e5a050c29f80e1076902461b7808702c60244392811311820a5c4bc409198022d4c5fc8093120a050c07040878a12123a036cbf914a20004473833700da21841aa82f100d2021c5fc80010082082400984f718022d4c04e886117f202845da879111ce0d5452880550e1e03dc58d8b210f820b7c35780910d5a0bac0b588910682259c276408780be2ff2036c001013200040a480010bca2fe443d890501260bc442a80a111ce1c441f98013180229440df847516a62c6c357806d02c610dc070836f010e17242264087800217945288337037e295c0fc8a3714ce03cc27983b512f6029c29f406d97f229440098c010002239c3888b1b0d5e179433e8f170dce35fc2ad8e191c422824702853312663a442f58f1f0a760b344a68f2b105a126c79a893f026a21ec1789045066e0db47bd853502c209a42bd89cb0afe0fcc0df8fe5064e097c7fa806d17f22154146406d8dda09fc0d28fff0b3201b48088479201a3fec0438fe8813305245fe405f8d522fe4528801318020cdc059881105ee0004020820909ee2d4c177828914ce29cc4d68bf910c21e44473835500aa1c3c07b8b21090e0b7c22d8131056500a65fe86a9016620441f9823f05d206fc33e85e510ca0d5c066805900be0b1c2f78099005101a61f9882500d103866008b5317f2294447386b30d4622ac3bb81210e9a048c3fb87bb0e5a158c28b865905f208840d640a78e5a25c2043c7a31f4501b65fc843f0f1e0874090872d0a2d004e000801317f20ea42888931047221945fe401397f2015400988610f2221043684013a08a029c5fc80551d22000430588e710aa237c3888835014211d43ef819b1afe156c70c8e21141214ec3738e050a6624cc166894d0a6a058413484e517f200041f981bf05e2182c22680650416030c2f585711cca11cc3bc821b0442087c4828b1b10822c7c6ca8f7b1f460a6c7b3867d021a0b1c1b08ff50afe004c04389c51e4203b47c38f9b0f66038414083d91036163c0738217067612f44008525065a01b2073cff51ece3e8c7bd8f1712921d644dc86ed0f4609f47ff85df0b42167446a8f2d140e299c07940e18002182c0df820b058e19f47d185090bca0fcc7f287a9034a3ffc2cc80e10916085c19d84bd10a61b3c3be88010b4e01b2070cbf91ef6252452886ed0d5e1e8c21f8274814f0fcc0008bfd037e182c5fc88e710ca142c1ab82390bde1b3c364862300c61a441298178810f13946d38795022e16e419684548027139403282f117f2239c3b0850d0b720cb4190867708ba10b452986b3013e04cc27c40018002021c009814717f9004e009885511ca2312043c71d002501ae5348a43146d004e0098001028e029c1b68f7b1ece3a4470287511afe096c5fc806b13261d044a688a90dce386429981510ae20d842bf82bf07e6004c35480012032294416180e11f461aac3ac8f2d00a625943988f871f361ecc14080870fce073a043c3f30d5202ac2dc9045010e2a6438d80650749021e7f283450c261bbc08e406b97f229440098001057e029c1f9875d00d603dc7d186a909ca02cc20c81fb002e01946ca8e050ea235fc12d853b11ce3a44055836d1ece1b9c82290191ef638642ea808712a224cc166894d0ae20d842bf80e703821104413871110be3f94733815d03561ea438c8f2d08fa1e72073cbf90026000415f80a707e61d7403580f709ca01943b480e9047e179c23084651fea1aa4059841905d202ac82290191ef613d40a083db0006009c0a9840d08b60edc30b836b0efa0e8c48089c31fca3c5c33d80e703cd04d67bd8134814f029c4a789d913aa121c24f87e70339029e000801317f2239c0fd801701660ba427280650ef6029c39081830002004c5fc88e70ef60ba4272806510aa11041f9814083070fcc0aec0b305d21aa420c80c30b7206345168803047226943b9414d86ca1c02009cbfd0026264c5fc41358b4a02c47c341259ef60db42bf40b18c6602c444f411d8cfa184c19c86a30a0204941fd887e817736a43ff8da680272fe405d836d1ef6004c7968e050ea236540db853b136e3a444a686e717fa215470c8951126617ac4b280011ece1cc47c38f9b023a0c8c15f81cb1fea300c47c88d706c215fc0328e65208a4064220887b05e235fc7d187b30502243c3d186ed0bea27143ca8719126a23dc2c7871520223ffc0d28fe512021c6c30782c5065a16e208ecbf900022ff442a88e7023a0afc05d836d1ef63d9c78b8e050ea236540db853b136e3a444a686e717fa215470c89511266) (ReplayFast.packedGroup 6 0x122013caa90f963004272802b0cfe17cc032848f07e6192403880270461012e1db839707220e4a024c397072500ae1b18644804f30040c382e513da27ac28d8487076e1e4c10582c50996170419680c10781005600a8bff10da061c5fd8c0100ca19fc27280271802300c5ff8bfb09ca19fc00a886d030e01945fc81bd037e07040dd8c510f260ca455483a9026e04ec5918469053212645a081e30056012402681a1033e020c04085530cbe212a013c04b004e1d82025cbff17f62fe40258329108220fc368404b98022fec00a80bd03f639947bd80511e2e35fc2ad8e5101ea07546ca8bff18062fe40258e19040229642b78e592032139443686e7030e01947fa8f2d1fca04dc09d80b501b6275c2618e910752253470287750c3220b429980ff040e24d44f78f210a863dc41448125026a3e0c12f89b10b1e219c808847b0622077c491900d1ff63fa45548683176a21b444e8b7f170a2fe452f8e651c323c5c7968c011ca235fc50089fd06da0a7409181110ff20eec24b88b116a2241413d8b230d860b84420810b0891036e00a8c0117fe2fec2728065027639446ca8d7f0ab62fe40258e190402396405e81fb1cca39bc7bd80511e2e03d40ea8a590ade406443686e7030e3fd47968fe51ece0db474883a9129a38143ba8619105a14cc07f8207126a0d8415389ef1e42150c7b8859d0b3e15fc3638142804f0bc431f8717004e04fa05ecbf90f95015e05e8321086501465fc8bff18062aa4027ca510f420ecc139848680973004272867f00ca0bda01ec41f0ee204e2013c05700a209aa00acbff10da300c3468c0109ca2fe41d48aa9030e2fec16981bf038231443c983290f422c8c0f182f9076e11a40df81bd180201941848027009e012c06f838301b600541bf4027809200bc01383c1007a0c3a169cbf917fe300427282f917fe300c5548bf917f6300403284e50d1a0bdc16940dd85ba17040128bf9058600b42dc804901ba073401d80da861f0ccc4d24309876e300431380a5077e00bc19981710c5a231a17cca51076608c413987bf090e026c32687930dbd0b4e5288c0109ca21b41d4818700ca0ecc139851b090e1f041db879306521e843db82c3080a132c06082d285ef294443681871802182c2f286450a12069417783b304e620a42dc84870f261802177c2c30ecd06160c2890c85cb29441d9827309110b4e19883c0830b0614255854e84ab0f9c12a81cc845f36546bf8bf90fe202ec11740f583aa03d205fc3f31086286405f85e5030e19fc11c86430c4a280c31f849112721ed2166cff51fca029c36387b310ce165c601867f057e03cc0d381df02c20b2e03a836b0c020b743f642c385ba23b40f5428b85260a2a143cd951ca23c5c78f8f35050e02c444d8145127e36a46d381a90c5e1f52103cd95040d0afe7f280a71e3e1b1c79a87b3021a219c7f485970f4a03cc7c181df1ede03a449f847b0526269a0a2cf171e3e3cd40a242b9864a027c4ff842c856b022c28a42b3876218da119c555096608cc1d842b1830e192a155c89b129105160a28948840f03fc1034145927e051429742079ca235fc5fc88d5040e040c0d4858d12c5040645881010891081e72888d500420a4c3c382c9040d0a9e490873100420a4c1648822854b2ffc1838798840f1e54103429790220cb41f4428f8d1a1832146c5670ae6154a145c8d504eb394421f836b0daa09d2144c9cb14160f5439740ff9ca235fc299892901fe2fe213fc6a9046e19fc1f9888c84fb3fa43d9810c84ef27a44f382508437086c7b740bb8176236a11ac2b10a8103fe18780ff04690246224809084eb24a43ee885884b33cac15c8c0084a711241e8424f86261e32124c9e31341090638c82c8847f165c22542359ca2216446d852e84430fcc4aa421b857a01a20a8c9350f0e163c49f80f3026a05420c7c18f0b26162a104c867202211ec2c087a50f523fa408e8ffb06a10816450820481f7082407d8488840b167c3d982048413082441e8830842f3f947b78f831366051c43381230b2e167407988d504b22164074892908f61b544684009921229dc00442158f9e18d20e7d01908f503b62bf8f210f5203b40e74209967e2992102c86b021907e660181990d4a1254267887882a7259478f81251e6a1ea449f858f026a054a0fac49b0c65079e24d89ca82bb03cc3d2815c83c32c8458f84ee839f163c3638152835f3fa408641ad8f6625741408597054d05764ae815c828f3f940a3410d9fca04320d2c9f70a42288c2a8418d81d612040b241139fca300c7fb83130225060e4d280968287097c4d981230b1e266a086c10d0dee11ec074814303bd05ae373890682cb03a40ef40a18dce02820b1c57f12421ea4363858f0f6624420a3cfe9028d0576808815d04b1054e07987b302a609620b0c50501d1044e089891082bb11ec074415182a2077a0a9c5bd01d1054641580e8828f3f9408686f708f603a412c8143862205062cb811306263fd2099cfe9021904c67958c01093615ea091cf9904ed04862d1900e823b09f42c84113834a1642086c1a5200103e67c3858281eb14d40b040f3a08a151a075d0450ab103a6822854881cf13a424140e181d62fe2060c1e1018101de42d8076819b1794512405580aa2ffa045c235011502de1af83f0815b03e407a40a782ca))) (q (ReplayFast.packedGroup 6 0x15bc72c8aa920321b9c0c38bf9002a02a47968fa305ca294470283b304e614cc243804b133a235c1b080fd17fa399c11a80e512523a4405380490185037600a8bff09b22fe45fd8c0114a21a340df860b030e0c2c3ac83b304e620ec24380d301fa2ff40b98235027206fc2f28bf901ba141c26e87e1022104e604582b50972018c018835301820e9209bcc0100ba242c1a941238d1a06fc2f28187180218042038a170b8207ac0b880c1065a0f22088c0f7060d03f6436886881a72fe41d9875906861f443e786630fe9030e7f28ff506da3dec3638f671ede3e0c4d988670afe097c6018209101a01d449a823f01fa0a4c2d0827511b102d61808bf881532fe400a809b94e21d62048cbf914be2fec80382cb0a461a14315872d11a5020e11c823711be2ff2024cf2d0e0a1ba40d9403587e6026c233842c8057156c72881d514b2237412080a0802b00d45fd8c0100ca020c00a893d037a053200acc011afe156c72881d517f601242728bff002a020c7488d9517f200d40fd8bfd126238140db8561004e235c7968e65000a259414480d1015240641ea8fa3030e3dec0328ff51806034c498894f0ada275424387930b9a0e7447b802a81072fec600801517fe3e8c024803503f639945fe86e71b2a300c7968fe51afe156c72880f503aa2fe478b80af1c0a06dc0138a5904d2235c41680c32032024436d8e911c320a2478f8125040e03fc3d485f5010502466008bfb006a07ec7328e511b2a2fe46018bff17fa02bc70281b71cb239bc7968f17004e20b46bf855b03aa296407a826911ae061c272867f027a02d44e5828900420a4c0818787059206a404840b597f6005433f8c01009213940c38035027a2fe45ff80c3046240640fd8e6518062ff40578e051e5a3c5c0138fa30dce3dec7fa8fe51d22044400281250f5203642b689d5090e1e4c53280db168206f405a4115925208ba06dc231203220b47d18f7b1fea300c7f28f1f024a3cd43d480db01b229042b689d5090e2992061cc0117f6012401a81fb17f2300c00a8bff17fa02bc0c384e50cfe01943058509108606fc2f28231034a042c1fb85d7044a02344858171027a190c4b040af94a21c7439488ed0a1228643888325038d020e09a826504f901ee3c38789058229fa01dc8ed10721c4201acc01030e01242728bfb00ca300c04185f3015200ec17482370d5202cc057803517fe020c054871d180500d6059876905d22fe452883f3018616ac0ab803503820b7403d8498807730046bf855b1ca207547488d9517f600545ff8bf901062ff44988e05036e158401388d71cca0014796896505120124054901907aa3dec7fa811500761944247403b846224c406885f31f46061c069856d13aa121c3c986df0b8200ec1ce80de822b2fec05485f30dce061c08a851d091d04565fc82311262381480c8fa318023a442728f7b17f601947f28e1901fe17d479080b1026a03e412f87b3048e15b44ea84870f2600ac2e040df8072267a069cfe50ec624d405d40d18be6061c01f85ab0b9a02f60e087928153061c284875281072fec600801517fe3e8c7488bf90dce061c02484e51ef619fc0328d9518063cb47f28d7f0ab6394407a81d51e2e0c34041838905d208dc35480b3007a02bc43a8787022a406438e8e0507e606dc0618a590e3225343d3893b1c3220b478f8859050e051414488d501f204d41328122810735fc2ad8e5101ea30047488f17061a2fec00a8bff1f461b9c0c380491ef63fd46018f2d1fca2ff473280df1c0a009c00288d7105a0a2409287a9010601246008bfb180600545ff8bfd01be2fe4528818709ca19fc032860b0a12210c0df8231143217941fb832513ee1b2c08586c90d9e175c112808d01a2242c0b8846d01520b5c32180d305620f8c3c98b1b12ed020e80c811101063e8c7488bf9108220fc70c829b1ece0db405e408394ca1e4c5a085c1004a020c328862d06362252041cfa3030e19fc36f860101060362091c7a904f9045611883f71119044680c8e191fca399400280271e2e30046bf855b1ca203d418688d71e5a20b414481250f523c7c79a8bfd1b2a2fe4103811504ca04d43d981468217142439c88290bb5037e5fc871d11da142450c8711064a213421e40db843a08640a840bb9ece0db40b140279ca236540db8e591cca39bc5fe8d7f0ab6075452c8bf913d2094405d83d0800b39446ca81b71cb239bc6bf802710461c1400282c90e320f4206ccf6706da0afa05ecfe51afe156c72880f5061a07546ca81b714b2253446b8361180239647328e6f1e5a20b415385810f522ff429980ff040e27bc2fa8f71040902d604185c70ca218b418d889481070254213899e80973944025405187160e9a026c3f30dfd012e4ce827680931f2c5fc4027836e39646bf8bf91cde208c382810504a5005e0c383e701b21ed411a823909b900565fd801517fa30045fc867f030e009c0e087cb002e08c44d28b790565009e00a8bfb18022ffc6018bfd17f219fc11b8027030e2aa427282e900ca1f2c027871d0ed21dd427a402782fa1914020850906f226d200acbfb17fe00540138bf88057012c5914027980630040158aa90be621b40c3806509ca009c0e08c5107522c8c3c9804b03c5009e60084e50be621b40c38065004e0bc43b584df0c7e0b0c3db838f03ee) (q (ReplayFast.packedGroup 6 0x2fe47d180531c0a061c2dc825b14b215bc2bd8361005e07040df81bd1d2240644a687cb105a3dec4ee80bb0d6a18b47fb8073041900be00c801d0b72061c2808c0100ba184c3ac84e913ba0ce411c83c10b3600bc178863f03d901ce2b384c680a70024010850117f22ffc4768839142a2772010c01717f230045ff875909d22fec004861300ba0ce41e083e5004200bc52883b304e6121c1188019003a16e40c380130f26078c5ba804e80432cfc3aa401797f22fec0048c0109ca1f2c28086130de20ce4351818e802b11c4600400980422fe400a86151ef6292c7d18c0100120f547968d7f0ab639440ea80531c0a096c74885610af629644a68bff1cb22fec37381870cfe3fd46018fe5129e1364185875907ee27544ec848700d62ff47338389046e1aa400b8e6f111a299441190191c3225b44b285330fae272c2d782af0bea3c843198f35026a03e412f8151007e27ec0ec85cc80d72fe45ff888b10d21e4c38f808280a700240c3867f180618ec38e8bfe8043008400a80091d222ffc60083d51fea300c79680531ece35fc2ad8e5103aa381412d85610af60d8452c894d1cb23e8c191867f006a2fe40c3863b203217cc2a588f717f61b9c7f28a5101361d64341806b1c323dec53b853313de259405d900900ea24d458487eb0b56146427081c112da2992029cbff0cfe061c31d871c8043002424786490cbe19745fc801517f62ffc33f81870c7617cc191854b1802300c010867f14a2014c1d580d10b9a12ac039405393f20ecc139823117fa014c2438b7907621734255803f0f3501ce163844680431c745ff4017846e006400f841d084100266bf855b1ca203d478b8bf917f630046018015002e01cc00480a31d220c345ff86a9046e297c33f8ff51e5a3f940ea8fa3129e0fdc4ea89d9111e0d64446848701f6061c373901914ca38140eb8e19012214cc72c8a59009601f446b882d1e3e0a240928f350f52163c07981df01d211ec80888670f6604d449f8f4300420a4c4af83e70fad028e03984af002900265fe8bf900e6297c004801518062fec5ff8759129e15b44ea8187015e121c3c980a70cfe30043058c870b7e175c2ec8a1910d2028c11c82b0814f29945a085c10e5a21a44968083847203dc36f87cf0e9101ce00b8073046e3d9c78b801518063cb46008fe51afe156c72880f503aa2fe47d1809b0eb229447bd83f306da0524354901900a602ac1138bff0e3a061c70281d71c3214cc72c8a59009626742b788d706c215fc3d480e50599000e001828a80e72ff400b80091e2e00546018f2d18022fec6bf855b1ca203d40ea8bf901360c2c1f9818717fe240c0578e0504b629642b78083014e08e432188fd0db618942f0863f11ae20b414480db00e61ed2053cbf917f60054004801717fa026c18583f314a23e8c7bd8bff180602bc04190191e2e35fc2ad8e5101ea0754702825b14b215bc72c86e7030e0db47b38f2d1fca3a444a688d706c215fc3d482cd13de386429940839206061c6008c870b7e175c36485d90d9e286405f86cb024616a43c98b1b03460f8c112401789b22fe400a8bff17f61b9c7b380091e2e300c7968c011afe156c72880f503aa3e8c2ae8a5107662aa4069830b009e3814139883b04b6121c72c8a590ade3a4407e894d17fa399c46b882d1cde0d8415380a701fa2ff40c3868d1802182c2e785d70bb2020c2a6813705ba095452483210b8a0aa42a0801703e60f6a053d0191c3214cc49480490186006400f8578810705cc3468187069206fc2f28c010c1618dc0f581e50a3e284425c80c1140901ee5fc872914a20ecc34685c704da027c17183031092213c056821510ad002600a800901523c5c004807b1d2208dc7328e5117f200545fd8c0117fe020c4538e591cde2ff44818a270dce38146bf823904ae070470c8533125201247b38f6f0db6156c0ea8a59129a3c7c43880b101ea0c3446b8289107e21047f2836d0b02228412f80a7203205a47bd8f831366091c7d140a997f22ffc11c823717fa240c12b883f1082297c41740a78c161794085407b97f200545ff8009047229441d9875904e6121c3f3825680132fe406c8a5f1e2e35fc2ad8e5101ea07545fd8bff180602a405387390ad6147470c816b14b215bc72c867f0dce061c00a8ff51e5a3f941f98367065623ec5fe8e650d3e39bc0048bff014e19fc1b38bfd17f2036452f8793108220fc41740098b8e180404f8425012a02d429c88e91c0a024403d81910a6615ec0258929105a272c80c8fa30eb2253c004815314d206e434187f107fe2cf440740d99e2e35fc5fd8bff180602a405387390cfe061c7bd8ff506ce399406c8e5117f635fc2ad8bff180602a405387391c3205ac72c867f06ce3994737832b0d3e2ff41f988fb06da3d9c78b80f503aa29642b790190dce2fe400a8f7b1fea3cb46008fe505ba0b6c1688e9100761e244a68e050af620b42998361054e24a42bf86c70092097c7b78f831366294400488670fda165c10b80f3094e1f740ef80e102c103663008e510ab638640b58e591cde0db47b380f503aa29642b790190dce3cb47f28fa30e3a3814299804b1252235c1b0857f0f5203647488704814f029c26c40858c022fe4042802d0cc20a72053cf671e2e35fc2ad8e5101ea07545fd8bff1806037470c816b14b2) (ReplayFast.packedGroup 6 0xec43408b25065230041db81d108d206fc18a820b0bce00640df8c01030e179401e81ef0b820cb43968647094100665fc8a51003100ae4978bf914a21a7200cc2ed05721a7200bcbfd0d022fe452881870dbe179403d809f0109004603280ef019d00367b78f830f661604140858f02b900266018ff507b21bca001cbf917f6000c2f98011001a2ffc0048239046e08f449e8bfd134a00e43db88de80132fec001802b17f2002400680110be6061c33f84ad0d56298c1f983230ec6100402b85b9133e2694156400d800600ac00885f3030e19fc5fd8bf9001a08f449e8bff134a064401c86210b9a1edc0f4824b04320fcc50a8a510fd220fc4e9400d805a2fec001800d00562ffc2f9867f00122fe400b8c0316a60fcc022801917fe0fcc6018b5301a2013c25d856d13aa121c3c9802f0a12254a027cc0316a62ffc2f981870cfe1d8c191848f0c76154447b892b0c82174c47884f312860ed4243853f032e037a00ccbfd01720ba413f86a911920d6405982af008e174c40b86210536006445f404597f22fec001800d00562ffc016800907e6005c6018b531fea3e8c7bd8d951afe156c72881d51c0a096c52c85f30dce061c33f8fe501ea19ac39c832f024e174c80c804717fa39940138e1910821884002826905363a442b88f670ec603fc1b0836d126a03b2017c1870cfe18040c288f4805b2fe43e5402b97f200ac5ff88ed04722312015c00d0cfe00ac1f989c6805700ac5fe8c03001a00245a983f310ca0d64268402b97f200ec5ff40258f92127200cc061066d0036001828f00062fe40048bff02120c8c346827314a21b841d9838509d22fec601812b0bc6061c097848f0a9614740068bf9005608e40e1400d8b560034191868d012a0e9c21683a10a7d00362598233032200e40b785cb02521bfc2d687bd02fd000e004800317f20dc2001cbfb0006009437385010cfe00345ff8d951e2e00247f28d7f0ab6394407a8bf900261a8c1f9866712aa3a44732830d1c3200644a68619005a381436d80ff1e3e150c4388a0b005e0114017800904ba2fe2022c125026a097c351867f0a020fcc33381870a0219fc80c8fa3113215b43d989d50226121c5a986b5093203340d586e3051a03dc2af8066805f0024012867f001a000c28083f30d46199c01686db1d222fec4aa8e650032253478b8f1f10e2386437380131b2a381407f854303ea35fc2ad8e5101ea0c3430c8a0b20323f947b3836d1ede1604450825f005e2fe400486fc805f3dec7c189b3021a3fa44068fa2805b000c5fc8bfb1262004a012cbff17f6000c009800d00122fe40c38385046209cc52889eb16ea121c28d85b3009e1e4c4bf8937023e1702006c00309fe00245fd8bf9001a08845fe85e51032195c50c8325037e1d6401680450cea277a006c00317f62ffc0048bf90bca11440df81870d1a1814345838514a213a400986e1104a21b436c85b900b20bba002cd7f0a66394412d8e591cde0452001c00917f2000c53a875880072fe452880091f46300c5fd8d95004a19fc5ff8e9104621f2c7bd81870dce014c5fd818717f200245ff802514a2300c284827f037e28645fe832500060034017400397f2002401287cb04fe39947488bfd0a122864192802d1c0a00145fd8019129a3c5c6bf855b1ca203d4186861914a21ee42f281bf030e3dec3ac8d951f463fd46018fe51ece0db41b0857f0f52056c36387b310ce165c01789831e5601a44068fe90dee3fec07581df01d212048068121201210fc2d0814b0b3a099c0014053a0321c740238b531c0a3864029856d13aa06e424380f7020e24ac08781da80a73f946bf855b1ca203d478b830d03aa096c52c894d0c323d9c1b0836d0afe1ea472c8ff51806002424d8bf90a6627bc78f815b10e21b1c05d87b3200e40240868b0d16163fa422482ab101900be29884cd16361e4a016c06d0e1100965fc8a510012300c5fd8bff04620ef41c283b313da13a4533868d0256061c1c68349005a08e40e18b531552121c524891509ba170428c802517f62fe40048bff0d16300c097838d030e29441d9823113da08e40e181eb0bce04ac1fb88430c9a2c241da84f2804b2ff42078025096900b65ff8c0300120e345fd818717f2042411889ed14a20ecc095838507ee00ac0178bff090e300c1c6812f030e04ac34687c10f260b0c3fe8601005a17ec2dc80950b760c841be854d100e080a017c3eb17f900ae3468bff17f229443b580c511da18e44e081cd054a141c5fe863d0166039a00ccd951afe156c72881d517f2296446e802b0142041448c40178cfe0fcc4e3400980120a3c0048bf917fe0064280867f002e297c3ac894f13aa276450e848700d62ff200ccbfb0012006409686e70a0219fc6bf855b1ca203d478b8e91061a005c60086131e5a3f945fc802f17f21f2a017cf7b002a0ce427280130d4640640c788991f460fdc50e89310cce016c7328e050db621d470c8027003a081c78f882d016204d41328a0b01f2097c4d881ae80430c94266401d9e5a3c5c0028f1f1e6a36547288d7f036600743ca83d08033005c00c401d9ca235fc12d8e591cde3c5c6008bf9009224fc1e88103020100664eb894e802f002414780090042140478b8bfb1802005c02e8293003a00643468f670c260c4c7968fe51afe156c72880f503aa)))) (q (q (ReplayFast.packedGroup 6 0x29ac25083250f0600d406786fb012e0b9c0468c0d10020b5200ec007000a08f411d81c4800f01841b68f7b1ece35fc2ad8e5101ea3c5c00280171d220c3424d80071e5615ec1b0857f17f208dc7328bfd14a20754001803318063fd41ec86e7003a381436d825b1e3e01a452c88fd10e204d47b780190502163c7d182fb101a36544ae901101d6077c07484811c32002407f8072803b300c5fc800517fe08dc5fe8a51000608e414187990c9e00740188847108a207c57d8a3f09ae25fc4bd88890fdd00ce5fc8005037e005c03083f318b6000c302806f0d461d6436486cf046213a42428825006211ac11e823b1672175c2df817b0a2e00cc221805f02d900c65fc800517fe000c11c82ed009e046c0e1400780062fe40028061002e001c601823717fa29443ac8983153207745628a06800f20a41f9823d0476316c528833900de1a8c3ac86c90d9e06fc274898316721174229828312e20194266846504461cb41c383250a2e0fe4064803105ce0b4408b81ed048a001a00bc03718022fec5fc8a510006001411c8bff00ae005c258874f10fa2ce45508053169e2d5c601883f05be28fc0098a670e66303c182870a803b2fe452880030e5223b45a4839a802f2ffc01b8bfb1802000c5fc8b391542010c01e801717f2000c01b8c0117fe2ce401e806117f6010c52881bf0dc2181426483af00ba0e1200bcc03176a16d400b801c807b29444f5877f124e00f451f40438026300c11685b504e500f64bd84cc806f2fe40018bff007a01845ff8bf90006001401b403d90fa2ce45508053107e1b4201bca5107662fec11c81bf0c1601942728aa10eb20ebc118848707ee095c466832905fa1f9c4cb831502f20dcc2f38079007a00dc02184b8806f2fec305806509ca1c4c01b804b0d66295a01ec03d082501d6079847b02c901ce4dd80671fd501b6127901080d71b9c4ed40679ef60982030cbf90f950176274882510da01742c486a3116d017655088b480af2e0c5a28812809f2d24493843c8097300c59c88b309e207842778af90c0e189c06781a702ed0086063846107be008421840458c220bd201ec3f504c500a602a80ca804f2a9440740199ef60db4375400597fe00145fc8bfb0f960002007c56d0eb227344bf883f0829003624387970f262fec0f280650312003a002cbff000a2fe45288003008a2fec00c8c0105f636547958f171afe156c72880f503aa38640b58a590ade126c2bd8e590dce3e8c02783f306da3dec3408b39004e2fe4001804f07e61a0459c800d138d009e6018ff507b223ac5a980290c3a01047b38e050292223474883610a662ff473280270d6603fc4f7857f05760cfc0438017137601a422486c7136209940e48281023a25747f590110012063200ccbff000a000c022804f0e362fe452883f30d022ce46bf8759046213a401e8bf90eb213a402283f30d02001400180190d52012c020888c8097013c59c8b2d164a06c42ee82e909e900665fc8a510d561d640028003009e1c6c1f9868117fa012c0208c870bb2175c2df888d13ba24c435984e9026e2ce403287e5044a029438980f7117200644458793124e101c266888502e1012e7328bf914a21aac7968003008a013c3738fa306da3dec59c8d7f0ab6394407a81d51e2e40644408053101e386470281d704060a6c2998e5914b23d9c02589290ade186441683610afe015c1f98681138d015e6018ff507b23a4402b403d80ca01740208c870bb2175c2df8149111a27743898bfd0d66300c498803d077a2d4c303898314ce281c3f78841099a268c17e89270f2e137a02ecd9509d2013c38d86e71f460db47bd8b390ab6394407a81d51e2e40644408b2d164a014c4078e1903ae38144cb878b0bba080c0dc85331cb229647b3804b0ade186441683610afe016c6018ff507b23a4402b89291276399438c82e909e900f645c8b39044a029409b80190f26101c0b881a70079016e03283f30d460ce43868825032a05ec1e085b908ca084c48580f105ce038c06440199172300c59c8b1f03c213cc0cd8af90032084202bc99d1ef627bc0248f1f026a20340d6405390822c92027c51d15422a644ee8c02808b2fe43e5403d86ba22f40bb402f86da2282016c80f037100761758526803322b40bb401798062bec452400580062fe45ff800516720fcc35186310656003635183f314a20ecc1398487128e2c92002cbf917fe29447d18f17000635fc2ad8e5101ea07546018ff507b21f2c5fd8e190dce05ac72c8a590ade00143558f2d002e00345ff8c03000a005c39c400da0321c743328e051ece14cc340836706da012c4ce8e650c3220b449483611d223cb46008f7b0e0a01241538f1f026a003200bcbf914a21aac600800317f608c43e5875909d22a6459c83b304e62de42438b25037e005c201831709e9005e0018bfb15322ce45fc8a51076609cc2438b25037e24541188b7907622dc421d875914ee29a45fe8903002e207c1d68502800b3c5c6bf855b1ca203d40ea8bff1806000c5fd8e1902d629642b78e590dce2fe43e58f7b1f46006400280190e71001680c871d0cca23ac7028f670a661a041b3836d00962ff47328619000a0d840ad81250d8e1ecc14082471d22007200ccbff1806000c5fd8bf904620fcc3ac84e915322ce452883b304e62de424385b50bda) (q (ReplayFast.packedGroup 6 0x6c5be82f280370054001800917f213141a6400d97f6008c00f801b02f60114006400b801200540018a99000a2fe45a982290ff617cc4e885dd0ede0b0c0058516808708dc011801b05d20f8405e84b6807f008c00d823705d21aa40598a12805b003c5fc893117f6003c340800507e600bc600806509ca247401f801517fe00240018a99005900fe06886fe805f002400a88eb000500960a78a1f122e1c12010cbff11fe238c26f4013802a000c0048b5302cd00463d982810095003e0108bfd0026003c5fc800518022fec4398a4b14a60042010cbfd0d52004c5ff8bfd046e2fec05c804f0f59004e5ff8015001e00240018a99102e011c40e4011864605f420082ce801f002400a8003001e2cec008400f802a2ff41c48d7f0ab639440ea89bd1cce00ec35c89e917f60ba411b863d0d520a8c3c387ad0172064c00780b3000a38143738fa30f66001c009801500121d3c001401398023cb45ff806509ca0a5c748804f0e3200fc41182cf12ca022c0ba8e190232010a007c009002a000c0078b3b00230a845ff400f802a2fec0098ff517fa02cc1b68f7b05d20e246bf855b1ca207544de8e670012000c54c80f5000a3814373825b0d7227a41348fa3002208dc34086a9032602e43d6863d04e21e1c0078011002a2ff41f9868117f60ba411b863d0f5a066c3548667002600240018a99000a2d4c33c85d3110e0b1c1da8ac3068d003e6008f2d11ae2ffc03284e5052e013c38c803f059e022c70c800f1d220464021889b0fe200840188029004a05d41ad802f0095004600a800317f200445ff40299ef60db402483d50051013e002801517f60a8c6008bfd05d218f414284e500ca00240018a99078a247431385ff0c2e07fc211815f02aa00fa01dcd7f1c3200ea00ac04f17f2005201fc3d3007e1aea027cbff00022fea024cc01093600a2019cf2b1802247c027402b80923f940998141005600cc0ef40379e56086a019c0e9006600dc1898ff50dc9013e24d8174804f0db4013404b9f461ecc02487a51f061c9c7b3802d9672253c029802c809325742cb802b03be03a41278032808711bc2978f2103e100f626082db09cd00ee2ad816b17f500de80981ce806740440e740319e4221c2015d01901e500a64e5857e804f15f42c04025927e3dc2010c54504b1005e01d8bfe80130024601801317f500260108009002e300c03b828f0009005e00b8021980614045fc8bff00120014601802107e62fec351812d0d02000c337823d04860042010cc03004200140e58bfa80430024124802117f600045ff402197fe0024020800300222fe2004cbfb180600140e58c03000a0a3c010800917f62ffc4208bf900520002010cc0317f600945fe819905d21a94049800917fe00045fc89a1004201542ca823908ae06443a1829f03a6174402c81f8804b2fec0048bf917fe000442a802197fe10244d081590f2100565288872801300243e58bf880132fec1f98c03090a00140968009066a102c27283390fb6184c03282cf134a023a004c00918062fec3738501002900260048501180500267958f67180600145fd81cb1f461b9c6bf855b1ca2075470c816b14b2004c1b683f3090a3dec07a868100063fdc5fc89dd119223f474889311cca09a40988e050db60d84126857f000e1ecc1408021101a002480c84c9141a1bfa010c00517f20af406a80fe802b2fe45258c03000a2fec0e582fb1b2a15b47d18d7f0ab639440ea8e1902d62964009836d07e61a8c2428f7b01ea1a040018ff713ba232411c88fd17fe3a444988e6504d212ec70286db01fe15c44ea8a37066e3c842438a6714e6295c43884dd002a079c4799019128215fc5a7878b132e25fc1ff82bd026a1ecc140800904ca09646d487b103f900760008bfa802f2ffc0008bfa802b2fec2648a0d02e10046550887d16722944029883f0405003e5fd8e1900d500362bb85750a4900165fd8bf917fe001400087ca800f3dec1b686c6800b2fe40018bff000e24bc00a8bfb00c2001c0018005046e2ff40088c030056003c5fc8b390019005659c8027041e0a6a008cbfb001e001411d806100290036497820f1802182c0df8bff14a229bc44c8a990e5a15b414d89d5090e1e84006400f97f22ffc0038003125e294459c86cd041e003a003cd7f0ab6394407a8f17000a005c748830d17f22ffc11b8e6517fa01847bd81d500063d9c1b68007203200ec5fd8e1903ae381436d86e71cb2296447e8533125239bc30c815b06c203e43638011180201247b7801905023e8c3ac880d048e13a40048ff51fee184c41385dd00b5004678b8bff046e2ff401d86db1e3e2ce480c8f671d223dec47582bb1fee21642a18f6f00320a04004880d1f4500264ae859700da01d2003cbfb000e3004030801d1f46004470286e71afe156c72881d504b62964002801711fa1b6c78b8f1f10e203d4748830d0c320a247bd8f67004a03e41b686c70f663fd40018c0307b20a042c784e51052182c03280a5044a08dc7328e591cde2fe411c81bf1e5a0fcc5ff8bfd1672008470c853312520124406895d202203ac0ef80e9090200247f580670a12179410386a1026e237c36486cf006627d2008cbf9000a08e40df8c0110522ffc11b8bfd11da193c04c803109260bc41f6801080671cb46008829044a06fc3058c5b14a2) (ReplayFast.packedGroup 5 0x565ff8bfb00020024001822917f212ec4ec85b480272ff4003800b008209fa007c18717fe1e4c3888601000e00145fc82dd0f8a285c0b8400b800e0014284800b18020d8c3508bfa801700240058bfb17fe000430e80028017001400385e30a1200240c38bfb037e2d4c3658015047a08ec11b870308562ffc5fe85f90c1200741f980031532002c00a823717fa08f40028bfb04762fe45ff801d00060fcc00381bf0e06142411c8021052a004c2db800f063226a2005c03d091a06d400584f30d2a0ed200acbfb030e001400385e3037e1b2c284800916a619fc39c8013091e0fcc191803d091a0adc2d88a9b0ce200d4359869f09da002c0cd801080272fe4084400f8322003a008c007037e001410889590b7212f435b400f80122d4c54c8bf90452292c51b800f0ada2734533848710421cfa007ca73033900361f98681000a001c60083630c161cec02687e9079a0cb418e8095078a018c21c400b800e17e400280890771001e0038bfb005e002c0028c0106ca0d7c31683f3001a0c8c028803e801b2fe40078931000e00545fd802f0016001460083f306ca0d7c316868100fe03441c586b702e1002e00a8005000e2fe4007893117fe000c5fd802f18020d941af862d00ca139463786810ada22644ea848711961e4c16c818701a21b7c1db822b065a180404a8182800f2ffc003802d000a002c11d823d17f600340de8290801b001400a8bf9001e24c4005800900062a645fd80650472007c01185b90302194c31f82f10e36082a005cd7f0ab6005472881d500762964748894d0da600240018a99001e2fe470c89311c0a14cc012858d046e39944948859006215842b8801f00462fec2dc8181000a3004795803307e61fec005801b123e17cc2ee8f67004e1b2c32982db001a004a003cbf90f9635fc2ad80151ca207545ff803b14b200b4748894d0da600240018a99001e2fe470c89311c0a14cc012858d17f6006403280431cca24a442c8031000a0f542b085711ef600a41b6802b1e5a072c48f8ff502ea001c0088015001e00145fd8681006e06ec0e081bd0f261d5c04a829080233e8c008403f85221eac0c5403797f2003c4368021002a000c2628009176a007c0118a9917f624c42dc8181000a194c3e2863f0ece1dcc48283b703360204276826f07ba1a3c419402b802a0024475800280330054004800311d63002006cd7f0ab6005472881d5007629644a686d31c3214cc012824d00122fec2c68f7b000e0db401f8e651252216401b80191f060a040068ff500561e947d1401b802a000c0048a9905fe2cdc5a986c30d12205c5fc800f10da0b7c04e80210d2e))) (q (ReplayFast.packedGroup 3 0x2ff41f98c870022190c0098bfb000e0014506800f07e61a0426484850dfd004e0c38323091a170c279808d131d0046007800700162ffc5fd80010006002454c85c9008200142f483f30d021b243678c8713ba0da403f85a90d6600440cd801306f5005601c85ca8027061c246400f97fe2fec000800300122fe4009800f0e120ddc41b89cc801f004c5fd800700162ffc00281bf002a30041b18019001e1ad411c86550c8621a403284e500e2033a007c00700162ffc0098bfb000a005460080190f26182c1b181bf0bd2000436486cf0cfe061c365800f1096194c18f8279079a0cb406b821f09a500665fc883f0f85) (q (ReplayFast.packedGroup 2 0x2c020814917fa005c0078bfb000e002c6438005037e000c60080b7000208ec3168015001900065fd8005000e002c64380031802182c1b181bf0082003c1f9868117fe000436486cf00fe16a403284e5078a033c17383ce8007002c5fd800717fe0004001800916a62a642e481bf000a17a450680410292) (ReplayFast.packedGroup 0 0x2fe43e5800717f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800240000004000040000000008002004a000000420200090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800240000004000040000000008002004a000000420200090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800240000004000040000000008002004a000000420200090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 45, 53, 58, 85, 87, 90, 101, 115, 154, 174, 202, 205, 219, 235, 250] 0x40008000800240000004000040000000008002004a000000420200090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
