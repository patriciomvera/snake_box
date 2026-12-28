import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2ec568ab)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc758730c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15222414809)) (.fork (leaf 0x1161ab) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfedf625e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ca38c52865)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11b806)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1161fb)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10a163) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd65a5348)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xbe15c27847)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021f43a83d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c728e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1298a2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcf597242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d81b) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10fe18268)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1141df)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe65c5250)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b45282d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1308b0)) (leaf 0x3a43c86d0d61a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbc5712e0)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15229c52889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf45e1258)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12581a)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578a9) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613266)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10c145) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xecdd2254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd2d9e33a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc3d802fe)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf025c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744a88d) (leaf 0x146685508))) (.fork (.fork (leaf 0x10815d) (leaf 0xdfdb836e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x111e1c436)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3344e85d)) (.fork (leaf 0xee1cc33857) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744c821) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c124e)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1d2394628a5)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb956b236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf25dd256)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x2023c4768e9)) (.fork (leaf 0x13225c4a889) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x133836)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043f841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd159b244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105603262)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e88c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc568ab) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12e8ac)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422744d88d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43a859) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1a233c668cb)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629451883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c738c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11d80a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7)) (.fork (leaf 0x1622a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12d82a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10e615266)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea394718c5)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d53a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744a815) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd4da2246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x10960b264)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11f88e)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5582b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2dc578a7)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x113e2026a)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe3dc024e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc8589310)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x109147) (leaf 0xb8569236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf15db256)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5786f)) (.fork (leaf 0x114197) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124898)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10ae0e264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc738e3)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe9dcc252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122894)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11519b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b3364)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110619430)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x116a2b)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe6dc6250)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x121812)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1025fd260)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca31452865)) (.fork (leaf 0x15626c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x1722a453889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf55e3258)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc54831) (leaf 0x15687c))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10de14266)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da394718a5)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4561234)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeddd4254)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x132834)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc4d82302)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62d459893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1358ba)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1005f93f0)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239452865)) (.fork (leaf 0x15623445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba56d236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e2bc53827) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12c8a8)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd95ab248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc56891) (leaf 0x1558fa))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10ce12266)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639471863)) (.fork (leaf 0x2022043c841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb255d2b8)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd1d9c336)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc357f23c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b45582b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef25c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x11161b434)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1662ac51883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc838e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xce595242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150870))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbf57723a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf75e725a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b1360)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c456891) (leaf 0x15787e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x134838)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10f1fb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12b826)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x109e0c264)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11318f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12222408809)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12f8ae)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11462126a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc7d8830e)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x19222424809)) (.fork (leaf 0x1da2b4558a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfedf63ea)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x101147) (leaf 0xb7d68236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf0dda256)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x124818)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee19c2b847)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d418)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe95cb252)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1d239454869)) (.fork (leaf 0x1a62cc49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x122814)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5582f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110619268)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1151df)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c678c7)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe65c5388)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x101dfc260)) (leaf 0x1181d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea39462865)) (.fork (leaf 0x19623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf4de2258)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10d613424)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 40 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11a804)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xed5d3254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x123816)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x152874))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc4581300)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf03de)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x144858))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b924c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13583a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x128820)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d239462865)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb9d6c236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12c828)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x2023c4748d1)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd8daa248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043e841) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb1d5c2b6)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac1682b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b45588b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfadee25c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b724c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2d459833) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11161b268)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c54869)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x87)) (.fork (leaf 0x1722a452889) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12d8aa)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10e615428)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea39471865)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb5d64234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd55a3246)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10960b414)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce31c53867)) (.fork (leaf 0x11018f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc658523e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x18620c21803)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f82e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c578a7)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x113e2043e)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x120810)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3a472865)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x114a27)) (.fork (leaf 0x117197) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd7da8248)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce39471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x151872))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11e80c)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x79072)) (.fork (leaf 0x15e2b4558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1422744d895) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a268)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b8c7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629451883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc638a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x121892)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1025fd3f8)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x85)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10de14426)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da39471865)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ca2d452825) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd45a1246)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11f80e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3945a8a5)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe5dc4250)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c728c9)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x130830)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3b472865)) (.fork (leaf 0x13623c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbbd702de)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf3de0258)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1622bc56831) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x10ce12422)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x20220438841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x109145) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd259d338)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfb5ef3dc)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744d88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x10215d) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x111e1c268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a85d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62ac51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x129822)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a472869)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbfd782ee)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456891) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1348b8)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca38c62865)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149862))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12b8a6)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c416)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11518f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc758723e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x10f1ab) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfe5f525e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc568ab)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x114621440)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dac3b68972892f1c244b244958ebe28643ae44938de6241c42c449183be2582227c44f12c5123e4b28477076d076e0ed896086f30de44e1837a88370c9c20d448d860211d437d87648917257c08b83c10731122618985f30a521482243c2af05560bea242c8bf090705f44af44818cb611d223cc761142a1d9223bc82f10620bba23ac76f0ed20c020a5c9610372052c0ed447388ce1dbc39e446f86360f9a231c32d08bb102c1ef44558fbe1152227c44f0f6211563f1830088a710341ef44518f061e1c177444f92c61eb413f87b087e70fcc308444d9bca37d21cdc39b1881112e1cd8c3e88930e6c61e4447873630ea222c39b18710cf619e8b5688870cf45aa4441867a2d4a21fc33d16a110f619e8b4e86ab0d545a4443b86aa2d1a21cc355168910de1aa8b42886b0d545a0435986b22caa219c359165110c61ac8b26885f0d64592442d86b22c8a215c00b163510a61bb8acc88470ddc565442186ee2b2220fc377158d10661ad8aaa86c30d8454d43cf86c22a621b1c36315190e3e1b18a8a86af29f41c7835714dd0f2e1c78a6a877f256c23c424192b20902116c9550459040e4aa81028093256402443bb921612dc30d43b792ca2494383887c874b01fc183c30701990e8e377888f10b90e7e377888f0e410e76629870918a90e6e61a8001186d0ba617482d0873305e44af436d819a0084069435f80d2018a1aecaa309722a921accb1f06262c821aacb3d167e04664af81190a9e25921a9cb2d13422cba1a1cb5916b605160a2895e867b2d2c18b8b4c81571384055896083432c34585899d15cd002e0058afb1611002e1cc81a106ee2b3c1b78ac106da2ac41b08aa106a60d0c1aa835906ba0cf40058df31be228c2005c00b147d0cf619e8a4c86bb0d7452b435986b229921aac35514e90d0e1a18a8486a70d7c54941a186ee0dbc1ad836106c62b8c5728ad115a62b3455e8abf15662ab454d8a8d07360d5c1a98a6d14de29a452e81a114b50e6e53e80c714ed0e661bb836f06b62bdc57c8ae7072a2b7c5668abf15562a8c4c58aa4872b2b9c568899715a50e3e1c78a59061e296a1c7c35314b90dde561831515890dbe1ad836d155d0d6e1b7837706b60d5c1a98a7f150229e45368a6f14d229740cf8a5a86ef0d8c547436f86c22a721b6c36d06c60d7c548436d86c22a7a1b1ca8700062a221b0ca9506222a5a1afc34306b62a0a1a1c355068629ca1aac35906aa298a1acc35d06b229521aec35d06be37c46f78a2e86bf002c51e435d867a292a1adc34306ae29c21a1c355068629821aac35906aa294a1acc35906b637bc6f68a2c86b7002c51d4359867a29221abc34306a6297a1a1c355068629421aac35506ae37b46f58a2a86af002c51c4355867a291a1a9c343149e0d4c1aa8de91bce289a1aac00b14690d4e19e8a4286870d0c1a98deb1bd228a21a9c00b146d0d0e522833d92b22902005c9551465002600489df00150ca600489dd00150c9e00489db00150c7e00489d900150c7600489cf0015001e00489bb001500160028983000d0c5e0028981000d0c56002897f000d000e002897d000d0006000897b00050c4e000897900050c46000897700050c3e000897500050c064ad895712dd0bee4ac895512d90bbe4ab895b12d50b964aa895912d10b8e005895300110b5e4a5800a85ab252400542d3928e002a167c94300150b36466800a857b206400542b7902e002a14ec71d000d0a5638d8006850f1c64003427f8e2e001a13ec715000d09ee387800684db1b6c001426b8dae000a132c6d50005098e368800a84bf1b34005425d8ac6001a12dc561000d09662af800684ab157400342538ab6001a128c559000d093e2ab8006849b154c003424b8aa2001a124c51f0005091e28d8002847b1464001423b8a2e000a11cc515000508d626d800684671364003422789ae001a112c4d5000d088e269800684431344003421f899e001a10ec4cd000d086e26580068433132400342178942000a10ac49f0005084e24b8002840b124c00341f78922001a0f7c48f000d0766246800683a3122400341cf890e001a0e5c485000d071624180068387120400341ad88aa000a0d4c4510005069e2278002834b113400141a18896000a0cfc449000505de0038447000905d60038445000905ce0038443000905be0038441000905b6003843f0009055e003843d00090536001843b000104e60018439000104d60018437000104c60018435000104ae00184330001049600184310001048e21180088243107c004411f8832002208ec3cf0011046e18b8008822b0c5400441098626002207ac311001103ce187800881e3094400240ef849a0012076c24b000903ae1248004811b0864004408b842e0022044c2150011021e1098008810b0494002408382460012030c1210009017e08e800480bb046c002405b81e2000202cc0ef00010156046800480a7022c002405181120012027c087000901360428004807f020c002403b80c20002017c05f000100b602e80008057016c000402980b20002013c0550009009602880048047013c0024021809a001200fc029000100760028021000d006e002801f000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc4403e80628a0b222c44685070a0904fe189813f022603da2b5c4dd0ad50e7e002839e88c7118c4b346d78542270c15140d7804e008c06b46d5854a263c14f46d389f627ac28046198c3227b430b43e587ca259a251c4a312c10f7e1ef89668da30f944b3437586ea25922cfc59f12b90a2e14589628d9f000436f431f863e233a366c87f12c91b2e44389648d9322044b24327864e24d2363c0050e411b0e43e89648d8322144b244258652109234cc69912c11a5634a8960898702044ad84c28d7f1ec44b146b7862603da144c28912c50a361468962851f0a3c4b142938526258a148c29112c5159618b85648d530c44031417f82fe257a1bec37d12c90dee1bd896487a30c7c1e8417b82f6257a0b2c16512b9057e0af895c80af000c02b416182c225720b1c16312b9148618985208b37166c4ae45958b2a25722cec59d12b9165e2cb895c8d3b0ca44a2469b91ee259a34bc8fb12cd1a4e47989668d131a6c4b0466f91f2259a252c8f512cd0f861f0896683c307844b041e383c62582236c311094910c634e8960884f1a4c4b040098012109a210c8ab1232216201ac03508da25721b1c43108422c540d08b1715f62bfc575836315a202ac569442195f610822afccf30abe33d20aec15d12b916664b389270bf61662335c0a701420b92334c6a7096e13f2333c95f028204441cc466392be04340c381828087081c02180cc8cbf0c94172465b8012109a2e8c5d114f510862108b028ae715cc6dc46578ae636da1aec35d154d16f62de8ab68c87258c37988050f5918be25a862b8c921852314cbdd0c9a2f7a312c3af07860c641d046238c8e14bc30c460b92e610ac32586148c1333cc3f28cf48c0711ac39f45ff86da0bea2efc00505f5177660d820f183117665f58bdd13722f7a2ebcca50ee2329a2eac6a50d290f0e45f83c312c9174e1e083948b7311d42dc830089cf02a40f241818302257a22ec20f12be0f24022839888af044c4af442b920a24044b9441985a227121cac3a1138d0dde22e8966841f083c4af436f837606e417242c5858a1f944b1435b861e115a1acc61913ee18521aac90906a714b430843438a86191c31d433d81a2263c06b40c5855a0aa44b8400b86a6174c19e835506c22cec1ac84190686002c1ad836f06ee2c6c58e8395018a2b4c58684e7154903165558abf08562b4458580c5156510ae5668abb15962b845798afb16090d0e1a18adb0856068457744198856068420c8af3160e002c58e45d3827a2d921a9cb7916ee174c5b3835316d1174e1b08b370876110c219c13d16c50d8621985d308422c1c1b0841915e9174e58c842115f62c0a210c36115e22bbc1ca836386ae2b5a1b0c35706862b721abc4210ba617541b083630ba20d5a2eac35d1551174e2de8ab88ba329dc0238a78800f309c0038c288b9f31840028c628b9b1c9c63845cb9a520c2c69345c99b1622b46c445739b6a24646d944299baa0ca46eb44239bba00246ef441986862b8421485bd06de2af21a1c42306860d7420c43438b7a2aea09ecb59027a2d641a189610ae62d6a09ec95d027a2d6a1cecc55073a259411f8c528b8f24242e2c5350c21170e4af83c10b7e121c2e0c10f030e06022dfc95f031600f424145bd9566020455a417d96162c342878509060105e664f8cb3196a32946538c991396324201bc46b12aa00da02fc95f02f2017c0be45bb92ce24242f488fa8b731bb43a045b790021ff44b945b5923223441f245b38c92191c23a45b18a6a242435b86168b5f12c430d45ad8a6a185a1c2cd6d070a35ba2d5c9630b4a28743d945a990ba284442f45a78b46197424c45a58f56258a2d1c65f0cc611d22ccc96711e6287447d458f87c6259a076c29b01da0a822c6c59912b905160a2857312c1011e023895e86ff0dfc1c082fa8b0f0cec19c82e48b070ea41d889708af71dec3c083008a1b1eb44b1450b87e20c841f345078a1614344b9450591222234445888f0602141428389728af335b44498d6e8aef1fd43fd83008aeb0e844e441df92c207fc09481de814701ec05180d28adb144428989728ad712b427c45698bbe17744b9456789ca221a2b1c47506021b8439f45618d5a1a522afc7eb0fd20c022aec65712e5156e44a889712e5156623a873a8aaf2e545d5454d92ca15242a64555896e258a271c7b512c50c6e18d84e28aa7099413687388aa3089c11184f683bb07744b0454f92be060c4d284828a9b259449384770a97220450a88848a8f0ee44b844d389a625722a2c1ff01ad15062b7853f8a56148229ccd9d063e367a292c32107c9147e67982b119e9147618086ed0f69146e47b8a0b11f914666638cda863b34cc18e8d3489e336fc278451783fe034228ac32d07bd13d619083e089e72594381826b09c113262648dc889e313246e344d189a2258a277c88d111625ca272c921123625ca271c3f107c91386441896489b7257c1b5836502fd1366323864089af1d443a4873a89ab25742cc82510b2d134e12c82530b29134614789bf0521133e4af83c709050e0e6b683831add13363a1874d0e75132e39c8a190e6d13266e183271b89131e301860105dd12f623b88f2893f1e3c24f44a78a922592251c69714161a72250c76d114e1cea24fc78d05dd060e0c1895e893b190450486388937089c12983008933) (ReplayFast.packedGroup 6 0x192c4b9487f99d63402032c0650d5121f66808d12909725840ff814303b51bee23a83010df61d9a424c6ef0e7921062608636907f1e6c6a388331aa620ee6b28d74858b0b1417d48338ba2172c2648717086613c421d482d8c920c02414c5e10b29209e39d8a0d0e79207e257846c903b192425f863c83ef119439d880f03ee27a427f481b895611b20f0c96103b626a40f0420588ce1cec102858c88b7116c1ad481984ba093c31f451d8de6076639c81d90e81113e4b1844f08aa12d428e4817875e15d240ac9630de6245c286481388d222ac39c4811900611a425b86b309f1203e0fb81d909f5088e30882230c2d20063e087d28137258c48b86428133026404d82e48ffb1a943f0869e8ff30f0c1e3875c8fef217c3e081d10fe307bc2ca47ef836e06d43d647eb8a8618fa3edc23f0fb60a6a329c95d02be267c0b2422992c608a415582928c9f11d4329864e8fd3109c50086988fcb117c1ad46f782660b92372c6e50dee1b3a2a5c54b12c91f862b8856f05dd1f7e230835a8fbb044c35b47d9922e1bcc42d453f8ade14fa26cc54309b11f5618084750dfa1d9a3e9c86110be1bbc2998300850f217c14388588f9b14cc30947c99046209417747c78dd21b3a0a2c143025a2574352814508611f1632481978c8227f431e409d813a1eba0c8c191032e121a3e0c88f11220c023dfc143025a25740a285608cbf0c8c32f47bd924e259218dc31b12cd1eee0db81b505c91ed60c3818b090d0cde08886b6866b0cdc19a82e48f67061c0c582fa8f630fc41f347af83f607ac09481e485d70bac40289628f5b099c13482e48e2b20a441582ee8c9f126432784748e2720a4388c7010d9d1c3e6808d030a3e1c366738cc919a5164e2c9858b0d111c2e6a68d628e1335346af44479a86347c22346e399f2342a36fcccf19d11ad66678ce28bbb32ac65f45d5990232522e6cc811935111622285cc8b9f2f8c5fc45c997c62ffa2b9c43d179915365dc8bcc8a832ee45e94435886a2eaa23fcb6d170d04f609e8b80886f2db45c043cf879e1c5467243cf879e1c4c66843cf873a1c44660439d800e17746564007800e173c64b4007873a0f3c21b800718950e761ce8c82879f11f41e7870f182111f623e870d17f511f623d870b17c911ee21e8709179d10f621e86e3177510f621a86df175910d6216843d172d10b609e843517050d7e188835e827b10b409e8b6e812f050c4b0812d029217544ae40698616203a031c311012e01a40d88062889b04d4095854c88870c4c41586010a810ca635a8329100222c448a8944883b205440943cd902a11fa186c8c708f9084649f847a837f08440df406f842201ba122c30d048908be186822e80970c340254039879a00e2082c41d020901b620e806c86af0d5c221438f86ae2bfc1c785c9162510b61ab842d089a2c0229cc5390ae51c6629c87188ba3174438c47ab9ad635ea3d4cd691af51e766b58d788f3735a46bc47939a9235623c8cd491aad1e0668b844a8eff33c4683477d99de341a3bdccf11a091de66778d048eef331c66e475f994232da3aacca3196d1d4e6508cb88e9f328c65c474d888232321cdcc0507351cde603839a8e5f2f6c5f7472d97b22fba390cbdb17e11c7e5d98bc48017002c5d1471d80162e82221caff08590d5e221835715b1110e56a8aec88473734211443b9b96108a219cdcb1ba10d861b08b8a87970d845c4400b86c2002c5c6436387962dc21b0c71d0866110c21d836306c22ce238ec3cb16e91c6e1e58b728847373c21144c99b8213222b9cdb10ae51c666d785728caf36b432b47179b56195a29ccd870a7117466c285388b9736042e845bd9afe16f2225cd25089511266918448863b348418e85cb1a590c7618e8d388e2b3334389ccbd0e2332a42eecc930b9f0e7463f444198a2110221fcc4f087d10e662684388b9b312421b439d800e17342e78c47073a315a2e7c5cf18c917362e68c728737305c1cd442f982a10ba20fcc13083d111660783ce800f1c3c2228007181a177460e4007800e30aa387cbf70e1b2f84385cbcb0e132edc371cba90dbf2e4c21ecb7f086b04f45b5442d96220e3a09ec5c9027a10f421a8b31161e10b209ec13d16b9172657e844d95aa2ba21aeca6906b910a6533835c8847113421184291bb5108e2118de2889b11342e484291bb117262118de08a7314e46cd85c91b2114e629c8da48ba317446cc85c91b1d174629c8da28b7b16f46cb85c91b1916f629c8da08897112c2e58d3088970c7469e44498892172c6974449863a34ea223c4470b9634aa223c31d1a6d11062208447073a317a223c5cf18d911062e68c7a887f10fc220839d18b911062e78c6a887f173463c4439887210fc1ce8c5a887f173c63444398b9a31da21bc43708720e7462c44398b9e319a21bc5cd18e90e6e1cd84370bba309221bc007186510be225842f0bba308a217c0071861107e224841f0bba308220fc007185d0f3e22383cf0bba307a1e7c00718590f2e1e5844106c62cd421c43cb827a2d821c7c38f087e10dc2178b32871f04f45af435d883e16f41ae83cf071e0f2c2e843338666209c4b246dd9b260f0c6ca46db905614b42f9852084f711d4180873f04f61d8a07bc3130282044407b46d985ba0b42182c30505a114964b383f10a4914fe189853e8a0f))) (q (ReplayFast.packedGroup 6 0x15bc2904955923223542c7406b89722554035447f8e3611fa501c0a905a127fe485866e93f724a433749f9865e0cc417249f58be212924f9c1d1060127b625b89e693d711d44f4c4650e7d279e37989170f6d2786294861093bf259c3c2892511e5277625b86b30b8d276e689844893b311a439c40af815e0b924eac7c10a66216a4e7c52d0a4126b62f489ac8c1f183c30840a5813e029417249cd8de6204a4c3c0d3130e03523c0c7810f21272e2bc8964885b10b421a855711862dea116c6f50459260667e831d9302343c18e489d913a35ba4e4cb0d01c62c2a211cd4b1a9e359c3d585d10992108c278871712a325442e5487d90fa1122371cca51396329a223c6e3088d271e4b086bd0d461a62213c961084e27c434449c58bce130440d41fd83fa034a307ca050c1d270e5e4862917a22f9a4a7c95d08d2253a4e0c0ad0f59188e6ba85ca8b8317044af445d8d66188a22bc45708b9053e484895280b3016400f814e91b70eac46d45d997da17645e48bd08cb3103428546558caa19641804387870e25c24dfc09f012119865ee866117bd26f64ae81eb02bd024603d86a8811f023c04882e4937734046ba8d131aca11244dac97f1aa526ce4de828e86eb25941e0837487130e244498964932703344c980ce8fbb05043ee40ff81f603fc4ae89af8d4a18424d6c92911fd26ae11f86d493530a844e0829e81fb03ec07e885a9313258c1498989051915864b087e10ac126860988125134225824d3c07f0541269635384b709f1268e0ce800305f5268635287e10d29267e2f8890b11fd267642d89f510c1266e2fd892711fd265e3fd87c100060aec17d499592161842382c7050d9d263e48488fe931b257c0bf89870301262e4b0820f0bf61fa249ac2ef0e2a24d23dec1130f7924fe410892511fd0096013802502c11aae29b81608d271a94355815e89eb01fc067429581a2013406641d98e82076414a83008357249c34941a3971e2e440d181ab05f5037e0ae806102bd037606e80df12e103c607882fa897b259c1f884f48843259c49384bc81171ba421040878116021c24148a7862e0c0241fc0a9015610c2419c7ff100e25ca36ec6dd1ace1eac4a8883288531b74453893f196a3314657883e86c710a45be895f12ba2da44618363170a2e624c1c6dd10651e064538780888f24fc45384468b7b1b742de431d914e0c7238dc4290e35111644d84448873226c21c443f913610fa3a6c89b0e990f2e21483ca86c310a41b1435d88520d82003c42911360d74003457388520d742b9447b88520d7423d43cf86ba226c21483ce873b0d74214889b073a32fa09ec35d085204f223ec42906ba11f221ac42906ba10d2216c42906ba10b20d0c42906ba068221ec42906ba10f45e9471f80161c7a2e8c6dd0ba114e636e85388e331b7438c45cb8dba172a3c9c93f0f251e4649f87908893229c224444b914e34642254981927e35124bfc93f1a8d25f626e84df05dd1046403869c841710441de8303041600224bdc96305de25bc373850c8ccb2ed45de46618cca198418049798bc625de324835892eb259418087c10dfa138224bc95d03d604dc0ae423f847e125a45cc703117125be3c4878b05dd25b61e08113073125ae49388f3920e23ca0bdc17b135e060a4b4c963090e13424adc9670bf624a4349495985c20b421c7c9631996147c1c749578f8220842a5495390421f0442f49519aea35dc2bc8d5d1ac1253e3598596929b35b40ce8d6e92970d74214843516f9252608b8180928f132438b84f10845251631c8a050c6d228e391872505dd1c76449838b12c9002e214871d128a2dec4a188a3001525161e5800a9287230c5b3493f9a7e0ccc6a04429965a14dc597435d86ba11ac21448a79a3a202468d44239ba6108a451c36306c10c6e4b0809303fe229a10cc96708120c6a0cec8a311420c02020c19d0082153a084c6490c56086431e40f3821203cc15042ab846e0aac36a46f98df21b3a13ec27d0d8124d63748858926712e425b8290926327a427d4923897212dc26847cd8d7227a43e6492182da05cc29987d304ba185a3e6c6470f991ae632385330c2d1ac635886b9093124764b086bb0d661244094895c84a71844129861491fb1c0c177437f86fe0de2032c07300c909f613e86c291f70fec47cc3e907cd23de0ff895e909311d4424830086f70dd41bd8237010a0bea44cc475113120fe6618cd919d620fa47ac47506021bbc3a048f390421a6a476c92712c9239e49387ea912f225c3a048af8ede22ba470c40b07cd236e1d3897091a70c4c17748cf9ac235c2466cb8f033a2e421c0c965021e0e041bc465597ba19545ef441b87ea106a465c649096a0d5a309c3f708490e3e6698ce719f90d5e30989f30c2906861ab81a1071d2326016828a918f321464c45db971e176c5c848c59ada228c6b748c3971e063c5c848c199e60afc67a48bf80fe033245ec433087519665ee865917bd15de679857719e922e637386ce916f06bc0d882e4916707d4248483d907a18423b0c76114261d8a457c4671166209a453c96103d604a4248489b98861bd462245238a46148241fc77f0e1e1e046898791089220fa440c6451101226618085b90dda225e4f2873e912b14cc44888568fd7191c3f548878a420bba442c2550c2d220e0ff80cc9103) (q (ReplayFast.packedGroup 6 0xa8a23ec6a7147d111623e84449583028403d80cc90771e6c4da883b13052a6623a8a989427119439d46fb88aa1bec180847514261bb4363419d9ada06746b74a5b99aa339c3048a5b19f92afe2a489ce957b01dc4c345a3836a29ba240c5a3090117762ea85dc95771b9c38245c5922e171255cc9610152212a55bc6f30b4927b62fc89ec903f020440f4ab58a6a183a554c9fd155107460e884fc956712dc1aa4ab1896e0d4e48b8352955f137c4be84510e212ab61b783de93db13044f64aab818603040ae47118dd61c4240ac4b7102922f629c865711792aa60b7817515392a9e0b6817315392a96379850c954705b40b9853312a52a8637886f6953f1bac38186ce953b25943e086cb0a961bf42a183009537150c2a54a99904e11942dc4a97862a0c0254ac80312f523e61fe88f8923f247c4b94a93838a13da548c16902c529e648b87cc94d71dcc18048b392c2079c4594a5b8a3e332245ec4c909e222f238bc71709e10fa61f483ed12e128fe25b8811150e0572024c047009128ae53c8a3e93cb29e465d89e4885b29ac52d842c873732ec53c839a884729e421146dd94f21b72214ccbb14f210a24a5ca6b14b6252a4c1ca791305177665d85dc8eef32ec3bb4519997614622b9ca5b14d615ca23dca5b14d611ea1e7ccbb14d6296c51583ce827b296c09e447d94b629ac23e443594b629ac21a41a194b606822abca6b0aad10f65358a5b08791c7e535871e801729ac0058bb3178d132653c84c889e329e42784a8f9976330a546ca6b17612a2e5358bae951332ec6624a87900611ac27c481590062052542c4750ec12a0e4b383e907f61b422d3c7070d9512062d38481093126de4b386d1136e0f82416c64710592a0607d86b694ff02ac0548698873b14dc308400794d632ec52d80070bba1b8c1ce494794f21c644a34a7d916e02720cec71d062a06724fac3ff081e06322e4c54d0217172420f402792ce24244fa40218042009c2a74085869e0d441454083810a020c0b240f9821603e435b4a7b881217ec4b346e38dc6324253cca7912ca36ec4978dbc94f336ec20b8dbc94ef2f5c2ec4a758ed21dbc23a8a738962074e53888848327083c0e98698832306440c980c4910b13f44f185008c0f259c34b869d09c9097612e88848937181c33484f903a2126a538c61109361852537c0fb066d29b64b186ed14ad29ae5d285eb174d29a64b383f107c1299e4b3840d13a7259c4e983de949f200c5274a65936a359237bc88f10c104ee09d86f68b9f173c222406380fa018a531c88f1339298637e876293230a8c4c882a494bf067c3b14a5d90120b42528ca5114b72b440558ad294672efc5e88a3287c710341f14a598892327252bc963100612dc2d24a5585c2294e04a82d093a7274c2c745ef8bda17bc1774a5195f60682527c45f0e7d292e19a813e8e571ca439584f8914f01dc52542bb85761fd445342af855e01dc36b4a4d883e2f9c5fe4a4b857e1b5a524c38f0639290e24382ab054201dc17d497f8c5625fa4ccc28b00a60a4a217c963096e290a20fca2b083d0e6e515872117ae0e6c5f5874d18021d7c217851908921de464e878119661e6c6628999130511165158444948f28ac217473794561cda522ca2b0735001e5158006873b28ac1ce4a4392c6242c28648a7914e0bea520c2a1053e0c2c11f8766947f356c4b284411aca1eac4c185791ae926e625b89b8947b0fac1f7818c947701fc0fe404f854a013c14d4a398812105c34b4a3788d2257251ac96712161e1434d47a58c522faa253c409094d1e8623a85b908ce209a112c2250f4a1e840ec471d87121c7417d45e1971e17845c84775994a1dd46534a3397d22ed42a649a38e3a268a518c9650d86288436649e59456356c4b2854117ce2ff420f8c85193232bc6618cd319ce33f418e84411aca1eac2a685cf088a17542ee86b5088e35446b08d770b9614e426488bd09e2195c2de85791ae116762cf89e50b39268e1c489a2945f12e427c45f58232221a2f9c5f30bea0bba2bdcca50af6329a290c5490a4128b603f82ff053528ae60586bb18110d761ae8b7d170928a64848610944f137c3f248878e2a221a50cc5f1121612dc29b86a70c21285e29a86f31423215c510885886bf07bc180408f811e0d7a504c85b141e217a0c6c18d031225c24f6c4ad08d9243e4b9864b121e18524eac14303c90db617f836c9373242c35985f313c1266666b8d7519d6359468089db1369262e5b4847f12ba2e645cd88c316f610da4bfc2530601182667e8cff0c12337c35a419b8dd2204a0c9c1930336121a397c96103ba26640f147218e5e1c845ee8bdf17aa26e45e4489b8b0e0f7a3c9c90910b11e464848222844313ec11084f88bff0bfc07685fe8897112c3c9443988961e4220fc41f08710f2e1e58b9c86bb0d745cf479392fe1e4a220c97f1aa910fe21f889b0882323a4b6c43f1915112621f8c88815f345422440ad815a02ba1bdc37b12c9255e0b689d489e7255c4b2426b84d61c0c27989fd0d9525ae40189ec80b305c402c491d83fe262a45cc723117123ce0a0896c8fbb23cc4b347db92d6259a389c6a71239179e20b87da870f1e3438943859ada35bc1c2838689770cc43ee417b82f6257a254c5e7095212ec2364201878a080432d47e98fd22582502c5ed0a52) (ReplayFast.packedGroup 6 0x35f46d3895d1186294423f8ae3177a270c0788c85102e2a9456f4b55977a194a22dc47108b51f764af8967078622f42fd83c112ca249c3ee4a1b9436295a5a9ccb30eed2c2631485ce946715cc31485ce917b257c45e85eb157122f64af83c116fa0f1c5848a5115be2fd44ae88c316d20d845c28ae317920d745e18bd50f4a2b9451980f112da002c390843f192232743a7820f1a1235f44b08aa5190e05e43bb8b5304ae12dc48b8961117a18ac054871296a736a412b84b7041e205c54f861d06b202a43894b0992be2c244b3895d12c22ae40ff809f03721eb2214cc7d0bae3214659877708512c264af83c112ca249c48b89611612257c0ff896096132d4c584810896a722f412b4b0981521c4a45ec6f30e4e200c4f5481799be31f440b89ed16121df240bcc7d13da1774545805719d61c3c45e465399222f2463e86528e731bcc39c427d8642205a0f0c63704fa18fa04fc9610376027c0f045dd9922175c2ee487d9922175c3af8c9d19661ddc3bc878110f909f610e827c96a3200c22f84ca969f2ef44e148198bf61a6a360c2ff012a0b4213ec6c104fa20641804aa597922a925a6c07b0dad10be401842e969702044c34b4986de10925a3c5eb0be20f7a43eca5b10f927ae4b28821124e2a9c4f58a9c967f257c1e0872704ce09a459f896106de2ae257fcaff16192d163538358945b08fc3838a2c934f0bfc4d346438972190a04dc09b14a52cfe40183c304ae2cfa5a1c1bb03721eb25a0c26715b21eb259fc5e3122e1bcc25b86a70f9a183c4bc8a9908ea20d439f850d08ca25fa212c09308492cf6452888b10c12cee4b68c9c967312dc3538252966f02442c349ef89de25cc452885c8c8327bc3204b35961a15b458547e389661f8c3db483b8f0220ea587c51914b62c3a4d3c40d134d2cce1b781eb03c92cc625b86a70c1d15062a08b02965f06d42314b2d836e118a375c6eb0e092cae2f1882d0c35169e13b82a08877259449285a6886710cc21d4aa98d5618424bac2270b5d14364b28aa912e912b6256850c9653270c0784b2788be0bba592c80308be26924ebc9d707c12ac62f686a7156110960f5812908492c8e0d084369643327458fccb314b52a3e03c86a88e1335446b08d770b9614e421987090875139e1b784e68cc310241ef45d595c22a3c3ba85d50cc2173a057c0af08952a965da862915491c2627885bd1ae235cc1c18d4b0e112c265458cea953f2594496870714612a366768d0095131d840e18826949701fc4c340438cd6010a4f6c5cd0bae2b824d1c4dd13d9251e6b689a31add108e22084231aca0e0c6ba87ab128d1cde0dc80111495023e0088013011d10fe39b843e948b291421f474d8e6e1d32264ca450e9910ce26484328eef2a243bb4a8b9512336252dca8919ad0f2e1e58a8c86bb0d745464a479806291a497cb9b1515181620b892f12c9126e302849a94832c244b349a99352290244dc89b12cd0afe15f896093cb27944b1495790462a7a388c7830e210f8e1f1896691e70ecc45686f30995168e0b9895684d709ac4b241bd8bd606f219fc333067d0cae19585a28bcb20942f24815902a258a0c9c0ab03250de61bc89648bef23cc4af41038bee20942a4853e81b714dc081405794b60e3a018c03101b6062c01e805681370b8404d4acf99a633b468086df159d2c7628287c10966221258dc20f084d2c661fe818c962f2fcc0784b1597ce042a378c4550f821bc41804b1390a21842316c62d0c4e0d62588c1a905dd2c3e3bc8ceb0f02340441dc9db1ab625946a585791075155e2ab8540961317cc51a4ad181c20cf245ec9db15a11bfe2e585bd11791bc637f86f10d8d26160b1898502c10d8e1b18a8a9317262c5454a8f99622a3a583c5370c2d2c166428aec960718a45f3400792be2df44618006957f2c340728b0a87db152436d43b582be1aac55f41f3876a0fb40f9442583fe07920f9c2e703e61092537c12714dd2c0637687690e7d2bfe5858ac581ce2b1257ec82d0c42187413e472f925e249c4e946538bae107a0b2c65302ca14dc42c41df92c2077c39781b901492be64b2888f0dfa1b2a2d1c1270b452bde10380cc95eb259c0d989d2932701fc103899292eb05dc0b7817512e92b1e6b287ab0af22b1a529c2ff14a52bce2208d64883302ac17f8418877f011c1df4af183ce079255fc6bb0c1d17962f28abe94d73294653877514d507460e884f895df08fc14d49f389f227cc27e4adf96d225744af8b7d11862b7a576cc9915c12bae17f8adc95d3031436b44299922175c2144ae59802291a38ecd6d0e3a35ba15fc5e30d4e1a6215dc2bf05752b8e5cc8a8a95c332bc54743a5840e0e9256fc4370aad00ce01a80330e711c363868cfc95bb01ec14d4a9990062a6256dc2330f6d2b3e4ed8cfd159d15962a188910a66191c2b24ad98cd6024256bc557177d2b56076829b048308fc1204ad38f66060a568c44b159f0c745154acd8aae1532565ccf319ea230415d465785fe02a420c44f18cae13c215dc7fb05752a962a685ce93cb241c552487d99d621f44f2441f99be2f543d28c01148e11245e88be70eaa32745fe8cb3083e2a246428777085332642144ac9977e270a152c00502f903c65fe841e809f0a9402780f0958f35d44a3c5cb128d2b160748970958701fc0214a3f80e6)))) (q (q (ReplayFast.packedGroup 6 0x1e2c3c486f3156618541778481149d0036006881505c2294a112c3c1065a0e8201ac8a30e2100365b4836106ba25744af88c316fa2e145718bc314a22b7c5df8bd70bb2002c39084290d222fcc572843f001a137426f8715015604b44858035044a200c3798d4b1afa282c393826104ae32441a485d70ebe253427188ad06ea1eb420b89df0f82216c17f807b0a6e261c168802505762acc4b742bb8d3618142d382bb0541105e4af872704c20dd43d682570156369c0968d0912ca35741e084170f0a18641ce82c90c7a01ec07886d700aa2b2420a82070b8217fa20bc96509ba137c38a869b082e12cc559897c89671c44367823f15d50dd626e84df0e2a0c4c4be896f12ae1b3c34d860512ca08fc3de833106e910a64af890b001a00d41128a0b08521f6c4ae895f04ae1bcc4018727069204b44b283c10966138c45683a106621eb41888b3908ea0c0452786e515660bba271c85910c209542dc44b392ca0f0437988030e4e095c1a4812d06660e844568b390b710aee15d84e28853282c214845f156625ba214c80313490e76648896d0851089640186f3096608943798a0b09ba137c38a839d156625ba1cec4b310061a6c3f187b70ff60bfc30289ab05421c9c03d86cf073a1eb2112c225044213f43c4878b08be142417783130c3218f617f87ad059601ec4c3461996ea125e133866a873b0c4c4be403590061bcc4858a0b11be23ac01a87e3096608943db867d0ff608d410f89a70c7900d647588df11d20034485895d12be04b45058939126e125c01a896511722acc4be403592ca200c4ae839d115a23cc550846500690e764b288b912ba04b430c896510061bcc1e183a10e4e095c134858706220d241ce461990061bcc12b872713d5125e37983c1065a1c9c12b83a1115a2164430825515310e7658e84f3006a216c3b48239149e0bba1a4c76f13d100d64b286f3163a13cc180824b10b500364af800d006a369a112c4b315b613f201ac95d075e04b419083a1167d00364ae895f025a0ebc5c489651216282c3938257001a08944758775156625f2006c00d04ae282c48587270069089626f8965044a211c426889104462a62112c96505ea1f6a01ac8030de62ce453a84b716261d02006c95f12ba04b41d78b8904ce242c5058939126e2af40068bf30d221a3c3408225108e09a453e839d12ca2084493854b02321c9c4ae83af12be04b41a48393171a125c17a80350f4e0d6a1cec3a108b5089612b895d025a0ebc5c4896504ce1c9c1348a7d124e042435c8475104e00d41ce8496801b25741d7895f025a095c63e8267001a112466f822512ba257c4618b6906c22df45c28ae30a822b7c57d81a0844b2e2413085d7192234246be8b6906c20d7400588c316fa2e145718bc30e4203c45228c850ebe05e464c877715c22a2c675877f0e1e276c2258a2b063a0894428870c844b1c9c4b288210de6089443185330c32200c3a047a7808e07fc1cc439d896e0e72386c4b70c21186623a8481096a1852112c6f3109a224430c8611090208943a08cf50f4e1c325c9c21b032d2af64ae812d075e2e244b2882104c21e144928707171a095c1d08727078618bc21d88470f821dbc41381c30ec500364ae895f16d20d841ae88c316fa2e145718bc3176a2ef45eb85d915ca291c5f989c314fa003400787ac81b3036455e4af780f22bda4c2c98512b903461e18767061602e60b580d0816f02dc05c815c971b0ccc190869a97170c0c17b818c8ad7200c2b546518ca2193a5c4c319170f0f041d04b8398fa17725c0c11903012dfe38c87170865233638187c6832b2e3c5c8895f119a06520d5c081019901864b385fb0355017602e806113192de6150830b0eb92dde1e2865f0741278621589e096eb0bfc16844239aba108c4b2473991561ce25b9c80308d213da290c4770a412dc62978b2a89cf07fc2734a07841e281a5b7c10312c92db626384a496d701dc0674b65841a00225b1c18d03012d8625a8b2a8ccf081c33346eb90461baa227c90b089d273640189cc942f245c50b4b5f8a9228122e2c4b70b89022608985f7011205fa50bc8ab142d19be4b385f1121619ba5aec80308d2132a5abc6ad16ad124e455852b1056124a4fdc9670bf627ea5abc97d0d2906560ca82fa93ff259c2f889fe8917081c24549e1864e25ca2f6c5ed13c1051e0a38b56940f04641cc468992862b8a31dc6bd0d1118e631c8a070c75227644e8d6c96b710144b84b598d4a17bc34a453d88ee1c12291c53d0a452d5e0a082e4944b205c55884508a832ed45de85408eeb20bc45c466f8cde2894252475392ce20842cc465599221d7c3a98ca5194e1dd464e877308921954592cbe7148d27f657d81a089c31b2c4fe84e0964311c43b1488788922c82214cc9d085114ee29d8527110d2a960b685331655229e45387b2917b07fc560442999be10a240bc4df1649183e35e863e85eb11344b742db85b60bd4168445b88b62cfa24dc5e315621a9c25b880312fa185424d860e81a305a406847dd88ca13ea22dc25712be0f041e387dd102e1f744af83c1078622f44b3878b12ca249c48585fb1042166434786750d221794317896f1146116c54e48178c522f245b4836106ba2ed45e08bd517d6002c3968c7d0e9a32442eb875f17e62b942248c9d19661ddc4b387851a12) (q (ReplayFast.packedGroup 6 0x11246428c9902f22b8452d8cd30efd00de4a486870ce602ac33f8691026e080404889630dca00dc4d88948806f137c26e8419017e20240ff872704ce09a41e9836f09ce12dc0f687c90926258c25b82ff06422a0c39789d307c21fac20289190c5e184454c85370b22028c08a802505da063417883b5007200da051c0a301a6265c040889a89271bcc249891706b20d2452b8b3d0c8a20b43f6890f1176143244dc11912891b9604889630d0e19cc48b86b90c5e1c9c1d988ad15310f4e196826704d20dbc3304091896625241008687015619fc346813710120b7416f82d909be13740ff872704ce09a4273836f03ce1f242f2897d0e061ba41a480910c0a101420483fb017a0ee437281190c7e0f4c36444b381560bfc16843d3911e20b2048c58f11360a040484201929204dc4cf8963017e0b7c16c82ff04ce09a427381e713ae0f4c1f583d5040212cc2c183a093af25244cf80ab04ce04dc13484e703ce0dbc17f8963017e0b6416f89d704d20b6416f82ad04ea2cdc1f38405017a160c1dc83a093af275c1fd80bd07b20ee420282d9026e160c1d049d787ce0a8403d8586933f0bcc49389490d2204dc4cf89491361267e26f8419017e099c134836f09ce267c0f6896f062618f45a0811500a20a1403749b196861092179c831105e25f2037c2ed00d601bc17943d18ee20f42075c0eb07a1265e172865f1501260e49386969293259c4108691124e16ea1bfc96506320dfa342c68f0d0a12921adc47106b520ee45c83008eff352c676877f085a20ea271ccd319da1dfc3c0879b09c6260a488c3c3140d0dae1b583988ee72b842ea87731949234623a87c11113150c4444805863a1f9628f8cfc8d3b15c43ef464392ce275c2c744a78c0a1024253854a8b57103403f820701da033c02682fa8afb2574290c7e10b2d124e401891111521abc34e439787820cb41d042eb895622120aec95f07822522082c8d10e81036e11f8707132102fe05582ff05a102f61fd8b5a81331c943f2408f88d21ab4281406586761eb403283390132241c1ee8a530122023c321406586760ce404c8321065a25941ee83d90f0a0984032830f0b0e02440148a170c320bfc05e4065867601943d640bd95aa0e5c1c880bd017e090c06f815d020a036a032c78507ba0cec19c809900ca0c844b784930de60cb44b283d9072e0e4417f82d112b20bac17a8b41097202f401480bf0b56037c4cb82a084df0c2c137849483bb1aec35381dc87970f2c5c7835d06c22da45b389b1172110d64af895d025e15f2176c963100a0bb2095c12b0a41105e21a8416811302244af4205840a2572511cb5712c119460bb8aa48a7b04e429e42e385c61942245c48b12bd030e061895e919b208c466470590461c12333c66712bd27ee596896693472cbc4b346618cc2259a217c42f12c51e1e3c18aba894b259c34b8a1f0949146e28d89668c83190431f41ab841e06aa3bac7890ee91cde3c389a2860b003c39b42c590120c1213cc2c519e501f603e82790d5127ae07687b2936f081c4db49df882610040c647db8a521f6a13cc279054126de03f836c8a4f149c50449b39042242440045b58c0a16d24d5cb6d12cd263e4b087e116b1256e1238b108e670b7c16c818c8e631ccc23a8731044123061e78446858b33d446082c492af17c4484869691ff24243e648ed8dea1cf2472c95d0a52253a29dc78f0f1a14ec24f48d193c61cf245cc4b10c55008e0c08023073113f635384fb09fa119425887c090b7216c4b3485f8a6a2424143485b93f6288c4ad48198be2242434d47ab92c20dbc052884a8f2317c429a86a50f2119564b389271031177629a890910bd142e44085e3032d138e6ba8d65136a276c216c51f1a010a0e48c8909136d068e369850109f612e4404828a830b083c0ff89610bf6109a07cc0a905fe0b44404865711a2239407c846911561cec3b784e30f9a12c442440f995f6068438d835d0016262c5e1872112ba04dc5b4826704d20dbc302828312c6142c6a580a905fe0b441708ae7002e147c66582610bae324432b8c7d1a12337c49389651aba0cb415583e703460a041398bb501222d044d38629177a151c07c8bc913862f443a68abf148e195421684490a32153464e8779021632cc3c08c8514b632646758ae11a020e3c4ed831d136a35943d5818516f611142ee86b5088e35f43844185826e0f043d981ff022600f40c2428391da02a417f82d104ce09a41b788e30c0a0cb41f38283102921661968b6e81af017c24180d705f51fee302892907bd1c1637487048fc708fc383829e882f105c07847db8d4a26523d3c5f1131d1e4e4af812d07820aac2df81c792be1ecc17d810f1319057e08b8207038d043629a879280bb01740b040c3830e0432060c0c10186057a086c10d03011c46484871511fd171e2f886a50b8d1c0611f87010535023e03d808e82cb00cc0b2470d92c21a8435e8698878f088c12e8300866b257c1e380450ccd03e6204833501f2290a01fc053007e0a82026c055009a0a82372c95f02522d8a2ecc96313660a322a3cbbd17ae1e9200bc01b002e01dc24382a089c71acc55a44b38402151a21ec4b710061eda214c12b0a75105e528871b170a2b8c5df843d16050dd62e58b7e857711a445585a0801b00344858a0b127224dc3938257096e) (ReplayFast.packedGroup 6 0x2a0617f80d28b5b1acc2d646d58f821f2425342a385461b5404086050c6d1afe48c86be93072a044b2491392261ae23aac7bb06ed07d60fa8af08acf246448483e083c7078c4c1437d92ca13bc2b3404f809e0df23a7c74f0eaa1b8c64e4ab38812290a523cbb50a8d03c657d81a1131603c456f443794a210da327c6a7096e245c328455d81760cf2171c76d0ed60b8c2ae864e907b16d435c46658c8e16cc41e454184ce09a42a0439b8cca0e6a4d8c6b9111f11d441eca1311e919ce377888f1361180e1a4876f08ca20f227ec50509f915061b78b170f76180a1b6cb8515c506ce5728a470ce62fca078cbb50a8203c41b681b317e51aae362888086f7008c1bd81808a971aac48b8b3084b7093412d854a83c717ac2fd81e294770bfc51d4aaf92ce1eec22945d58b9a1752552cbd517d50f964b3840907c91ebe64885d715d917563d785d48a6314c423a45ef824a1a9c2f784ab0a661842372c5e10dc9267e63e8449133d041e08381828a0712dc2814a4f949e257a54bc5f116891abe35789370821267e6a58c910bae32743af899e86d7249c2dd436586ca0daa540c7c109c129ee53d8a388a2b14544b34a6b8c0a103434b4a578d5a17bc29a84ab0c21293e089818102a61ada19bc111066e054c0c04a2588a6259a50fc91907c123e635388f8853b0a7408245978b2e2572500c1cf0ecd27f64b2882115f1278635380388793257c022895f02260f241cc495392ba11a42ca424b92ca22440b9816d124a2084279843b049616444a949dd8be2185a4ebcb6702b22da24e9c6ef0601270e02383c3073126c643089f710b9168629a85a0935b22b4400499f99662c3a4a7cb390b71252615889e091f312c444248e587860e8244dc95d0fc2224e4558535129d0a964e485db054a0652432c4ab09f10b1e1f8840d07cd0a264b183f5058e0a2242bc95d0ade23922cbc4690b2d210e45588568847276c18e844b0845094612882590c35040608082fa907b283c39d45c38a6a15f2065c5f70b86031c06586d68f5f1b8c570477399322b843b98ca68f4f27f456f478786320e823bfca010b2911be204846e8a2b102428a421d8c7e087431b472f8e5e258432b872713991cbe2f889dc8e3f118439c471192ca24b438386cc8dcb176c54b81948d0f0dbc1f344e189c22592339c1b30c072ed45a7455f8abe000c13c45c9921612dc30a4591915a0f0c1d042018402259a013c715004d15d62c183a08967207423a4493915a15d2203c83910790bc625882f087a3005c4af436d979218a42e442f388120aaa178c3590902244c454841085db259c1b784bc842f01ec1b642018e2a2424252410d80ce01c43544037969209a200bc037002e205201bc10d002e258c01b896509be2ac44b783d2821b005c4b189670f122ac44be40d1915a0892051c8ab0219005e00b80a280a700143d94017806e25940bc80ab05fe0b44404872704ae09a413380d1006e25943438673026e08040e6803911fe242423a805309be25f424f86e90336005c15581050c061cfc3d988ad09d60ed2100c4df042e1c540ff803712ca1a4409b84e70b76287c00b879282f30f4c4b340538626014c1aa40d1842e00dc4b286910c0a10244b384df0e2a16ea051c0a301a103e6184865a81a300dc4b283d312cd0336507873e8147137426f80a30d0e1a4438a89090e2226b439380f881471a4426f84dd0e2a009a03cc3af1711014e25c8b40806f02ac01b8949036604dc33986870e4e095c05187ad00f205e40fd81e503ce07b402983af064223e41764053929202ac01b81b309ba137c3e481370ce61a1c393825701461eb403c81790d5212e40fd81e503da1a340668393040203341c8839312920cb43398137006e02ac0d987af0d0e1c9c12b80a30f5a01e435484b906b2137426f87c9119a1ba402988090965014e1a4819b00a606cc09b81fb03ca079c0f68919122e24244fb858f12c6181420383fd02161ba44b8818d01a2210c2a58b8080a7094c30881fd08d60bc4033805312c628944d342f18d561ecc002882c840325f455889cf0a5a0d544b1811907e6163c100818085db0e84135c3b9078a25c2100c407163107f62a8856282f30bdc168811503f9042e17b82d905a1034642e810511260f42066c673129204dc01b80ab03661a1c393825704c2028c3d680790d5212e41ac84dd09be1f2414182530c2214dc29a852d12fa033440484b2819b1c0c37483490c9211d440083010c0622b4002816107421ecc02880d08147137426f8313067603dc195897d0a6e1ba43e482830446168c308847509d613b439f4039896225e201bc949006e06ec0dc87ac806f00dc49686870cfe02ac4a4813703fe1fac40e84df09ba00e41d783210e4e098412b870708ea028c1798a69072e0e844b183c310061d8c3b380470616033404089450a92219417786fb04d60d22051c037125a252409b84df09ba00e43838321075e028c2a48090814700dc49687270d220bbc3c38963097a127c3d34091872e0e841e186c2807300dc49686870cfe252409b87eb103a2ed457d81a10d1a137c26e85e505de1f24684862917921c6c1ae8bc117aa2fac38f872d0e4e098412b8c9118fa29ac23a8aaf0e0a1ba43a6810512c6332c3c68d7d0ebe22b44558da90a320e5c4c58bbd15be270c2a68a470216))) (q (q (ReplayFast.packedGroup 6 0x209c2c8812d12ba200c44b86e7140a0bba06bc7d50ece11c40e1870310f6209c17788ad171204b4502895c810f25844af847508f2011c17f88bc80bf0c0437686c708aa1fd417f8b4c8083258c0388319008217ac2f48a68808302240388475010e0224393826108ea257c23c80470082028417f8af6808301c418c872704c2095c4af804102860d9402f404184c21c9c12b80890082017c4af812d12ba03fc50a887708ea0a7c307852108f2011c06b83110e4e0bfc560820f0c6e1f5c29f87c705dd035e188807b05fe047436b408792be25840a180111382258c18c83c10e4e098423c804703fe2ae4248802d005e021c2a2888301ea0b2418184d10742015446d82c301ad047623a811d12ba070c29f82ef0dd222ac39e411d81da0c0207fc31108ea183c3b3870310f614fc177405f80e2257c07f872704c211d423c805f0602070c044831100e2183c08e83110632095c39385910e7a2d7c37482ee823b1d9c381887b0a7e0bba07fc95d075e2e2202fc08900e20c64393826104ae11d4307816f0faa21dc2c8862512ba041418886e1140a0bba020c08900e21c9c130895f08ea11e423883010faa03fc130872708f200140d3895f008e01040a2820f0142017c1648ac080bf0bfc16840418142067c0d481a712c60c644af83c1008e095c39388e50b2218941d383ab0e761cf440486f50d4a1634218820f05a2153c020805f05ee0c0c0cc82fb12e2019c14440ff92ba04b4312408980e20c64393826104ae11d44af8479008e099c3d681470bee083c04481a708e206a40cf87d503fe16444b08625104e25744b181c10d4a10c2044c72704c2095c4af8267028e01c418c84750c1e148407f8a1511ca1644312895d011217ac08e89630bd229a2044c07101fe1c9c12b895f04ce051c18c859108ea022408241c18bd617ec534411d8bd611d445787a10602283436387950df217cc330408980e203fc4af8267028e18944ae846904ae1c9c130895f04ce051c038831901fe164423a873b1012209c4b186f511ca0eac1e08479008e1eb4089817f023a21dc04485f706260a7c0e082150dd20bba0e0c9630756083c31b81c1041212ec062834d0525085604084c105fe06fe1068ae881ff1c9c130825708ea11e402387ad0bee083c4af83c1062601c414f87d50ece23dc0e1870310f6258417786670bf218dc10980ff109e214c39e40ff8e4e098423a8479008e17dc47b89610ece21ec3838703047e01c414f80ff042901c6393826104ae11d414f895f0782183c2908479008e099c134807105461c9c130825708ea183c2908071141211e41188471033e0c043ea829b0dde1bf4363879f12c60ac40df42318e4e098423a84790a42183c038823085471eb44fc81470626044c2fb817f041e0d9415180470bee083c4af83c1022605fc18988770b2216a41d1885d12c60c0437481c3039623dc17789610cce17e431b808109820bfc36b87b512ba1a942ca42a38faa1d9c47b81c3039608fc381870710f6258417786670fb20bfc4b185f905461ed44ae88ab0efe166a1b2c47508f211c40cf87d50b22212214fc87510f21d9a14dc0cd09ad08c618882571412257c02384750e4e08c400181c305fe22f44b087d912c606fc243801912ba22ac23981030db908c6504895f06020e8c45688ab12ba149c4848966837f246408d802d037b2424321411b851e0a3440486f50e7d03b637786c70fea0ac44b140718e4e09844af83c108ea183c2908479008e099c29b89f700e208fc3ab87030e0e21e443d87d508e20bfc10a87ad0cd60c44575807b1582261c36b886906ce103c1ff81f902360a6c4ae407193ee14dc393826112be0f0423a860f0a4211e402382670ece21dc43a807108e203b40de831110d22574188895f0e4e04b4382852d05dd06f63d68147062612ec33385f70e0a17ac107884105dd03b6238800310ea21dc4af83c1008e0bfc0de8311014201ec56088bd130e1b5c0fc820d12c2046c02a80ed0206219a076c95d025a071c07682b906ce15d20dec2ff038614dc4af83c1008e095c13382690e4e1eb44fc8147022612ec33385f70b2205fc2f5820f104e18dc4b180810dae1ed429a895c80e30984393847513ee257c1e0860f0a4211e40238269060200143778a630d8e1bdc4ae88ad025a0e841b4836709b627e43d989310602001437789f70e4e098423a860f14c625744af812d08f2011c1e086f7115a0e8426d87b304d227e41b3836905620a7c378826912be0f0412b872704c2183c37786f7115a298c4ae812d074227e40028479008e136c3d9806706620d94293896704ce0e1c0388311033e14b417740718e7e2024148822d046206fc245866b03fe01c40de86a89263258c37887f5053d0a6e2c1812d07410856393826105fe11d423c87d508e2257c1e0860f008e0c4c25d86670bee0bbc2f5820f11ee18dc4b08081042a146c204829a90d314ac43347058e0a09941c3886101a2259a433c99d0dbb1ba4177429f80e60a7a307c86f10d61d9a293c12d072d148643488670ecd12660a68135025a1efc4ae89f1115611a4290445985c6183c24c42c19122149a00ecd4b1a9e1b7200dc2c305820632009c01300222b6200cc12d003a006c00c83c1038d0d6e22c835a89ff24c427f4ab58a5a1f622bec95d0262049445584610af9) (ReplayFast.packedGroup 6 0x27c4758a1d11de29ec4b288ad1542126a035c727025a025416d86c105ce063403581f1048101ae3798803018222b40b2404d809a0e8c1da806b07ba117c401812d11e60e843f7845a80d725bc1d181691562027a026c1690746027c1da804d062625bc401845f11e60cec09682ff0742205c04a86c1017602e4060404d8c3205a43c283a304c20bfc13382cb0f5a18f45a0804d00f602cc14285ff00322b54121806d00d5027e4b0809f157206e43d641698886083c47888eb084e110c10783b5074623c44758a1d12be04b40b483dd100611ec29b823b12de06b40d2869911e61aec54883a088f72cc44b0416982d2110c4b08a1d166105a6221895f041e0ed41d188f111d61e1429b823b12de0c3c0d681a50d321aec0b4880311e505a609682ff02c605a41d083d90676161c5a0807b007e27aa221c1ff12bd0f5625b8994876b26e44b7872704ae1184401873887470e8c4dc895c853f23ec14f43a5815615821d1c95d11e223ac3c58789074625743c588a30cae27321d1c9610fc2288a1c4c47b16110da62ce895c86bf2dcc2a8835e86cf0f0c1e0848e86ab0d54276888e86a7093c21d434d83862a4a19fc3c30412257a004c20d080a0022161c2df05a10a8e4e48abf0bbe05f2139c80905a108e620c80bf0e4e20241a6872705fe09cc4b184df12fa0a8c206807f04720b0c15042a3854625f44af827312c602fc404872704c2106426f8ae70a3e332c5e4819b119a257424f88d907a204b466f8bf3067d0d364f885fb06aa00e447f84eb068311d4066888e867f1ba41a489f10bf61f3401c833f09d6158a19fcc7d14a2066c4c5871b06ba2f0c5ea87a515ca1124005872109921ba41a48b6915f634244f885fb176a25e43e68a290c522ef42b1888f09d221440688d7d161a352c4a5887c85ef22b41d78a3709950bd623a88968587127c46642a384e6258c055829a853f09ac46d83a085370bfc4ac429183f2083446d427389ba137c139428f8dbe1822144c671001909ce3ba8ab105dd04ee09d8996848b0b84529424184d615d211fc045074908e605580bf04ea09cc13487ef166e0f9a118c917156d08be4b387851252146a116c14d093e14f2110ccdf071d08261d7812d0741076e55689668383332c4b186df0fc9069e484882113660c0450785a2833f28043ae417f8eba1d9c02385b30732083c320415188d2088208ecd6d1ade22841c486e512ba230c4af40ff8ede2a2207ac3c10f0d013603b804d130d012e0258150810f257c0c6812d13190056397896680230054007801112ce161c5574073865a0f9a033c9670f1e216a02fc8030691014e07f805f00220984020872704ae257c23a84791042019c47188d900a6258c379811d034e07040e1896f112e1d043e084f312ba22b411c812d11ca0c84504406781fe017c1308a1507860104393825712be11d423c804703b608240338727119a0c440cf81c305de1f042264067924e019c2fd872704ae098423c829b10122334188847105de040c050895d025a0774117801280cf0c04038884909e600141cf895d115a0464158812d11ca08b40bf405391e223ac4af82570e4e014c096895d00ce14ac24c4067862211d4033819f03860bbc18086e101e9019e455847500e21cf423886dc80a7257c46c805304ae11d4393806711b2238c4108a150786257c023825708ea1c9c0cf81c306021f042798005073e1bbc22682f502320ac424f808702fe03d4430895d0b221ecc1ec83d500e60a84164828e80cf0a6c40480a105fe0b42029c8b51176095c39384b900ce171c4ae8a97025a257423a86450c9620cc14d888f038611ac456830100a60ed2117c3d707ba0a2c2c888ec83bb12e401681dd06a908b61ea87b300ce046a10ac59110c108263938257119a0c4423a811d033e070c17787c10899076e3938257119a0c4423a8963023a067c0e182ef0f82113208ec803053503fe02f8261116a22ec393825708ea11e44b3882103b6017c13080410e4e11d423c811d01fd076e4b189070eea08244b382570eea1bcc1888011142a22d445d84750e4e069c17784c703821d0439f81c306020e7c3f687f30f2e22a40ed89728413146c439891b0412259c48388210622067c17784c71356110c006866d139d082614d88270b6e22ac33786a10019076e35083528383202430c41a784ae1c9c0cf829b101218620ccc9251031047612b82610e4e11e40e1829b1012028417f82d081ff259c4108a15116a22ec12b84750e4e0c041cf86ef01fe241c3ba87990fda1fcc3d185b9112e2c04454819f12e626ac351800c81ff095c1308475142a0c041cf82b10dde00143e0801112ce20841e1895f008e099c39380f512ba04b4493844d09e604640bf87b300ce03fc08e89670e4e08bc122822d04820a34148891910120b2432a873f033e127c51f411d86820cfc2c8810481ff0ebc4728347068a0a3207ac8ab0209017e130872708ea11e402f40d793b6022666f844b149228aa043c96304ae11d450a8301073e0ac4393832107e223942c8835111ea202414940719156212202fc95f002225844e08143008e23dc0ed802f05fe220a020c72704c20224043804101120c44038872704c2095c23a860f12be11e406b804101120c4403883190e4e098412b84750c1e14844af847910ee285402f84710386)) (q (ReplayFast.packedGroup 6 0x1d643a38105115603444ae82f1153903f615b82e312be050419d825703e209b413280fd0e061d8c2c8810481fb1c0c41789270e8a23440a0833b11e209b413288d9060a249c417800101520b140cd895d03be03f2182c96100020bc43c8895c85e305040ef40fd8f8203f418242b785c6257c0a0833b04ae07c413682650e061dbc178876f02820cec478826d04ca2364475882f0e06070c39e873f115622a406882c5056e257429f80a901562234423884512c2271c15f89ee85e31d8c2c88104857f1b1415f42e392be050419d825703e209b4132870305c61dbc0cf87650b221512171c95f04ae07c4478826d04ca2364475882f0e060df4023875d08f222ec171833b028222ec10a888d05e21f02171c95d0336201c17185ac86fb0bfc4af81410676095c0f888f104da099446c88eb124e20bc38180010a6215340a0826d04ca249c41787031156066c08288090ffe201c3b682d1015202ac4b087e9138e247436285f709de0df448886c88a9b077c4ae454583861cf20efc8b90d761a9c0ef453f842a1382298c7c10a7e164410a8863020a14c44ae453f91121f5210ac33f04290c160dc83050d6e046427943d9890e24ca178c6b105e100a61968965067600041ec83dd168219ac17f87ad00520b44150877504ea258a209c3f10d0d0a3e14781c0837b24640de40f9882603e21c3c6e9070d14f60a4895e8a57200c4f244f59ada227c6b7405799be015a23fcb53095a11fa272cb23159912fe58f8499095b1b8c64c441b959a2b8458a88c681bf11ac06f438d92c61e2c25641c983920e3420d445992ce103457a445792ba22ac2cb43db917a2c6c56041a1834224bc5be843687a718a452643158d262aa215cc9191212163a15ac31d0abe33f2159cae31286046a10fc441158d087621584e50d2d084e10384f4840b2ed43148b548323241c026899a831b1ecc15982b90319047e4af8191131903fe26087c881832084060817912c1030613382691042259c102808110460ccc07f84090da2257c1e082ff00120c1c36b811f018220844b380ff040a0204134833304ce19842f582ff0dae257c204830707820c44109814706ee0ad44af826910420ccc13380ff155e259c20486d1123219842f5820510e221b41ed83151196087410f83d312b90f6e12b86f310420ccc4b384090da2246439380d1044a0d3c44a847510061d0215ac98d12ba1ed44b140c18f920304096852707620ad21e9c20f0f25087e25a821f100608c20bfc47514be05fa07fc95f1046081426087c9018204b4410896701fe17ac102895f07a612fc130886f0e4e21ac26087c904ae21c443680d10d4e117c0bf87cd0fd6244c48688390d8a0f6a060c95d115603021edc459020905fe23a83da81ff08144af83d3097e0984437872710d620844b384c10f920f0412b8871104a208c19983df0c860dc448c817f12be14f412b86f31042259c3218919040a12fc130872710d62884068822501fe0d3c44a86fa82ff258c2f1817f025a226a0bfc0d102fe0c2c52a897d0d4e1f3422f8a7507b72c8442443d384ce09a4410833307b50dde36889190a6a26ba102c82112ce0ccc1338269040a1eec1bb420590e20f4c4b0886d0c720ccc2958205074222b413382570e4e21bc43589450c92191c22b80410cd60b14447420584ae09a4133872707a62584410887110da0ccc1ed863912be1924323812d028e0524020895d01420b1445586a5040a23d229ec25704ce1c9c096814712ba0c44401871f0f910f4e41083d312cd118621b8acc860f044c1b98add05c90ad64af898d010e0acc15a87b2818311840604045808a0c1a22bc20f12be17dc0a08457008e16cc3b1418192be0604241810f007a121a295c3c112bd148645187c689d725a4114805105f513a65e88b24806b00d417744db952a258a08dc11b125e2df459144c792c61bcc48b8a1b10290d7e0598ae482cb0e94214872101660592099c25906bd032e09980ca826b04d436a41e383c6259a24dc6490cc9126665a8a5a891f32d4545447f996a1dda23dccb31515114e4b6874e889325b464f444388921d3a1e5c3cb1785002e1e5800a86bb0d745e0442986ba2f0a1d2c35d00150cde4a5854c83bb252c5df41a194a211fa0b8ca510e35046e0d0847e80b30cdc4af402b80560772025c5d90235012605483a4803f05c400f8059009601221edc75512cd0ed62068a2c824b049452b43a38bfa10a20d2c1a512c101ae2c3806a80130c2400442f7875a0bda1b5c6010fb508c61188962858320941604285827217ba137c45312cd080e4ab896681f3080c07c42439032259a116c1310459006600c895e84830f0c13741f18e4623320d6c7830dd5069626f89a08183257435285c280db2df41e5836300da2fcc5228ae50f4e03020b5c2ff132505a63c789c482cf25bc32a416595ca2912095c1a10e3503065e18bbf14ed02ce5e486291549027e2f181350ade14a4095406d80162f0c390406b92ce0ccc4fc836b12c901364af83a3076a013420283fb07b205a404f88eb143a23bc53d89650472200c1ed812d04ce09a4035806d075e082450c80c105fe059c0b580b28183058423589a480db1e241d183b5009a10141fd83d902d2027c4758a1d11de29ec471806b025a01b447289fd093502ce560813a80db1e241d1804d02d2) (ReplayFast.packedGroup 6 0x39c2bc8d4b1ab62df40058afb02562e1415983cb0e4231f44618b6916462b5c53b874d1afa3424353833d117e0a5413082d11792324440480b10c522f442eb875f06fa2c9452c8b53022a332c58f81231b52138c5da841a8247083c45f81ab12ca0f9449388210306121457e81190c7104564ae812d0d4e12dc3348a870c9e14242dc8301115a00143d9854a81cf25740968047041e0bfc56086a70f5a0c4c05e80a9012a0b2c34a81a9086a15fc10883bf0006071423286d30a02258c25c892312d21ed408340bd92ba011c10782ff158204b43d680fb064208241dc83c5075e10f44b286a7067a0b4405b8809022a0df40b1820f067a0454404895d025a0ebc05b832105fe1a9c25b8669150e11f4073816102460fa405e83e50da1058e4b182c302c61ccc1f28a8282c7257407d8321075e04b40c1816300b60236046829e82a325744618afb16fa04ac5c282b316d22c8c56b820f05fe2b04055867f0cee22fc5f985d70392257409682ff0d4e0ebc07a82690f5a01ac189833f12fa1ba44b2831312fa1c0c26e84df015609cc1a481508393352c5be800b07961c8463e8a770e9a2b945948453190a112423f86291afa342421e826112ca356c64882b50af217943298c9912fa06b4570847b09c505464b287c90072260a024c047041e0bfc56087ad0bee259414c82ff04ae011c1078ac10f5a0c4c0e485f712ca285c4b1821f14aa332c2bc8d4b1ab609842eb8c9118fa2df40058afb02562e1415983cb0e4235f468486c502a202a45f984c90ebe146419388ab0d4e00a44848821009210442ee8505033d0c9e6d48011176a02cc5de8ae516520a5a0a8c2ff14aa22ac23486a705a220240a8837d10260d0426b84cd130620e435c429992ce249c101429794b2321458f8c9915c2138a10fc0ab12fa09cc0cd41c9808e0c9c0238afb16fa04ac5c282b304ae098410782ff15821eb4134865f0392175c2fb846918fa002c1e587211afa34243538629043e011c10782ff15821eb412b8261039217dc4b284690d4e00a40258095009212ac0cf81c50aa1087e6d48a8300222ed45e480b3177a1d345e88b2507320254165881112c6147c292821f05320a5c0678923110a11740e2850900e10c9e10782ff15821eb42fb896512ce249c101427f88d20bfc10786a7008e0cf445f81ab05a2202435e86c5124e13ec0a8837d09420d0c289842b00a611d418088b1112e156c2b686ab04fe0c9a1ccc14105fe1a9c19e82d1101202c408a89a509f6258c07382c3097a09ac02d83988aa314d448488ab0ca221240ba8b2a858f1fbc163404b924e1b1435e846905fe083c3538047067a22fc0d582d10686202405889a509f613e40a8837d00a612844b18513097211d418088b107e21aac025855b1291072617f80ab062625f4139819a81cb248c28040c592c6039c0728ac5018a10040e483f509d509c63cd82708a9b1e2c337454588ee1662271c9631996138a22bc45712b914fe3538bb500722ef42bd8b29160914c624c84e08a070ccc14144d18c6a18c451844cf92ca18d431883b5146112664b2804707861d5c45a8a07123e1b22237c32d0ba5115e29a8456889f10243c9443d8bee1eb2217c1c5038605321f2c20f052a22fc19e81ab0f660014493834306020f5628488f8843f337c6658c7d088614643bc8d5b12ca324452c8b1f19d634044ed844b043e0c741108ae11932321452680a917e50f360c3818b13ea290a058c0b10ab90df60e287dc86eb259c204832d0da10d2e2998a08861b070c280420392ce208410142f185e22592182c3bf079a1602171c18703160b8c2d542f9861a06a41df42f18c4220b437e8a3085d704b426742e386120be451e42c982da05cc15bc177034d0ad66d482391b4d01d608c8ad280ab01d44d3805515010ac63918386832320840c8875285170ad46a7427193760dd2136c29313120a3425c88090d4e13e210acc7d0b9a27b424c84e283bf113c4b14027804e259a0cfc6a705d5053635385028263246448483e48077142425884f6805f04c4014896512be095c23782150052259423785eb12be0f0412b832d04da077c0dd802f005a00ec14589610d4e1bd44b18965065a0f041c084090e46067c07e82b110120b24138889706921c0436b87690f1a1b3c46b814d10750ac64b480bf028a083c10b419f8dea258c0cf827105fe0b42145c20912b9077e00081de84db00a44b2800104ae11bc134836f12c209b44af83af0a4d09b64ae826d12ba1c8c404819a84db0a2c25c85c6842b1b9c4b284090e460cb4000880305ee085402f8803009a17ac0dd802f12c21a9c485842f096e10f431785c904a60ac42dc85b3113211544d4895d025a164210ac147072d077e4b2895f07820cb40a387ad02260e5c1a58378833f134440489d8829b259419683c10412257429786a50c8e2772098c1310272053448c83f10aaa136a07ec8ad171103de2f883d4801f003c3dd80f680a705442ac402984ae07c413682650e06000407e802902da055c33581df0f5a014c0cf402981fa00a20efc2c5069100a612b81f1029a04c424f88f104da099446c88eb12be20bc38180010cd60bfc168802904d220243d5819b047225743df87cd03be1f04447821501a2138207ec25703e223c4136826511b2249c4af882f0002050417182b701fa))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac0824163838a1a9c04a866b06fa067c1898735045a0bba0aac5af060105463538937120a10420a6c7ff0ed61cea0a3c80905c2014a0a0c9630f0a077a091c6cb049e1b0a083c40306062d9204ecc850139039e56b82a503b9033e0e2830c817b072c0e18594815f18342cf409d889212fa03ac85705dd018e19082c680b7027403181af0f59002e0058726809711a4432898e809317dc133866a804b099c0a3400b84ae011c10782ff1582342435380490cfa19e416b868117e600944b38da7126e033c461812d0096033c09688c3004a369c4b3825718fa2df40058afb02562e1415983cb0e4201243408bf3099219f4023820f05fe2b046be8d090d4e0ebc1338261016232442eb875f00ea2da40068b2312c6332c56b851f0a3229dc52a8ae515ce296458f877b017a029c335865f16ee03ec02d820907720b2c0728b0b0426105c5e48c85146615cc3b98b8319a607045678ced085a02ba05ec6a7009200944b38075001a033c17f896314aa011c1078ac1016219f405e404b80962da400689631996295407389650af2356c63e8b7d00162bec0958b8505660f2c39084c916462b5c53b8ae508862b9c6a582ff1afa048c189810702da05bc0e2847102fa067c20b82ef04c20e1c1ce410792ca20842bc8d5b18fa2df40058afb02562e1415983cb0e4213245918ad714ee2b94221851915ce147c6a58d7d020e25944108d7d041e011c1098111066a0f544e1899f0f8210ec66f4123808e083c17f8ac10f59041e5e48b290d7a249c6428449042a28cc5868b0b0a2614141ea84991539039e2fb87ac8097242417f820f0d4e011c02585351156258c15d81cb031e29542a78965136625d447c40e581ce258a03ac2570092033c0968047041e0bfc56080b112ca099c01289670cfa1a9c234804b00ea258c05380950cd6197c02d833f0596249c07288210aa212c454e40e58006071424380e4818b258c1d782ff042604440bd81550f6a184c49180c51109033e02486790d4e115a058c5f70f5901d617f8047041e012c4b18a55158209fc3d685f712c9012e23488031022053404a8ad0804b095c63e8b7d00162bec0958b8505660f2c39080490d022fcc2648047041e0bfc5608d7d1a12012c4ae8b6911862c8c21e8ad712ca356c53b8ae5088600946a585790162332c28c85d7019e012447588e911aa24dc33c8025008e083c17f8ac100962574096843d12ca095c05889630bca1af463e8b7d00162bec0958b8505660f2c390868117e613244618b6916462b5c53b8ae50886332c28c851f00ea2b9c2bc8d4b1ab60b5c33e8d7d1a12175c05e80a70b0e041c4b281f1008e083c03a82ff0c66084c267881b07aa1d643ad87cd06ca0bba083cbc91652321422484bf0ef61e043cd8261192232645708cd319da10b44ed89b51aca35d42e58539086613c42de8d711ac2353c18e8221051e1c1c1258b8314662c34585817d0a2606aa067cda9019e029c2c382611922296458f84e315c232646428b2901e209ba067cccb05fe35f468488bf04c22ca46488296817b04b417f86a7008e0b44091880906f902c6023820f009201d40128d4b05fe2b04025895d087a25944618afb16fa04ac5c282b316d22c8c56b825718fa002c1e587210d022fcc26482d70cf219f46be8d090d4e0034401842f0de636a431485e50c9e19a440b83bf042224f449d82cf020a02c44b5845112ca15e46ad87430e961d242688652816308cc0ec40758162294a012c25718fa2df40058afb02562e1415983cb0e4201243408bf30992012c4ae88c316d22c8c56b8a7715ca110c023820f05fe2b04096843d05ae19f46be8d09064202f41d7826704fa082404a866b19220b2c1e18ae7065603ec2eb8a5917922ca45a98c8519322b8423d80250d4e0034401842f102e0efc108893d1276245416788b9129d00964b18ccb0a3e0fc4669877b045233b421689db0896016c01280cf032a01dc5c187b305f62b3c0c180031b521ef44748afd00e9009601284ea80b7061c083404b84ae31f45be800b15f604ac5c282b307961c84024868117e6132433c8047041e0bfc5608d7d1a121a9c1758257009219e433e8047041e0bfc560804b012a20444b183f10282016c023820f05fe2b0402482570cfa012c04a881112c605444b2809f11d6237c47488d507e20c84130802903920cfc16582c70452058c177847115fa01d406783d51539072602486a70cf2115a02dc4bd0392099c33582cb00b608a40bd818b030e0a62175c535139a22ac22b82bb12c6332c09681cb031e147c21e848303060bac4b283c302322a7c17884cf19be02cc572899f1b5223542d789b285331ecc2758b6a83931a9c22b414182821eb203ac08100ee01d431c41ab92ca156c298419595f62c2c0678a3300ee06520b1c4ab1036187c1ab41518bee1eb2025c32108d2011c10782ff15821eb42fb896500962a0c1cc4049841e011c024896702a22594493820282a30bfc56085f70f59039e012848709d6248c1fa83f7158a2212024c04704ae01240a8895d025a083c17f8ac10d4e10f44b280e70152025434a81a90f5a0c4c21a86bd0d8a15fc10883bf038a0df40cf88070ffe0bbc3e484ef09321c0c27041158352200c21783bf042215fc21a83130f59039e023820f0092257409682ff158210f44b2825702a2) (q (ReplayFast.packedGroup 6 0x259c2f8800b04c2324435385d712c6147c665816f015220fc5f981a902ca2b946848b7d0ebe2c8c28c8ad716522cec58f877b12ce25944938c911afa369c665826704ae19ac63e8313190a32645708cd31042090c676849f1a02035a0b7c00b12ca02f40c380c501ca02344b385f111ce0bfc3538963008e0b4436c872710120df4067843103fe220c0b1c295010205ea067c965124e06a41df82110afe10d412384f2818b02344b3800b0be21a9c023896512c602f407280cf018a20fc2c581a911ce061c23a809f08d2095c393810510921ba40e2819f05dd03162f888e708d20bfc35380c50b160b4436c8727028d0396046896712ca02f42f8800b11ce033c0c3827d04ad033e17f8a5512c5031617f86a70be21a7c2188939126e095c441851705a21c9c0408809032e13ec250864b0ad902f61308c9115f604ac1d282ff0d4e002c04689670be2258c0a28d7d0bae369c6ad8965008e06ac4c98213040e02a441f8ae707aa2fcc0d48d0916fa2e1415984290e4202f44618663018a352c13785791212208423a80e516d22c8c56b8a7715ca10fc3af814f02de000c232837d019e05f42438809082e24cc393825704ce0e7437a81630e7902f6353808d12ce17c402382ff12ba264c234821307aa095c3938909115614d42d680bd039d053e0d483bf0f820844504857f0a5a10d2072c90903521a9c2b785850b16053c15d8934818b081c33182ff0356029c050821313260ebc133865f07422ddc33582cb077203ec06280e4839f134c038419588d2164c2a987e0811b011c04680ab052e2f2457d812b074a18a439685e312c60bfc3938d0912ca08e415a84dd09be175c28f8ccb1ab6002c353841904e60a6c63e8579051e1f240e0826104d232446be819512ca178c35383210a4a18144f087eb04fe2a720cacd4b032a0a645da858706ba22f40598bf30e9a2b943af899f14b2146466f8b1f042a138c09a83630a7d06566a5896309be259417f8d7d04c2324426e87c90af202ac20c8c7d053609cc5e48afb02560e94314872d0bc61c9c68482b50bae332c6ad86050fd604d44ae8b6907a2046c5f98429099202cc3af8ae50a32296458f853f09c504d62f186a708d22d7c177856303fa00ec5a58196811b1a9c4b285790496178c2eb89631996356c0058afb05fe04ac0468d4b026a35f40ca81f117e610c40d48b7d170a0acc214816501662b9412b8c7d088614640e782570d4e092c2f1800b03e210c40d4869912ca258c09a819505fe0efc108857f127a29540c3847506021f043778259035225943a887230a1a0ccc41088250f921b4421a89190249096608288ab115210d4124844d0a1a22ec49d41f18d4e002c4b2824b0bc604d40ca804705fe02a40ff82570e4e220c14a8081032e192413e817b14ba180a0bdc00b0bc625940cb85b30c921a9c1478047105a001437786fd073e1ecc082817b090a229445486371256142c13082bd0fa906560b682150a66159412c82690c2e0d640f882b909560ce40ca836f098a0be42184135811a352c1258bc90c522bec09583a50e5a0bfc4b285790bc6175c4b18ccb1ab6002c3538605080a0fec3f58d7d04ae31f409a89650bc6002c3f58047015207fc4418081032e2514324817b04fa1ccc168413597e610c426481a916fa2e14159842901662b942218519039e06a42f186050fd60bfc1df82110afe29540c38475026a0c0421a86ef08d222ac39e8726839f05bc0e281cb02fa2e446848a5504c22b9c1be819f192204f44048a5915ae0b441338b1f165219ac642831319320bbc57080291b52138a0c3c5e30585023617f86a712ca0a3c12585e312c6002c02383f10642098412b808d04ae002c4b1824b0bc6259419083f105fe1a9c14780470c0a1fac16b84310352295413f8727030e07140e78465033e068c3e48183108e138425388fc830f06a44b285e30c0a1fac1df82110afe278409a82eb0869023629288e71212208452a827f0a1a0b8c1048727078a02344f08a750d3210c41808939126e0714232837d033e068c3ff81870306229444042eb88d201c2171c6a712ba1c9c23488ab0a6a02f401c807084ff1d2419f827f0b221bbc4298855017a055216bc405011a258a161c649172623e215dc4ab019d023619082ff015222f428b82d105861eb4133826905b206e404684e68533178c4b286d1123227843e6880106021644286424b92ca011c14b80a10496208400887ac8497258c3538965053209841228047052e0284053858705fe084c1ea85e30506092c0058a7f107e095c1da82bb0fde011c14b80a1014e161c103840d12ca0f7c1f388df00521b0c0bd895b02d20b8a15dc96512ba09f44558172856f155c1e942a58956226a14cc9630cb21fba14bc2ff0355022e44d882301150a3e29e812d08ad070e4168301032e12c410d808e8383070450781c284ff1d442c8810484fb1a9c4ae8469115614d405e80710e4d09be0b682b684970f0c33387ac845b0cac3d6422b86a60242045c95d113614d4045422990120b841be81de842b24b43f541f1850616d43f541df8ce6074c258880082f7011c08c817a8393082419f896508ee0d4c1b341c3839e27a20e0c1cf142505ce0b68173100106ae10388be832b05cc26184d882ab20b40aa41878052249c4ad863e8017178c00541838dea) (ReplayFast.packedGroup 6 0x324463e8171074a2da40d084290e4213242eb875f0e4e257401a8d090d4e09240598bb515ca2ef452c8b2916a6321410d8c9915c208844ed844b02de12dc40181d1048e193c01c8837153100fe6a5824f00fe004420687ef0cd60b945a0858f05a201f401f812101e601ba127c9650af218a45f98c7d02e20e945b481a108521c84264895d1186356c6d48d090ca62b5c21b8b7c8497040c10f414f92ca15e46a58c7d1ab6337c64885d7029d09264b38a670fdd091e4b2896706420cfc01c81f1107a2a7211dc2270fed08a6157844e8443337c1104223889605ba110c70f042633aa10dccdf0efa1de4675851f19920272109c47b095a123a108cb0d0a1e2c2a102cb35146506fe57281be83c3352c0ce81e0808701fc17f804280a7079c14d880908d2014a0fecafb088907c623a8a610601079e17f8a0283c32b2c13841cf807a153a0dfcc9114b2332c66f81bf190a33ac64c8d0108460e3c2eb8ae083971d8c36586c3049e1cc20e2c7e316f1060623c876306162bba097c7b50d321a54107812f0301008601e80210679070e350863a83830bfc521419992ce20840cc41bf8bae2c7a042c085171106ce38a822e8357259c2f88067040106a61e083190411065e4b38927040505fe34481a082cb2b340b2405780ae0c720bdcbb5066d05be6d4896304420c742208a2b043200720b5c429148e06ca0b2c5cf1705058e1998566829f147c6be8da90735026e130804d0052026c17741458d4a22ac2d041159232284435c822313a503a63f085a081c30ff41f340d58666287a067c8ad072d026e4b184af013502f65048287078d02de0b6817716e101a63e6888e80bf00d43538069096e178c02f80c1122e095c401828f0e4e03440e0867312fd017e023803500d202242f1832d078208e405584b700161a9c12b820912ba200c23487271602102414b82ff0da202fc22e8919017a17b402f86e712f9022603484b7006a002c353832d0112200c2048b47028a0e5c39388ad09360d62044c5e3011102364ae8b670bb61392045c5cf0ba901a601a86a712c61024196806909ba08e420c80bf04321b4439388091232022c3018039018226b42934069806a02344b185e3065a102400586a7028a02241cb8727115a01a44b180350016178c0a2808d01120e5c4568727008e0f0435380cf065a178c0a282610052099c1348397078210243538209058e104c1d383ab12ba239c2518699124e1f8447588d502120c4440d80410162020418580b6819f03044848921045200e417f888f100211d44f18003038a041437a82f314a60abc0d1819f038e022a034c2190da205e448c86990182248401c888f0082201c3ff82d5127601a420e8940816f07e40df408d806a002c353808d0bc624b410a881d016e02ac12b80cf058a0102067c28f0e4e034444740b7811a002c2f1892d103a08544b1803501120f0419681450742098445687270082099c383847506161d640828a550dde223c0bf86e906020b140e2866b033e234a046c5e3006a023411c89a313f61eb2046c0350016011c0a2848a811305142374035819e023457d812b1a12259415a84dd09be02ac04488031ab6002c02380b71a96285c2bc895d16d2046c214801717e635f4130829708321c9c0b285e30c0608143e48035125a02bc40e87c0819f259c4b2808d0112137426f85450eea25f404f8288816f022405b8321019e095c39389cd0111033e4ae820908b502f625b8301105a065c040821b01aa02ec5b940b7811a02ac0238296811b0224353808d01d20224046896705fe02f42f189650016239c4858145100610bc25b86a7008e033c0ba81870c92070c5958095032e257429b8081075e02dc06a40cf817a259404689670bc6002c4738089100610bc3538301019e1bb417f890b10062044234809f04ae0254580895901c1033e067800d0d3d03a64b28967124e285c101800c81cb15342a240e1871a228a047c7c1015d02360448803085e25940478a17122e03844f0808c81c3178c00586a708621c9c4b28089011e285c4ae80bd0c9e0bfc401842f008e07fc054888304ae058a047c2ff017a178c0448803085e12dc4b2800b04ae039404780e104361f12070c5e3100612dc408808f012a03843938987022a2262072c321001602f42f181450112200c21784b70d4e011c4ae820904d2099c19f814f064203945a484e706de19a40f381ed11f603a4135414f886206a41df82110afe10d4124823b048e18442da81e0822b020426c408d83520c1404640e583fe02a419e40d792161e143db40bd8112002c3538047052e05ac05088110bc620fc08a40af904a2ad2046c14f104a10d2044c0bd12c602bc1e88bf3008e02ac14b8afb0256230c005808d12ce17c44b284df09ba11dc4938b7d170a2b8c21480b315ca02fc16e8c7d0c520e945e4872d0992202417f895911ce34242eb8da70a3e332c130872719221d7c28c8d7d14b22c7c3bd86030b7604d43458b690bca2c8c0628ad719be2ca46758c851a0232644ed8ae1011102be05e8963017e0b7440482ff01562564046896712ca011c14b89270be2002c47384df09ba11dc353895d08d2027c4be88a3026a072c1a4834d04ca108428d868b015d03164b38821093e066205ec96305fe295405e8afb025603145b4811b085202cc07288c3011a))) (q (ReplayFast.packedGroup 6 0x28e40598b2904060ccc57284531aba35f41d083b3073a098200fc03f078200242f886a70632028c00f8257041211a4012803f06320f0400f82090d4e00843458456804300fc051807d07820c641c08811016e03d42348351069e09b415482ad090e0a44010402592c612dc48588170ad6204440184db0e4e1a2c2948b01077604cc1b4401f84ae00f426e80a3001217c40d286a7009200fc18c83c1041200f4055807d01460bfc00485f1055e022417f83c1029200940c2807b07b6085c022801f06fd022605f880906320f0410484dd01ea22b442b897d1146066a024c963096e242c40185ed12f500f601f83c1063201f41c080a305fe2bec00485f11a122b9c0b883a517e6337c48e87bf1afa082407a8b7d16ce0eb41d383ab086e068463e80e70852204453b872112c6332c572874d0a3e0abc058844317922ca428c8629190a086c04e8ceb1a02008455982fb0382369c00283ff081e108c57f838f02f6022a010c03d0092008203ec03f00fa022434583190782082435384568113095c051807d08d2002426f84dd08ee08e401f85f1124e027c210869712fa228c13280bf120a202439f84a105ee1dac07a8149084e070c362821c80fb095c00480a300fa00fc04480b71022258c39384690be21a9c07a80fd075602c429a845706a20d3c4a98679034607bc473818700e102260448196816f1a9c14740b185fe0f0408b820b00fe047c36b40898146002401f840904c21c9c0588939126e2354475802901121a7423485f10d4e027c17784ab08da12a427c80b706ae02043ff847501ca2202058c0091022258c1308029007e1c9c044869d08120f04083826705fe17c435387e9123a15843df804b062212ac0cf82251012201c3ff82690162097c1d5805505a20c1c30580c7023e22d40e240e5916a0602051c03f0352257203ec1a9007f00fc12b406f88d21a9c25b88170eea15ac1b582ee80c70464043403f92ca0024037803f12c609842eb8c9108d2018c6d3851f1996249c63e8171074a1a9c5f98cdf16fa2e140bf84290e4213243af85190ef2028c01f89630a3e337c665806f04c2175c6488bf318fa2b9c0b883a500122df45c2817f08521c84264875f0a321de44b28d7d15f611a40318da7124e230c393807d027a2c3458582110a1213cc2a1807081472d9c21b88210a6a22ac4a9825b115635f42eb8c7d19be1c9c03e85e10f22212203ec9630a3e332c6848ad714ee2b9452c8b1f19d634044ed844b14560c741c78ae1193232145da82b680df35f45f98c7d02e20e945b481a108521c84264895d1186018c6d3803f12c6147c6658d0919be098464885d70ebe14643bc8b7d086e2b5c53b8ae514b22c7c6758d0113b6112c515831d071e2b8464c8c85176a0ada031c03512ca002411c805500c62084484806f013e11a4051853511561ba450481510a0a067c27f87e1126a1ca43ef406f97e631f40b883a516d20684214872109922574461896500c615e46a5803f1ab6337c6be82611922175c037843716f901be4b1851f1996342456b8a7715ca110c28c87790f021e6c52c8b1f19d634044ed89b51aca35d42e58539086613c42de8d711ac2353c18e838f15c232646428bb5056d018e004896504720154031846912ca027c11c80350d4e01f42348965013e0c8411c80350be21a9c130802904121c9c1e1869d05de12ac0cf84f9100e1ffc48485510a6a22ac28281ef0ede01bc30d407d8e4e098434e802f05de12ac0cf85510a6a22ac0f7895280c700fc4b1851f19be257413085d7199631f46488bf315ce05c45b481a10852018c0598ae514b22c7c6758d01074a1c84264875f0a321de468489db08962f2400483211afa259419f89270c52356c57d88210af227f4553879b02fa07745948c8519322b841c7831d088235946ba85cb0a7210cc27885bd1ae235846a884470d6a2e0c2e78bb5066d01be18f888080ab24e415f403f8012259440b803f01ca1dd402a868b0bca25f202ac6a71022003201fc00912ca1a9c11c88110322003201cc6a7096e200c32789f28013095c4b38039065a10245a386a706ea246445c82ff001202ac1398727051e033c4d8400997e605c41d28039176a0d743908c7d0992175c4b3832d08122d1c3538375123222e41e080090a2a0bfc6848cdf007e0dd448c8967065a10245a386a70432258c25b8811150e200c59881d103a6257429b800514da04b41d788a702c100fe6a5828f019e1ae43938475111e2a6408282611012258c66586f519220b4413387ef0a3e0fbc3af866b016614640898ae50ef229643c08b1f19d634044ed803f06ee047c499403f97e62da40d0853f1afa05ba01cc5e304ae00e44b282ff007e1c9c125403f807205c45be8b8502fe10a44088ccb12c618a468483a517e609840a7881112c6147c66f8ccb04c232442eb8bf318fa05c41d28b7d170a05fc214872109921d7c28c877912ce342425e816b0a8235f4642809d193233ac5708d0113b6088a01ccbf318fa05c41d28b69034210a439084c912ba230c01a8d5b12ca0bfc4b38da91a121a9c3148039015602fc26f84dd04e6099c130872704d235f42bc87c90c06091c6a5803f03422b5c21b8b7c807f194c03f8207002210343f7805501e60b945a0858f00fa048403740399afa0bfc4b38bf304c209a4133803f04c2) (q (ReplayFast.packedGroup 6 0x8c419f823303b200e40d488370a1901761e280f8809f103c32d404b84ae11a4352800100a617c4473867b09a901162c881f080670004054896705b6050c360826704d20b9c27381db06de07a4202829e8063257417d87b300b9008603b80e301a5004637e8769073d003e19d800e80030004008809500fe081c54080bb0d81007e63e8c910bae221a008c01112c6000417086c08023007c3978010803f000400f826905fe025401089f900f6294c05d89868043000401f8cc917e618a45e48b6906c20e94396801f12ba095c63e84c915f6046c21480b315ca110c28c89630062369c2eb812d00f2352c6be8d09004235741e08cdf0742098445687271922296458f8ceb0efa1e0440186f30a3a1d043b8804480630bfc000809501b2257400f812d0de6004401083c100ca10240688727100614743a080330ee200c40258317021e16e41bc84b501061aec4bc404b85f608dc02740218042258c01f8000804300440c886a70019007e12b89650002007c0108a17007e258a010c001004200fc4b1402195f604ac5b4811b0852259400f8bf30c522f241d2872d18fa132400080110322342401f8d7d05fe0254664826114a60ba4393804b11d6369c010404b800200fc40a401f8022259400f809f000200fc4b187750e4e012c3c5896f0fc201b2025c9650002004401f8963003e0bfc3938a53013e1dd404a85f112fa012a036c035144d012e01a80bb0d3a261c40f82ee803f0004008803f12c6257409683af14a6286455540118022258c01f80008023178c00886a50b89007664287ae8023095c00f801d002227ec3d640458062078200ec001003a258c01fc0950535007613085d717e631f45b48361074a2f24314872d099232443af8afb023610a40598ae514b22d4c4b3801f12ba04b401f80cf1a961c9c1968da90002337c37988030a3a1d043b8803115961de46848a530cc21e0417080f1199232143d7822119a6276c67389b519fa0c746be801c807f007c4ae812d00f100f61848b64803f000417f803d0002007c6be8bf316d20d841d28afb023610a4390825718fa132417f80951b52200c68482610d8225643938cc9004100f652a8962804300045f98cdf0c9e180c05d857714960d7c4cf401f85fe02544b3895d025a0c841d781f304122a0c1dc83c501ba261c05c807b130a03ec3d6400988d21a9c3748027010a11cc25c8550800300242f886a7004200042e289628003007c01085350012242417f85f10d4e000412b88ab007a02ac26f84dd0d1602fc1398715126a009c393885f0746180c0aa403d8d4e000412b828f004222ac2348009126e24e429a8909007e0f042f8803d062212ac30d865109f2192c32487ff0e4e09a43d6884913f2044c2b483a1131a05642ca403d8042007c00480250012008401f82ff078204b412b803d0142029c4fc83a107620ea404087ac807b22ac23486a705a21c9c01381470fc20e8c25182ef00161a72012c53512121a9c455857d10ae24d2000c021004a000426e80bf004e226a000c021004a00242f881a505fe00fc00f853512120f0435387bf00aa1c340008311027212ac30d86510c96192401e82d1014e01ac1d088ad04ae12ac09c85350d4e11a4025819f12a620cc0f782cd10921cac4214001801217c43df8021123a069417f803f055e24241e0898f0e2a000451c802705a20284053866b00d60f24089837b0052065a01ec8090095009e40482dd0e46066a012c021001217c40d282ff007e0abc00f89090d4e04b401e84dd017e1c5440482dd147200943c98027041e06540c2403d825a069417f82af12120f0448e8695025e1e4c2c486d714720ccc38a83a10956056427c854f1012031c16840218012022401f80090042007c5f9803d12ba0bfc05f82df05b20f3412b80ab04e61c9c301826909be137438a826716d204b446189091a9617c468486a7004a369c31480bf05be137c26e871504c21a2c33e8171074a0684214872118fa13246be82ff078217c45be80b1131a10dc08c804515ae273c6ae865312fa2534324807c807b00fc1e0895d025a00f405080a713f20e841d883a90f5a020201ec6a7001217c401f801f1212257401e8da704ae31f46be812d11862da46a582ff1a122fcc13082d10e4e324440482df05b2180c1e6806d007e0f044ae826704d204b4022898c80db3574036408992c6205440b8ab112dd0206089812d05fe0f044c680cb031208340648ae880fb18fc24e88dd0102179c290406d85be18a40b883a5034210a439084c90bae0f045be898d016210dc0898bc915ae18f420f83d512990116089837106e62bac172403d85fe0abc1e08257025a0bcc0678727117223fc44789e31092000c0e3402180da002401f801f004202ac26e84df0e2a02fc40482dd12ba0bfc6be8bf315ce05c41d28b69034210a43908c7d0992175c48485f114720aac157851f025a0f0468486a719be00946d38027032e00f4665826119221d7c28c8779008a071a036c0090093258c40a8817156225ba022c171034210a457d8abf136e07740598b29037d00f617f896f0b4e0c4c03d87ac804b1c9c06789211172223a010c2ff007e0abc0b88b69034210a44ae812d1186002400f89091a960f042f88d090d4e2fcc34c812f16fa01b410786d7086e16fc114879300fe2b5c38e8da70c0a) (ReplayFast.packedGroup 6 0x864b385f10401004e4ae8467105100264ae84670fe100165e4862909d1000600480050632004c29a86a500020cb44b385f112120ccc12b81e70e4e202445586030179004e0008009000a0cc419780a503fe0f0417f804f002609a406c89f900f61b5c540895d0286079c1c882e7016a06344de401385fe00044ae801700120014198832f014a07fc0a1801312c6095c0f3872707221eb4404863d042e01ec1ea86d7090e09d418b89bf0682073406f401385fe00040048005065a259c19880490f5a079c03d82770dad0016000800512ca004c4b18021142e00c400480650666166433a800c80430bfc0138031001200140098963000201944b283330042166418787250d22197c34e80471179009e0188965000200240098963121600144ae81eb00ca0ccc0a181ff03c619d400640058062004c4b184b70b8e25940028013000200c44ae801712c612dc353881710062214295823103a225bc119808e8043242c04f8166800b00c4009896312ca01bc17f800103fe00244e880a90026258c25b86a70062242c2f8814312ba005c4018a87110a074418a80210f66001453840138062259400483330002004c013853512121a942f8865703ce20244558a0908d21c9c551888b028e053444786910472181c32e85ae804f00fc00980010152095c234802704c200d4004832506461a9401885f112ca0ccc51d804303ce01fc17f88b71012249c5a0803b0e4e12e413a84a109f213dc15080db0d221444287851314d610ac45d812304f5009e00980010152095c2348261006a002419283210d4a00c42f889650666079c17f88090e4e18f43d6803b0622009c34786810d22026447384ff0a1e04d2013c965013e249c2f880610d2e241448080270cfe25f4473826505e9009e23484a10d4a259434e84ff05de15b438185531176072a009c01300022574013805b03f6005c01889650012195c0f3805d00fe02a417f82d905be202454083d50e4e0e4c13789270c0611d418084f30f821bf408c80ed010e100415040138002257401386a7002e00240548325064627444ae805b028626dc02181e700ba01fc17f88b70cbe0b6416f8809002607d40868393097209d427c8991054211ac20089df12e205840198100804f2f245b48361074a18a439689650062249c0008d09004e369c28f80090666337c57d865703ce098408d8c7d101210a439380b31afa1d345da8bbd17a22c9401b80010cae09844ae80090e4e00fc01a86a703ce202400b80310be22594192863d07aa00e43408939126e239c23a84791212223c30188a510a20c044ee8011057a220201cc965004e065a01bc99f13c2090c3018ccb034e1e64008402792ba00c4004800107ba109412b8026806703bc07540318012259c4b28321006200cc50b803f12c500ce000800912ce0cec01888590d4a195c0f387ad05fe20240dd80130e4e11a425c821f09f100c60008657000200244b3833912ba00dc4b380278d4e0004004833b067202b44ae80170bc6050c0ff81e70f5a01ec540880903761aa410b872707220e4c028860309720d6427c882d08d6001401840258f820d2c23a401594ea11e2004c257002a00fc0044015802a009c3978962801300544558027121217c429a86a5001211a401280330782005400081430742056c01c89c103ae04fa01cc0150002005c40889630e4e009c48485f10d4a22ac3e68052804b00944a984dd0956067c0f7872704a2186c1138848806700544558027121217c429a86a5001225944108a110dd200e400080a9002a259400080170012285c4b188ab004e242455186a5006500e642b802512fa12ac0cf823b0c3500ce0298726804f00040bc802712c900560008143002a25941e083950002050c00a89650782011401c85f102621c9c0f388090065011645683a0807300544b2800102f100ce4f08068802b095c00080a904ce0bfc013895d002e00cc51d823f052e2b0c0238a7d0e4e0004004814307aa09bc0f38809002900ce00080a903fe009c48485f112ba005c493826103ce2024393826904ce00e40008143002e002402f8b330c0600ca01cc1970d0219d44738109007200fc4b1800c8073002400081430c06223c01988ad170e00d2013c00112ce195c0f3872704d2099c404836f0ace009a019c6a7104224242f889e111fe01140ef40278bc600040a1805f13c21f34301888f0926011200ac603008a223a004c009004e00543978962801300040048965028601e44ae4015800200244b281788013000401c86750d1e009c4b180090bca00cc12b800d002a026c40187250e3d00ce01980088073009c4b1819100660022013c03f00131a9c0008009002e1a3422b40098002002422c802712c6205440b8ab112dd009e004800108b224242f886a7015200e44ae846905fe0b444048027054a13e201cc25704ce09a445b872708b229bc3d685070972094c5148a7510a22154082400980021a9c00480170d1a115a004c0010072259412b81430e4e012c01c8965000205e4393825702621a9c0a18009000225940a180788013257422b89cd1156002409287e08097258c4e6807912b900e639382570072099c1348727000202a4176804b03ce202439382570c06249c4108143067e278403c8a9c80972574455804a8073258c3278811096e200c379866912ba)))) (q (q (ReplayFast.packedGroup 6 0x47c08d832d0ff6207423a80730156042c34580ef0d4e257c1478397019e0f0439383b1020e223c0828087058a1ba408c803112fa1b6c084405392ca1f242f287070066257c4be88a300a600d4374876108f2041416988b510161f3c167850a823f01b4000895e823701b4263800112bd01b655c895e80d7353c385806d00d503f666580d7896e115406b40f98fa60c04377829c81eb039407a4051828603f200ac05101f2257c023801500f60002089c7e1021a20c4291410d8fc203ce04c82ee813f1cc42c887270ec1025e0b4809f0fc20bbc4518a2680eb25743fe80970e4e002c07e869d00e901ee158889a808f000426e8168802b03e4353805104c2257c000807b008e259401a82390e0e00541648267045a0cac1908311067e072424a845f0cd603ca00ac72704c203e44af800100a2011c4b28035047217c4484893f0d4e1f4400a40f3951e0b14517404780a2011c03d832d11c20fbc070895f025a045c1e082070416021c1cb810b149e125a03dc0f912be0004353805100f6259407982c90c8e150c190833f0e220edc12a88d713b903ce393805100f62594410826101f2257c01a80010e0e00a411c892916fa1a9c0668321067e024424a81cb09c2028440682c501e50336000803512ca08e457d8c910bae31f45738171014a10a403780b30e9a1d7c0c88ccb0a3215e42f88909127e011c0b48d7d1ab62f2468488c31a9603345f9856115ca2da400f843701ca2b5c3c08b290f36007466980e713b629946ba86ff01c6353c0768b8314662c3458582110a1202ba066c909000208e438385f10d4e02a44f08a7508f20b143dc80cd073e069a03dc05112be03e40238073025a099c1cb832d078217c43538019020e01ec0fc8193022501ee2df8a4f0f5a19ac08682fb08120bfc243807b046e0a9a026c803009a25ac28e8454822b02a40fa81138216160a087c80903cd04064b18803028101ce1f583f900e503e655c895e80d735dc37f404792c612dc02340518e4e03e40878965020201ac25e832100a2299c07d405182020984087896512be03e401a806b0642178c25e8963096e1a9c028862b12320f8207dc963100612dc2f1892d01f60d0a028c5e3096e1a9c23a8a990ec211e445d88b50b220cfc405853d028625740288329121d043e03580d586421982053c4bd12c612dc35385e302ee05b44bf89190c8501ae393826101f204044af8109125a178c06a810f006a1a9c4f0806b0d72140c04d406b88ea1d8423c88bb116a202c0898603100e0b1444080a70142099c3d6806b001e0a0c58340d592be03e4130810116fa35f4084810f006a05c4052842900de352c2eb8c9118fa02cc3a6875f004e332c28c80a3925a178c35380a30d72035404d40a38bc6131c3538bb513c22ef4002801f01ca11d468484790f02028c4ed80e719a600745948bf301520b14301811281ff24b41a180ff0135044e49680af0d72058c04d40af860212343e18010804f1a9c4018817122e06b439b860305de02bc29680270f81043e353895f051e0cb439380c1044a0f042f181bd01a20f7c33981731172099c02083710602223c162898d032619ac25d8a4f0a6e004a084c51512c9040607c800112bd03ee1f087d70f961afa05ec129017903e655c895e81af1bb406b40f58f02334c05180e713b503ce0a884fc81c30fac07040cd88ca07dc40780cc81df224c4ae40ed8dbe2012075c3711319039e28f8a8c81cb147c3bd409b92ca224454d404792c601340234091825a099c1d7809104d2026a071c9651ab615e446740d383a2115201ec3c1081e00f2046cb6715ce023406940ad9996334c68480ac81bf23a446f81ca8137046409d40659a9e01f406c809500ca357421985790135028e4b28d5b0145037648381b28173200c3018726809f0bf4027406d9a9e02e438585791ae101a66a7807d01b201b4219895100d1036e37988ab16b902164c08084816326040428af31a96032c04440859a9e01f406c80851aea15e405840b98172259206cc0790f5215e46ae408b92ca35741c2808a8173357405c40d382fa0cda065c3831395032628f80ac8107276c225808115e601b46ba80830865031e4b38929146902f60c581ff039d02ee642821b0442023a04ac77b13021e046a787a91ac235dc04a40b98f521c22030c0610dbd02de09e8acc814b02940d04061827a059202fc06100bd028e53285790145024e01c8961012607fc0a5884b03761eb205ac07d1ae9028e3cd80a2816335744b28d751aee35b46b788c51ac20e2c14540ad8ef62a3404740a592860db204ac0650129017e02f8432814701946ba8095812a10ca044c7a9011102160368084813b13740b4409b8c46017a04ac5cb00bd023e3c089db01171e6c532808980da35d4042c4330107172c034408188821e7203ec4411acd01e64da879c80ef0e94396406f874a1c82036cda70ba101a66d3871680cb36a42e840619b521c6202fcda90e2d017640482d080b70b740a3405587e20452013c157004d014e09c8520809f0ef4027403b8076257a028c5e30385012e02a8960809304b403c40478a56258a021c139024900fe0dd81b90f5900ee09381131319007663e801c8073000412284c6804b1dbc240802509620d6201bc013131900ce4968215096500c64968215103a0102013c17516c1) (q (ReplayFast.packedGroup 6 0x356c0d4895e812322ac24d85b08117259c3598961001e17ac29a88ab1212043c393849b0c2d017e2e5805e810f230c230407f92c6332c07a406d81ce276c6ae86df01da2bcc28f82191a960252023cccb0a3e01f201ec21312c6147c056400f808e003c000895e8063240c45486ae801f003c023803112ca259c410892912be00d4130809b001e011c0cc87d113c211d423c87268063003c023806d12ba09842eb8c9112ce17ec0b88b69034210a40378d0918fa257c5be812d11860f0401e843715ae29dc3a6875f0122258c665851f0a321a9c48486291afa06a40438d4b0e4e2ed44f088ff003e155c0728781013a193403f8bc9159a2c5400e8cd301ce276c04286df1706173c5f980a903ce043c0fa81ff03ca042c16f83410062022c22f86850bca031204eca9713ba12e429b84bb168101fe03f841502bd0246379809d01220282051c9090d4e200c3c284b713ce2ce4069407d8dbe01f2050c9670e6e037204ec967120e08ba048c333008a2d42044c16912522594410809b153e10ec2a48505114623e4542405392ce1e1402989fe810f2c945da85568107259c4928821120e1e1428d405b88d20b44393805a80db011c4af800100da257c023800f12ce0ac4041812d010e040c4be8073012e0f0401a408792be020c096800f12ce011c2fd806d115625941e085c70f2223fc03984ed111e1c9a041c00f008e01744b3407d81ce03944ed844b016101ce29a85fb0562257c356846902d21f840a284a3031e002c4c680990be9019e4b385fb00ce0694100406d808e257c08780a90e4e180c23488ab09961bbc0ff89d5001e259c2fd882d0b61018e04e807a80bb171c255807a80b32bcc04440518af2020a023cab912bd00de2f08848806317a430189090d7622e447f834111ea117c41a8715095628a2017cd7d098e34246a58967021e042c3938385002a032418080fd19a500560878602801f00c4007806d0d4e00544af8001006e011c130870700a200d401788e911be08e412d80590e0e0ebc096833f045501664ae84690a5e167c2ca853d0e4e164406f402f805e299c018402f92be01b401b804700a200d400a800f0062098400085e3125a0d0c10a84c10cf219f404c8059005e072404b895c80b3257c01b8047001e00c4036800114d203ea029c6a710220032028c015001e00c4036826103522574028840b0f62258c4088239014d014600085e3125a0d0c10a84c10cfa002c053802f0225011e01b806d12be00c400786a7002a259413080d50782282c474802f008e08244ae84690a5e1f8426a859f00a20934393848905de25f4513800b086100de19080318062003c299806d002a257c01b800f0a660054199832d12ca224450489550c0a026a01bc037059222441f08919050a0b0450480c110461f2401a897d013219e43418a25042900de03686a7051e003c00a89650bc606f4068810911d22482018c06d0002257a015c963020212dc40181d0801f257c00a806d001e00ac49c88df126e00c447488eb0642098401780370352011c44d403792ca00d411c8707138a01ec104833f0122090421d80a100ba13f2018c00112bd00ae35384bd12c612dc40189170de616942f1861106b2214411a81d90e4d004e0ab817514e5003e00a806d002600c401b88d5141623a4130805300561a9c4af828f001e257c10386a7051e131c07088e1072e0f04023820b02ba0fbc133807b17161ccc527866b05a1003e4b28035013e19cc00786a702ae12c40e9402b865a0cec19c866b12be259415886a7051e00d439387ad14ea0c445478479097200ac1628b2709f1014e15888d50d4e1a2c4be86db0a5a189c4ee40378026014c512400f84ce1c9c4af820708ea223c3b0847913c60f0c47282c5109219ac007811100b214dc01b4053802a01b4018801308c60984029833b067219ac4af803512ca1a9c39387ad151e12e444285e313c218b41ac80af153e098c32581d105a622d44194053802600c451284c7067602ac3d68a8f07c60a0405f403180da00044af401380da1a9c00a8d7d04c2046c0188053002625944af803500c605a403d82b1012e230c5b4800d15f6332c00885e501e5018e3938261002601b4029895f006a25942eb8c9118fa2f240b8862900ee2df4052842901661d343af8d7d1a96009c6658519014500466ad89650af234246a585d7192231f45e48ae702e218a403b895f16fa029421480b30e9a1d7c28c843715ae001400f80e50f021e6c49b8939125a178c33c868f103a2fcc594801d19a6039c4ed8a651aea1bfc0718d4f01da2e0c519821102fa26cc00887e7114a2cd2009c11b00a60cb4039803104c235f403685e30d4e05c44af8b7d051e0e5c06783c1014a1c9c1338107002605a403d804d0562342446183a90762006408a8ccb15fe157c5f980631a96175c6488c7d17922b9c0b8862900ee10a4059874d0ebe1464572801f01ca1e0403687e116d210dc56b8afb165228cc00e8b8319a603b40738d4f13b601f406c806b088e2ed41e740638862083c0058a4f144e19ac177810b00c61b6a009c06d0d4e257c14780cf0e4e099c1e08397037a0cb41ef810913c20dc40608041111e263407c830b00ba19ac25d853702a6004a029c06d0002257a018c26100da178c00a867d09ba137c345811f00a601b42f180150cfa) (ReplayFast.packedGroup 6 0x334c5f9806d06ea2e0c48c85cf0f9a00dc56640158d4e17ac23a888f020a202427686f50dd225f4189852d0f5a0fcc464401194f22a62005c1bb03721eb2001c95f000a000401786a704c2003c2f583dd1252005438382390052000c0058035012e2574104833f010a1c9c3fc87610096202c3b680330d7a10ac53a8543008d000e0008005005e005411c816904c200a400783dd16fa257c35385eb0592018c14788c3002e012c0448d7d16d20044002802f002a08e43538001001e257c1648063051e24241eb85eb0782033c3938527009a099c1d8810700c229d44d9888f008204140018809058a1bd4149866b133200ec00d81c6802300d404f8afb0e4e009c0668061199600444d985e50041011e12e86cc80430d6c1774017837606e43d64015800200bc031895f12ca06a400a400b8d4e17ac0b4800b037606e43d6400b8092257403a87e111d22354218800b021a14a4244861d0c2d00564af8965000200bc00780050d4e17ac158828f019e1c9c00a897d11fe01841aa4015801e0984017800500022594353895f051e033c393801517e6018c46189091a960f046ae8d0907ae175c63e862915ce05c45e4807716fa029421480b30e9a05ac2218c9114b22d4c2f5807316d203c46be8c85003a084c5da80a311fe018453a80e500b2332c44781050f02173c66980190546202437a8b8301ce157c4cc80ed13b6251c579808100d62bec4604015837606e43d64005800200bc353800f0bd6259c0028963100612dc06388170e6e242c4bd823d01ed001613085d7192231f43148171179201dc4af8b7d014a10a4059874d0ebe005c5b4843712ba230c56b800514b22d4c00a8bf316520004017805309ba137c023805112ce0084062868b07d901460248964808f00040178d7d09be1374130801d18fa321410980e512ce34246a582b100620374010897d199624e43458cd30bca039c6ae8047011e01445c14053800200bc130895f002a005c4ae80570092356c5be8b69086e05c405288c315ae2fcc594801d12ce24a40298ccb19a635f463e8c91085202cc0028a59190a084c2eb8629179201dc3a6875f16a634240238b830b9e2ed402c405798fa0984648817112be2df405284290166005c5b4843712ba230c56b800514b200545f98b29003a3214109802f0002259c49480531996334c07385d70c522f2403b874d0ebe2d4c0728d0913b6112c6be804b1a9600c403480ed1706173c02880c91aba0b246ad895f12ba230c5b48b7d17922b9c00c82a315f615ca028c89d15f6015a00ac01712ba00bc1e8802f12be005401a800112ca259c48488210d0a019a00ac01712be2574024802f0002259c494805312be016c34780870002259c494800f0bd600bc665805b0d022074130895f1a96175c6488c7d0c522b9c0b88bc900ee2df4052842901661d343af801716d210dc4ae88c315ae001452c8b53003e03945e88d09003202f413c8bb511fe01641518b15003a334c00a80e71aba014407681fd170500563938d7d003a02b400a894c810f259401a80678bca0264062405b800200bc00785eb03aa257c4b389290d4e06ac0cb85bb08be1c944b283330782011447f8061002a212200bc00112ce00bc031802f0d4e257c4b38261006211a4000800f0bd6019c4b388ab0bd6075c00b82ff11fe016a033c0671272021c4b389091252137426f868b017e19f438a87271012207434d853b0681022601782610062257c000808780e60f0c1e08035011101ce353895f051e01ca000c02f0002257a042c1bb03721eb2032c0e713b6039421c86df01da0192030c4b112ed01664af8b7d010d00be0078961005e06e40dd87ac80af2f2457384f5023a0812017c02f00ae036c4ae4057805e259c02b800f0bd6031c4af872706662584094890b096e200c130800f0bd607fc054871304a6185431785b3153216443b0834d01ae25fa02bc961001e015c0d881af0f59015e02c895f04c2175c6488bf518fa05c45be80a5085201bc264875f01662b9452c8b530c522f2401780db12ba2da468488c3086e2b5c5948c85003a086c110805100ae2e0c2e78bb5159901464ed844b1afa01440348d5b0092352a02cc02f00b2257c4618d5d12ca258413085d719222fd463e817116fa0294214806f09921d7c0598ae514b22d4c01780db16d210dc56b8b29003a34246be80490172352c05d80bd0339016606d895c805f00bc4af896103fe02a40a18491001e17ac4ae8967021e1c9c048402f92c2003c01781b1035e1eb2027c5cf15f602da017c961015204dc4598d7d12ce242466582610bae32445fa8c7d17922b9c0b8862900ee13243af851900b2258c00785eb12be2df40ff88c30e2602942488bb511fe22e421480b303da2ef45728b29003e00740728cd301ce2bec684802f13b6112c027800f0bd609844b0896712be34245fa8ae702e22df40528bb5177a2ca400e8cd311fe230c6be8629179202f40d4801904f2352c15180610109013e6ad805101da2e0c2e78acd086e04f45b4821108d201c4393402f92be07fc05489651aba06a4027802e80b325840078059035e06c43d6405992c6147c66f826119962fd40458b69034205c421480b315ca007c43f8d7d0bae324463e806f09921d7c28c877912ba34244ed8bb508962ef4594801d149201a46a580cb00b2))) (q (q (ReplayFast.packedGroup 5 0x230c6be8d090006003c004804504d2099c5b48673116e10dc0be8bf3056e2b9400e801f19a60394073878113b601a40768b8315f60e22003c0070006003c0da81b70f59001e00084c7000e0004017896700ba2572003c72712ce001c01786a7001e0984000800312ca002c0068ccb0bae324463e8ae702e2257c5be80a5085201bc4618b69086e2b5c53b874d0ebe146449c81a90062352c6848d7d1aba09a413388b717e62ed457282b714b2007c642801d19a6147c01e807d09ea22745c18b3515f60e22005c95f12120ac409683c1022e1a9c23488ab131a010c0c780e88013257c09683c1022e0e840ac898c800f259c4af8001005e259448482b1025a0f0400181170d4e003c2f584a5040e0ccc41580230b8201144be8a750026041444786f5080e20241ec400585460e22001c001098e257c0058007000600bc01a8001001e17ac004800506420984000802f067e1c9c54f87610a86278423a400992ba03bc2b880ff0e4e257406d88ab0a6a11a4017800507e21a9c00785eb00c201c400a84750012060c0d1400380060864003c00b000e000c6be8727005e257c6a5800104c2175c63e862902e22f2403b8b7d014a10a4059874d001e00140b58443192229645a980271996007c2a0801d1a1201fa003c00f04c200bc00080050006002c6be85790d4e257c1478d4b0bae31f43148171179201dc5be80a5085202cc3a6816b0886324452c8b530182033c3938673004e332c00f80e5002200144af802f0d4e0a3c1e0832d0016000c00785eb000e257c067816d0a66159402a818f01d61b42003c261005e0004005800512be1a9c1478727004e332c007800315ce05c45be80a50a82007466985eb00c22ed401f8bf304ce18a40b5801f0182033c3398397078235f46a585d718fa2f2403b842901661d342218c9114b22d4c0be888f0082342400c82c50abe19ac57d80650076275c00340119a122bec01f85410f022fcc5da801d011a334c2e780e71706276c07680791a9e02d402f400b92ca000c13085d718fa18a40b88bc900ee257c5be80a5085202cc3a6800f000a05ac2218c9114b22d4c01786a70bd60a3c0678727002e2594002895f005e1a9c147800f0e4e033c2f5806100160044665400b84c231f40b8895f16fa0294007800502d6324452c8965005e1a9c001800b0a82007464282130bd62ed46be8bf319a6006c35c891906e9006e4af88c3000a09844b280030bae31f43148ae702e22f2403b8b7d014a10a4059874d001e05ac2218c9114b22d4c684801900da0a8c0278b82802f25745b3846901b610dc6be8d09199615041348267003e2ed4030801d06de) (ReplayFast.packedGroup 3 0xf0c19f80c30b7e0d141a3865f005a121c146400b93fa1b2c3b0884d0ede0f1a004c02f12be001401a82610002001c0cc8925040624e4018882112121c1c353800f0bd6009439387d10ec900164af8261005e000400381990f1e01ec4618083199635f46848ae702e22df4052842900de000c2eb8c91001e31f40d48d4b176a2ef42a3874d0ebe1464004832f04d2002c45b8b6917e610dc57282b7003e00740728cd30f02039c4ed806901da2e0c57d801900090026000802f000e020c66582610bae324463e8ae702e2257c5be80a5085201bc41086a7051e06643c7807b176a151c3a6875f0a322ef40d48d4b0782)) (q (ReplayFast.packedGroup 2 0xe17081e68003003c00187ef001e259c00085eb11fd0006001800112ce003c3f74001800e000401786a7124a0024007800500061fba004c9630056205c3ba84dd047211dc5204005800200bc1308007124a257c38380030d4e003c2f5808303322424410828f0f1e01ec002803500121c9c13482070016) (ReplayFast.packedGroup 1 0x95f0002000c01c89608003095c000400392be000c4b180390126259c397831b12b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4200400a00000a040006000000004000800088408000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4200400a00000a040006000000004000800088408000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4200400a00000a040006000000004000800088408000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 75, 82, 87, 91, 107, 122, 157, 158, 174, 181, 183, 205, 207, 218, 229, 234] 0x4200400a00000a040006000000004000800088408000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
