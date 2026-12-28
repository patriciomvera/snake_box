import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xea1541a815)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcbd9031e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0x102139) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21b435865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12589a)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbcd722e2)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12c828)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10e1d9)) (.fork (leaf 0x1d21a432849) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720d419825) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x123816)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c6785f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17a2d44e895)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdfdb836e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc4581300)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xfadee25c)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21e434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1422741081d)) (.fork (leaf 0x16a29451825) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc568ab) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d8aa)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x124818)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb7d68236)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d639c728e3)) (.fork (leaf 0x10416f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd219c32863)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x103153) (leaf 0xdc5b124a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39867) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d88a)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x6704e)) (.fork (leaf 0x17a2844e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1151d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd55a3246)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5d64234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722644a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba372)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfbdf03de)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1b235464859)) (.fork (leaf 0xe21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239471865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdedb624c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23a473869)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd8daa248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac568ab)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021f43d85d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc9d8c240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf63ea)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121892)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb024a)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbdd742e6)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5b036)) (.fork (leaf 0x1422744d895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106605262))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd45a1246)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4d62234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b9370)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11f80e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xfb5ef3dc)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x134838))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12681c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc33837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ba2744681d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf7de825a)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xee1cc1b833)) (.fork (leaf 0x10d1a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd7da8248)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12b8a6)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce394718c3)) (.fork (leaf 0x108a0f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de39c578a7)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16626c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac718ab)) (.fork (leaf 0x104a07) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfe5f525e)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220438841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xced96242)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbfd782ee)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x6b056)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc53827) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd5da4346)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x139842))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb6d66234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1722844c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023846f8d1)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf61cc3583b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc758723e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xfcdf225c)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd259d338)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xea5cd252)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdf5b736c)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10a177) (leaf 0x12be50278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12e82c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbbd702de)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf1ddc256)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c1380)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcad8e240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x107147) (leaf 0x121812)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61dc39853) (leaf 0x1368bc))) (.fork (.fork (leaf 0x104139) (leaf 0x1ba354668c5)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x109159) (leaf 0xe5dc4250)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdb5af24a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbd5732e4)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12c8a8)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720d419815) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x123896)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb4561234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe05b924c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e42c839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc4d82302)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x13e26c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe7dc838e)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45582b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdd5b3364)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x79072)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf75e725a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214427849) (leaf 0x124898)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb8569236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b826)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0x10716f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c4578ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13625c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3b47586b)) (.fork (leaf 0x10317b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12f8ae)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043c841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c71863)) (.fork (leaf 0xf61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d239c728e3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xea1cc32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x108153) (leaf 0xdc5b1360)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21dc33837) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbf57723a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x6a054)) (.fork (leaf 0x1422744d81d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd5da4246)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb6565234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e891) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfc5f13e0)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21c434865) (leaf 0x131832))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2b452825) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe9dcc252)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1de1bc35867) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdf5b724c)) (leaf 0x38c398670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21d42a835) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3ac578ab)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xca58d240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f725e)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x760d419823) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043e879) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcd593242)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10a139) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x20238440861)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1161ef)) (.fork (leaf 0x10f18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11d80a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x5d03a)) (.fork (leaf 0x1422744d88d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf45e1258)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd4da2246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0xf21d439865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5563234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe0dba24c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfbdf025c)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1298a2)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12689c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf85e925a)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec35863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc1d833)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744888d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd85a9248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c71867)) (.fork (leaf 0xf21d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb956b236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5)) (.fork (leaf 0x13e2744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xf05d9256)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c437831) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1622bc568ab)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac7186b)) (.fork (leaf 0x10817b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x120890)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf625e)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcf597242)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ea3cc728e3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe75c738c)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x72064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd65a5348)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11b806)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x110a1f)) (.fork (leaf 0x1b22844c889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x202384688a1)) (.fork (leaf 0x10116f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13625449883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1161e9)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758730c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1d21e434865) (leaf 0x105603262))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xd2d9e33a)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xeadce252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b45588d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdfdb824c)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12e8ac)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xde19c27847)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12581a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbc5712e0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x4e01c)) (.fork (leaf 0x1b62744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf25dd256)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x128820)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcb58f240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629c51883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xffdf825e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa64518829485eb0bd43a189ce824f199c0938664860716d42bb430186de28f41b842f79bce10146f442ed9c621314719417f9c8205fc72142818502256a049c6c30d82059200cc01901250ba64e688550ff50b9e4e38217052907760ee89c285cb16e4171c85f104d06d60da89d085c326344c989de85bf0f4c51e83d4852b0a544e342dd90aa20b216dc32f139104fe09f861b139d023e04789c50b3a273214fc9c705960a7a16cc29f138d0b5e24e89d2812327144e6859d01210b5629e891b0cc90b264e4816904ea1d2c3d242bd939e0f3c1eb80690802059a15cc9c302a611640d841478fea051c3fc42b782a60fba156c9c70556082c14d42a582de182c32a8606854707fc14f4291939a1d4c3fa428f853e28dc14c428d8ff62a243fc428b92e624944d842878dfe1c1c4ef428581060aac06c4281911a223c0b242758f621eac0b44271909a215c4ef426d900609b2137c8371062277a136c80702d1099e4e284d1011a095212ec103020a059a12bc7a3139109461a2834302c509360b6836506ae01c2122ce631ce506ce0d98cb8848306cc65b423f836632d211ec1b3196506160c28bcc847706145e5422d830a2f22115c185178d089e0c28bc482af055c5df422582ae2ef2111c1571775087e0ab8bb88403055c5db419b83362e820fec19b173d07ee0cd8b9c83f3066c5cd41f783362e620fac00b172107ce0d48b3a83e306a459c41ef83522cda0e8c1a91669073e0798b188347068c58441cd83462c1a0d2c1a515f506ae0d28af883332bac0d5819915b907060d58ad8837f26f43ad41bd937a18ca0a0c9b7028102464dd80908377215441141b9999633340dac759139906ce6568001195d06c60e989c2835f03d401780fa834f24bc4e180531391068603c8070833f2244449816483372e540b78b9682af2ecc5da8155938605540ab89c50c6227420cbcba314322e920c5cbcf17a2061e0c889c2830b2f040b98bc2817f02fc4e340ef97022dfc5088b5681c7038c5b5400b80162dec5b58185001606740d48b7b01de2cac59d8b4d001606a40798b7b01de2df45b18b6516ae2d2459c81af1651061659f8a0f168103be5b58b21140a2c8a005c1b101de06a459e819d165e069c58f81a3161e062c0c381970336067c0c2800b1ce239bc54f400b80162ab20c2c1851575067e0cf8ac48337066c5694197832e2b8a0c3c18715e5062e0d08b0081df06a40ce80f3034606945a88b53167e2d0459d8b2b165a2c8458d8b0915f603bc0cc818b15b62b7456b8acb021a2b22077caeb01de2b920d8c1a9033a03cc5b38b6916ae06b45a68b3b165a06be58c8b1113fe2c4a0d6cb57167e282c5a041ab83562b1c0b58ac88357062c56541a9966205c4599419d81e6069c58e40f3835206ac0ce819903162bb45778ae715b62b7456b8acb01e62b220d5c1a515f906a60d18b0a834f069c0d281a115fd069e0d18b0c834b2bd40018af683472c0c0b68b048343061c0ce8af0830f065c0c38ae0832f066c0cb8ad08337067c0cd8ac2833f067c0d08e6f1cda2a720d0c00b1555067e0c28ab8833b061c0cc8ade830f065c0c38ace832f066c0cb8ac08337066c0ce8e6d1cd62a6a0cec00b1551066e0c28ab68333061c0c58acc830f065c0c38abe832f065c0cc8e6b1cd22a620ccc00b154d065e0c28ab48317061c55e818b032e399c7328a94832f002c551418b830a2ac20c3c187031639a47338a968317002c5524187956606164dd8aae801726dc55040098012295c005418380122954005417f8012294c005417d8012294400541798012291c0054007801228ec0054005800a27bc0034173800a27b40034171800a27ac0034003800a27a400340018002279c001416f80022794001416d8002278c001416b800227840014169937a26e44ed4167937626dc4ec4165937226f44eb4163936e26ec4ea41619356002a0afc949001505763b9800682b71dbc00341598eda001a0a8c76b000d052e3b38006828f1d9400341458ec6001a09ec761000d04be396800282571cac00141298c92001a093c63f000d049631e8006824717fc001411d8b62001a08bc5a5000d04562b280068227158c00341118a5a000a087c52b00050436294800281e7149c00140f1800e149400240eb800e148c00240e9800e147c00240e7800e147400240e5800e146c00240d18006146400040cf8006145400040bd8006144400040bb8012142400540a98012141c00540a78012141400540a589c60022051c317000902861898004813f0c44002409d861e001204dc30d000902661858004812f0c240024095860e0012043c305000901ce172800080df0b64004406d82e60012035c16f000901a60b6800480cf05ac002406582d20012031c165000901860b1800480bf0584002405d8152001202dc0a500090166051800480af0284002404b813e0012022c09b0009010e04c80048083025c002403f80de000201ec067000900ee0318004806b0184002403180ba0012017c05b000900b602c8004805700bc000402980560002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x7cc1e28e5883e707cc730423f848a08fc1e28e56847f07cc72f417d82fa38641d88e0e82fb05f4711423d847a385c1d88e0c847b05f4710422d845a38541d88e0a845b05f470f422b84560d2c6d4422b82f236d2111c2230696369a111c1791b65087e10f834b1b45087e0bc8dae8373087c11181b919ad088e1e38ce4843f339c67841f983f2087c0dc8cd4843f0f1c67141f999ce33ba0fac1f503f206e466941f9878e33820facce719d906ce0d981f5037233420fac3c719bd06ce6738cea800f06cc00381f51939001e0038caa83af09040eb81f51935075e0038ca883a308fc0e881f5193107460038ca6839b08f40e681f5192d07360038ca48383070411680b31756088a0e0c18b17ad06ae0d5822b043e07e45d441ab83162f5202ac1d103ae0f0c0e681ab038201521c7c38f1392219c4e643598b36023c2c98358872b065c0b28551077d04c626884d307462742096c91b120502b60b7839d026204b2038c16d015a0234038413584be04d41cf8394826f273c201813688c305bc0c4814f0259117e4cb89d11336267415b89c488b7271c15582a288af2094535882c8537271c14b8a2705350c3e4e984a3146e127207ec30f01f9051e0a389cc815705c405544558932274a228c4a313a50fbe1f789d0889f1b644e2444d8db62712225c6d713890dae1b589ca8893000439744478f3e272221fc18309f510f60b885b288731f844e544358ff62732219c7fd139906f60aa81bc85d70004175442f8f4a2722215c7a113910f3e1e789ce884f05bc096436986d2272a1b6c36d13950dbe1b789ca86e70dcc4e5441f82da01c2019c16b006507660ec89c287af0f5c4e743cd879a273a1e9c3d3139d0f461e889ce87ab0f544e743f187e227421fcc3f913a10fde1fb89d087eb0fd44e841d583aa270a12cc25913890ca619489c8883722b44e74419915e273a206c8b1139d101e0c189b086630cc44e44327864e2722202c7f913990fce3fa89cc801300244d943ed92b6274a1f5c8a9139d0fa64b289d287cf25844e943e592ba274a1f1c49b13a50a7614d89c6851f0a744e3428d851e271a0fdc28d139907be0b68576834b101c20689dc816707ec0598b8917022dfc08540b387c607bc05981a516ba2d0c0e881d7078607340d5805503822b544f98ad687c707bc5ab8b5b034a02ce59f80b316810f866b7833d1ae1015602a8ae885db0bb471b43df85da38d20f7c1ef16e90f0e1e18b1483af075c59243dd846a286c11c43db88c211444ee43d99c2224cc70943cb98aa1ba462b43c99ade20246b8432d907e2092168c00502cd07d66498185192107c66318c6518aa315c6248a391881076e68e87b31a3d073e36a89c481a7035450380d2835b117c4e4893f08b627420d4c15307ed06760ed89c2833714d43c141978caa195c0b2418585a2271a0abc37b1012272a079c32d1391038e1f989d081c305ac29740c19a3a0d0468f400b832e0f240c2815703462ec40cd81f1039e002c079819d03522e445bf8b93167e06b40708b3f16fe2c4406040e196322cb40718b3f16fe038459040e396762ca459c8b4f16c6038c5bb41cf839e2d240fa80ef16bd07c60fa80ef03e22d8c5bc800b17250f260c58bda832f2fbc5f683c917ba065a1e4c1a3175a089411d81fd83162f620d1c1fd079207bc5bc81a303e22d921e4cb8f03de2dcc5b58b8d1702284c5bf41ef83462d845af81ad034b06645a241a38332073c5a5419983de0f241e581a3034a01540cc43cb87862c5a1e4c1d7164d0156572805515cd001e64f800719410f1e66c800519b50d2e6d0834b1b3d0ec6703891d1c110bb61768e33074a38c2176c9cf05da38cc1d88e3085db0bb44e943c59ca6060c72a41f39cb6002472e41f1839e2d3c0f981d7033a2caa0e7c1f1078a0f0c0e743c583ae2ca21e1cb11010a2c4a0c5c18b138d06e64e683c3199a332c0dc82ff13a10f0e4e48ccb0eae333212ac255138909f662a827d18ad075e590808f1645074e4e181d300c2075a1e0c53d107e1e0a0a5c9d312ee1aec4b1413d939e052c09e88a8877f16dc298852e877b21ac3af43bb9bce102c6f443b992b6274a12dc25b13890ec625883af874a273a1d5c49f13a50ea64e98997110a256a1d3c87b10fa05920c3c187138d0e964bc84b513a50e8e3aa87fc873f280411b439584be04d411c42638976098c11a405580aa270a1c9c9cf088a0e8c1e74391939e0e6c1e883838802100c0b340b5816a02dc0b143818f721f0c0b4437193961f7c54287e086cf1f6c4e543659156273a1b1c26102cd0d8604180d485bf379c46a8de8846708cc4fd8236826f04dc16f435f938e0b2c1aec177051d0d6e1fc8a1f07e50d6607f8169000a09721abc6b10d5a277a1a9c6af0d6a277a15cc9971336274415c89c4869f16ec41242ed9c6238cc176897d13950d2e42d89cc867b205440781688673224448043358fee2732199c889110e0592195c32b13910cbe6058c20864731541328c5686331f8c4e543178ffa299c3fd4297852e271a18ac2cb01fd05f670d817d1c390b9641f82e486270b1c07f42e7938e0b141734311939a2164146430f940603e2186cd3f1aa905e66d581791b590c1671e830486170b2c07c4309948a1282183c9c908ba0caa0bfc17f1c8d0c160bf8e4486030c044e54299938e)) (q (ReplayFast.packedGroup 6 0x145c24d42238a26088a115c5131b2208aa2d8c5171b7916be28b8dbe85eb1d0417a89ca8b5b041401c80dc8b57271c163845a885b10b448e89028b53170441145a7831206340b145a58a2a27322d1c9d10b43054c12c459f832606540b1459d8646318a2cbc6fd0df605a206dc0db13e203622cac09d02cd163e62a827b18ad16364e5808309860da22c5c593066916264e382ab053516165c085ed16fd160e4e3818f058a0a3a298c5310b031c14332457f938e0b1c058829c8af70154280820117e515e643c83e88aef20d441245258a4a273211cc07d04c208e22bac9c3058a054c0ce451d8986147210cc6bb138a08642b9c2c505b115c66888cf319f515be60286ae8adb34a467984b48acb05fc1e283050ac9073e2258a7d039d15ae48d85088ad31b942c7844e8ac7235420a89d088db244c484400b8a0211b42b48bf10ace158c00545698382002a2b3c1e517b9145e6db83b71b7114065d1813f17490f661ec89d10a02270a27ec4fd0a2e272a2b2ce5103e5158e0d180b28ac302dc157803701a9157e6848d1088cf23ac474816888b3119c22c89028abb0e141c389dc8ab7063c0c889008ab3210422b44fb938e02c427d455789aa10aa2aac46708b224222a9cb8102162dfa05cc0b91049153e2e085c302c90a960b283330c520a9208ac8350229030e06680c306d5153643c896688a3266c4d484508a9305940cb860b0225151e4e9899b07cd151647e83ec8a83271c0c782cb0531056e4e180511386118c0a9818d036105160ad8145066914fe051837f02cd1446288878a8a730cdc0b3453788822772283c9c7058a141a299c9cd133614be2cd83f28a3b020c28e452d9bb637b20f5cc0503d6301a0d5cc550de6315a0cccbf3073d03be0cc80ef035508fe2a1853d01a9015611f854300a914ae67d8d108a5330143558c068a4f379c4758de8806b036401a80d483cb30140f28c0681c727440718a3f07ed149640385910809148e6e48dda8a431bd40b4451f985630ca28ec13b0461146e62a86f518ad146609d83d4842b119c4e141158e820452109c213042a058a215c2070412058a12bc9c908562a1c12b451799760bd465e4515932e135c4e8450b8a162732289cd930712365227eccbb0e8232f21ffc3ff09f9045e219811707e50a9e15882a713b9144652e87888a1f0b2c07a450d9ace35ea283c18f05290ace28382b3138d142e285826d0809142e4e68a670b261382089c665022619aa284c1971201141e53686668a0b37346ef8df08a07055c0b345019c22119c70944ff834a059a27dc4fb138d13f61fe89dc89f70abc1af44f98e9e1cd443d844889ef1b940b4445388a6274227acc33189113ce35986628567198c33482b3030e0a32278c53b09df246c271c78515061e1a098c1170b2604c44e2445387fa114c1fb44e1939a09b40b4874b0865137e489873f022b1e0c08a878a89bb274c10584db89660f8a263c9c7054e0afc14643af898e0eba0d6c1ad08ba111a070c53501c113661ce839b02c5135601b8360876f22544e983b7111627420acc41902b20d92269c73508910e961d284ad07cd109e4bb83e4876b12cc1d283e486c30ad41b042eb85e20baa0a6c14d084d078e1da83b302c507860f081e302cd1316041836a894b12b4252435b86b627421d2c3a5098a273a1c4c389108e272a1b3ca5b0a86210441a80d50106272a145c9cb106a0d9a0c1c83d03061c1c14540d781ba27f406b44cf80fe0362265cdc71bb1087e6dd8d97043d13066b98d84897f35246b244b99a92357a25bcd231a6d12d667b8d0c839b33dc68941b3839a06ca258cc5b18e112ae62d8c768953089c622446b985e31121dfcc2f189508061008c208317062c5fe43b197c62ff21d1c18b17ed0e7e5f18bf686070bb41df8c5c85db089c1d88c46844f089c1d18c30844f08041cf8c22840306841138c0c8343062c1008bf8802705b400982510341062e0fb818b17c90a0e2be816d0d7e165c1814245935a2082120c4f5050506660cc846a835706645b781ab048a2e1a0fbc19903ee09045b8417d82fa0bb21e1c3c305d90f7e0be83de894f0f0c1ef44a39bc637da250cde51be9127e6f18df4893b37046e9449b9b82374224ccd8f0455124e6b58d80891735b46bf44899ad635fa241cd3f1aad120668c8d2e88fb346c697447b9a3634c223cc1b91a05001e63e800688ef31fc003447598a6319a239cc5118cd11c66298c6888df30a461d400b80163062236c00b182d11ae5b781f6833311ac0cc8b4688d72d0c5ae41f39c9607ca11dce4903e508967258e4e83fb392472740b3816630020e0c0b317fd002e059800b1805068e0e08be6816711ac0fe823b044a02cc0d18bae88d707045f5446583822fa20f9ce4d03e505fe71f817e85db38bc17643df9c5a0bb21e3ce2b07bd0f1671483de82fb38140be43c39c0605f211ece0104790d2e6ff823c845b37ec116422b9b3a08aa111cd9b044505e66cc8179069636920bcc1791b6106e666481b883f3331c0fc41f5998a07d20d9ccc10365001e647800683af32340eb41d1991607420e6cc8703990efe62183b1985a0e8e60f839f9812089e5fa820183162f820fbcb850355062e122818b044e08045d38b8303ed062e0c58bd2848b2db4120cb4316b1015656b8054847f2b5402a41f3847e) (ReplayFast.packedGroup 6 0x198a33ec13b0c95176e68385db1a1119ee4e6867b13a238e44d28e3a8cf738e426b8e3a83e3313c0f84307836a04bc0df427b860e2722135c6e904d6271213bc27b04ee059a0bdc17b138519e660d820d183916764e28c41189a1672106c20d138d19de68e87b91a3d0f4e1eb8a1b07a519d61b183dc8a0b35ec28246738bba377a338c4b50cdf12c40d9421f8972087a134cc5504d2315a336c2c5138d13fe3358b6b0aa60682224c44902c9096e1b1825a83ef19ac0fb84fe8cd72cfc05f8b408c8f30d462486468b0b16dc68a45058446141228cc9cf088a14620fbc1f701de16145b54663939620d418c42bd939e059c17982bc8cbb041401c465b83a2317c63a4497892e124414b465980d6059a329c54f0be90a8e4e382a9054511a632983ec83a311a40e841b388d206ca0ebc46903ad11de2348476800f11a4003465394fe0fa21ffc5b907fd19462dc883f105d193e4428639925e2422287c83f069e18e44124507938e13b428340398072035a118c0530a1d01ee09d82a9085601ec11843d5939e04e420183d48c9b0f246ad451f98c607c41e5851e8c97130c11845838826158c0b34507938e160c50485068c9330143598c068c8f0c8c62f42df9bda37bc16f8dc5099517862a785e08183347468f80c10a7114963368a5d0cd5138629284e08c8b00140b446438b262712320c215125e0ada31fc9c703220b9a31dc08b01f50cc641a845681e7272419889f701e515de1a189cb0c7615da1c0cd1d0702347a31ec9c908c6014c193463b892e124405f8589138518e62de819e8c6718cc4e846378b86188a319c463056d18c6130807d0c0918be4e988790a1118b6373844e88d3320c15d8c80816702cc5f98bfa842b11a410a89c9125e2742315c7b3066e2722314ca2f045d0d9e3c383670f150ed61da84c310f2273a2e7c8351082173c04e836a856f274426882b689b7274c12884da8103059c1b18081015717ec02c8041015500f64848a7911fd00be017803d03a9189e6b38ddf1af6088c2ee444d830a0b1422641b5836a2732312c0830461188e42c88228b5f315413b8c568a1325d424e4475922a1422238c47508e2315462b8c4d188228e461f457385560d9a27ec2ab04160a820b0c36502c2106a24ec9d307ca2a041f4449b938e063c2b9446182661182115c22b093907d6115849a83a307440fa41c18382304a059c0b3182912762d7849c83f316bc6e741b983f213f40dc8d048bbf07e468045b783f233fa234c4691385135e4e689a909ae27122d1c9d3041a16da262c9cb0986131228ac99b138a265c28a85a28af315e44e945698ad227120d4c9d109a206a2009c00d00250a9606882a48777379c6f483bb0bbd0a3e14789c68adf15bc60343b186060ec2310c1850519187e08182848c3b20e42dc8828839f073c4e2461b932e0fa207bc2cb01ed185e4e984ed07c50c5e18b89cc8447362c111461580a200ca307c60f13a5184643c897507d1183e4bd860d8d76151a304c88513a5180e4d1860313a1181e1e883d7027e2474332460584160aac11a46039352266c187839913a50c560268314854b033c05e86b705491196232849a8c03150c06e45ff85be27422fbc5f7139a0f244e540fb81f627dc07f40418082011411a45b19aee05e62d88d8702f10d4e6028353180d07b660281ed180d17f6029830a80b3016402e82348bf7012c02d82348bf30e3c0268859061517de6b7837f1ae117d642f88228be734243cd8d068be3076c4e445db9a3a290c68f433f86760cfc4ee44c18f660cfc4e4421f8982087a07bc05301ed15f64e1818f0bb50ffe42f81ef907220ba090c5bb0afa1ae40f7411b87fe046c0908382846f08c402b82368a7f35bc29f8d708bdf271461f83cb0bdb312462f45818a7a160227fcb5709fd14161a585af0a0917ae0dd8a6905b917a64168a691045179e42a89c886c7097c1b145e581620a1229bc3ef01320fda0f7c59903dd06960838109034a097214ac4430a6d07c663281f1187e3122147c28f14120a522f0c8591045098e0ff8262835706ac28d81688bbf10444ee45979072209217fcc550b2e315a0dac2ff036917762d78dcc8bb711740d84413882623544e845d993960bcc1b9428b8106021414545d781ea281c07b45d5811e0fca2e7c841106a0dba2e6c85507e50dce4e5837313fa0db2183c053060d03f642088248093012407e45cb826608c22e4c9c303b227d40ce45c7908220d41b545c585a606c22dfc873132e259a021c0f9008603d22dbc99907d916d641f882680cf08c403382348a2f041c08489dc8a27186448a86648a03016c025822e8503274c4cc828085ff1d5c17f89c889ff154c0fb449989660daa1ecc841071e20b2030c9d107de0fe403084fe87870f641e144658a26126210fc5170a26087a116c3d9045905e628981788607140423241b389fa06ca0fac4fd03e901562808055060631da0fcc4fd03f111e627e8478838314040e041a38a02068a0c5c0550a02062a059c501016512a6280805509510bb6280805505d90e8e02a8501074516ce02a8501060631c2100c50100aa08020d0c50100aa06820fbc50100aa07da077c50100aa03ba113c50100aa089c625446f801611ba253c3d9094d05f61ec817c87bf0f641ef423d87b208f21a5c3d90695127628b849c8937))) (q (q (ReplayFast.packedGroup 6 0x1c2e17883d0807b221401e4031833a00c40d8436d86da240a12dc25b138901c603c80708553273442a89970eaa045a01ec92f007904d60ff82a9026909864e8846309b20982383c0ff01f22734047838f13360fca312c2ab0966082c31246ff9ae235bc37f87070e091c2610584b300cd1c16406881313bd107612e81a508391b161e48d44898327442608166844f089c2b2468b939a215418b45d58baa03fa323cd7902f1160e42c8290872701fc06d4305939e04ec1c942df9baa372c6ed82df1be60c1216bc2d713a515fe48987828a3f240c1b6ca9112010d764e382af06b90176619859d189e147a02bc05d00ae0db2070c1650a9e038229cc2a701ad137627683e6844f07dc1818bfb0d4630d4113864700a90e8e48a8900811b023436241f396d6154c1d141eb939a21640f941e7980a301c4e181eb03cd12ae4e984ed09b90cbe4e382ab03fe15fa176cb5716d6154c23b405583ee0c0c5fd86a3073e0cbc3458c2b05da01542c184aa8683040c12e834105f60ca216bc4d105ad13061c1841d85f60fe2201c13908060f42055c09b015509864e8826106c60e0c17d84c084f703e413d825c86830d0429c4417882e107428b470384ba059c04480fa84f71c0c13d432b86561c0e04a83268dfb051c27b45158a2a2732057c1b50f2e0c9a019c0af006518464e983e507d2083428a455f861a1222208c5290c9205a2055c3630156059a0f3c1e702cd0d964e7891510f20d92205c41108162772296c61113a501a6034822e898327440a983f488970ea44e840cd819a019a19dc9d11bae0bdc29642c380a6130419d82c287f713240a4840f07f50c960a483f483bf05240ef432180fa03720cdc19b074d04a619083251a3a157a055c07d015504960928129089509564e284d102a609522d0c9c509a216822f6cc330bda15920ccc3b103321a3227ec4ed016213f231dc1b507e5097e081863a81e727440a4840301c5026e12f86fc810f021c04d80f28e0314f448d87828dfb04e411944fd831e0b2c27e46fb98be075a37cc3b711fd1b9e2db86e68def2d5c27f46f59a56120a378c47709520f2c33743c7878e0e7a377c9c91a0e076c34946cd818205c41c041f38b3610120bfc17f03e50cd62028a87066908ee2ef8d1484371b341c04071843601c20fec1fd047517be2f785648ddb161c2c9843c8dd7293c1f146e981de0e7a373cd150ce334ac347461d9ab212e2265cb6b0c3a2d5a11ac4b3010608d2116cdcb1bb637cc1a5817d02fe07cc338822d1bda37bc17b8dc309951ac6679854c8d1730ac61983bf0d6116ce6b48d7a8abf157c1084009934200222a6c1cd04221a440ed8d09096911de61582ed0cde160c2d942678436099a169c8070869099e4e282d304cd09ce62a8c5704fa09ca03dc99b0a99005600a800d00f511861ce820708c106e623b81b8800f001c0dc447988ee11e2112c00708f105fe0bf822483fb05fc0fe44838d16120a370c68b1aa51a3e3458d508383070434740b381661a3a0ebcc7b03ad1a36608868c8c0f0f5c30344b18962274a344c85513920e3c029832a828304fc0a041bf836a06fa323c6470d111a0602e8680896312cc128830e836712c40d945059ace1412161c51705862772024c105009101de03b80708dbf35ec6ac8d668b6716cc0d944218842379a363c255008a0962323c6c70c8d07466ac8d6280ab01540e846dd906a216441445bb8b761b6e2de81648db321542f4469590b21a5236bc32f077d12c6254832309611b5641a882c860b0d2c18246919a521a42363c6c718bd0f1e5b580ee860b05f4116817f078e089418281f287af273c1eb8a1707a11b3e418884f10591b360b980c08d8f0f2c62046c38d8606ca362c2d301e907e60fc8dde8d871a7425846bd848a1d72359cd1104211ac6344832318bd047e08f811a8d5f24741e942a3858a0a8a352cc7903ad1a8e607868c8d43240c54688fe8a13274c43c85088423349c348420f841e08440b145ab938e02c42d54421884237a234fc32f18691a76197846a8d3708b4338c3c7060912de33884b68d3333f468846979a4e1a446a643379a3a0cdc68f456d8ada1a420d5c277000a06aa344cc350d11108e2ee8e2708451a2661f85ef18921a222b2cc7503a1108e6ef8df106961592210c4210846059a161c2c301f11a5641a882e8d2712d425b467b8e0e101a2d1c6b70d720592135cc5504d6315a1cac20b03fe168c4e2416b82d60e521e9c3d3139d13864e6886509c1162e4e688070b1506160c2828e8adb342467e8d110ad9002643480088b4b169426883e884ef315413b8c568cf305c40b442df93a237546ed82de878b0f14182466b8b722164415461d90b218722bdc6790cd615ea25bcd33096d0156335867900a9120e6998482861b34cc186418b8cd6062a254c66b0cf212a2176c66b0cf20bb21d1c66b074516ce33586790b65080633586790401068633581a081df19ac077432f8cf20cba113c6790cd6089a237c67908dd002e33c800b185230f20bfc67b02fd0c1633d83048d2334cc69d468f8cf2309a346c67918491a2e6998d3c89ef1b8c27b45658cf60f7c2b24583864630fa233c58302e2119a344cc61185611aa343c58307e109ce13989dc895712ac0e846858266192a341c91310f22402340c0a30cff01b40b346638e7e) (ReplayFast.packedGroup 6 0xaf61ea82bc8933020c24c425384d630ac02e424f99f61d1207ac24f04a603d2303c2f50c0d14be4e688650a5d073667e81cc80db27441f88a4f07e901a603680688be3248c4c2883d0cf5109e21389d2853b271c16c8a29053914e628b80b10a71030606085f08bb71bd42ed84828edf103c34e476d8ce21a3c2edc5db1a2100ee01d802d03a91dae1d189ce8cd720fc335468791721a1a1cbc9cf072e0f4a0fbc1f70d1a2fcc1cf47698dae196c2b2876786461d420bcc1790d1635da3b2c1a317ba0ad423447638d46159c077476190a220cc417475f8d3a159c23542d3939a1644169457d93860b2c2be475b8d4a1caa2cec6910b391d6642a89cc8eaf1cfc41a878a8ea721544114751987e1a723a6c53d107e1e123a5cc490df503be077868d17e61ba2390c46f0e41001e2bd869108e209ac00347498af61a44238859d000d107620e89d083171ce40c5468f9a5a1a3a370cd2d0dc1120e69684828bbf34ac370447b8bbe11ea3a3c5df1a2d16de2db847a8e8b16dc68b41d798c2075a2b2cc610ac91c966268c648383070461b400b8382002a059c0b3186d1a460598c388af702cc00543bf8af60efa235c57b08d50ec62bd8c3483ef07dc1d8430383ee0c0a077c0ef076111262248164808b01144e246638cc6270a0abc157139518a634889cc88d31c944e3440988122732223c0f1088d05d61068628815b05d4056443d88d2274a093c5930879005e1db8126801f003c00b40d1819e034211bcbfb046e1a8a3a1c2c508b51c862388720800f1a9400347218e42001a3a0c91b12011cee4e28c41064611ca39cc0ef060517564e28c4106461bb2135c9c5187e0f2c376423784d61c643248236829f0704615800b186e11c2056c14f01590e261c480d8864f0c9c4e440cd81f20e3c2ea40c584ba0314066408d80a60232385c7870f0a0bd42e343cf8e16273a04fc09f079d1cde011801b05560d8c03e81ff07b9097e05882c704bd1b9605880488c8319044e1419981de2f740cc46918b3621641f946678a76199a2c3c9c70162150221ec5870dca201c21e44139bce37a44748413081d192e041864a840b274c2578399040a0b5a189c0b104ba0c4a25ac2110d22176c25a47318cde1cbe38c864903550ace29d82b28b8b270c02984630b891cb64e882fd0c650cf619e89cc8de71bcc13289c48afb270c029857c8e5711ec67985b68e5327342dc88590b6905ae448816a8e4f0bd43c1416b833e224c0b5472582ee0a7a391c88507291c8602e86a48e2320fc1a740998e22046a022c9c313a206a415b8099008909a61348d6e8b9b27343aa85cc88fb274417d8401099d036e1c783d90bd2036a23dc47b08fa176c68a432780a61174193439f83ee0e7a2e2c9c302a6171238fcbfb0d450bfe17f89ce8137130c04d441f80f2107a28ec023004a007c4e784ad0a390b965b582e516ad1c1642a874f07e511263a4873108911bb66268c628d670e9c1d1467988c61bb231ec9c70161106e4e48d0703b61aca101c9d3042e080a207c6490cf101164e281530062168412a80450cc5044608889d2881b272417e863c8813166c42c81468363270c02989c3029e118c0d8420393a6134410140f7808217ec07b439393923424060848085ff1034538841a85a3244c1b640898112274a01fc1e3007e0952134c7051ae108de13482d105fd06960d28409081e145a107c84108ad04de09b81d300460e4a00bc133002e083c25782368ddb054c1f84185830a073a0b4c4f704da1bb40b4419d938606744fc81dc8b0727342cd89a30b051bae375819706d91bae44389088cf314a433c81e68cdb24042d4c5a9033d10fe0c389c30cda0b62158c2b1087d022643c8088866b0cd44e6468b87c2000c08d46638cb205240b3465190be194224ac8550da9111e4e6826d0e961a2a1d4c4031336080a1b4c0830e1102264bb83e480eb01d4044841e83a704dc281415785e6055c1b441ad93a612b41cc82d6824f083424a4111932e186c53f83ec821f271c155842b05b1043649788550cc61bac4e289c70eaa265c08881bb105a043c08687a9088e1ec43bd8127031e270a093c9c3059606b402981d30e3a0fcc4e380b106b2049c14683a8824f0aec15781268e3b083415586288223215408888228cc72214411892f0cc51bae42a892f065e22144118663822223fa30ec1790c3a35e224ac49507d918a605f82d8865f271c1978a290b55052e4e9887902950eae4e986eb075514764e783990a05146e41185e9105a02fc42083928a07273c0b383830a050e4e12e839302cd135e15a851c847307fc15582388807135c4e889a513990d06191851b138907060e08c050166068c5ee8a2b180d089e1a089c884030804113419b951a066a068c0d10c510b7e20189ce845b08b416f44558cc6272a184c2151289080e4e9830908a901c61a28070815f0e3c0574077840601da004c71b0011046e08d8d6e8c37186c4e94719803e006c0f34717804a00840f3471393a6024c14044c585e21312297c9cd134614ba388c17307c11c3e54783ec8cb306740188658860b273c26189cf05e20c12267c9d107f228841fa41198232133a314c19712361c3a281c2f307ad047e09d84c30c5219f208dcd710bee140a08cc11b023e04641c144cf8072133c1c1470f8c161602386c103099d)) (q (ReplayFast.packedGroup 6 0x2d5c1d885ef19e633ec0c6818904a230fc4e2854d05662d5c61f89c5122a271c058855318da1e4c5f9870b0de2150c11f81ed070a14e2159cd091a220cdc5f942a79a9a108c6f38de9034a225c06b83890a861e0a10fc2ab138d08164e380b105960ab20bec9c7059602c40be82ab051905f64e68dd71ab2360c03a89cf138e06445f98d4518da2dac39c84fb17ba03bc348826b0d4a001c346830d1a0e30fc4e289150c32370c6fc85530b022d5c1d885ef0ef2124c2328cf319f6106c6a68d6308461c146f38de90a4e104c11185630d161bc433985b10dde128c10f4075938e0b2c058807505560a32095c813067a20341ab82b280eb271c03a891b03220db203ac9cd138e0b2c058807505560a32094cd6f1ae20ddc1be82a6824315540224075882a01d424389c709ca13a44e88399139602c409082750bfa0e3c2f487750bc904864e384150512064403a84871b0627441cc82f71bae272c6fc8d4516d61ce427d8bdd01de1a4423882cb0162154c63689c910aa17ac3bb877516ae1c341d881f10d4a06e4346830d19e61b9c48d81830d0604b422c8dc517e624d43c3848b08ca127c0908cfb083635342d982230ce637c41a5817d02fe1a6c19d8dc90b6235646b14121876227442f7820102a614dc0f34075938e0b2c058807505560a3203ac4071396271c4e88399095a356420a8d8309ca13a451b82f71bae37e46a28b6b0e7213ec5ee80ef0d2211c42a98c6d0312063467982511236089410281ad061e156c35289c5187e13242db83cb061a01d46a28b6b0e7213ec5ee80ef0d2211c463689c713a233cc11289cb0312063412882050d4a16dc1868415146e06b44e283cb095a0e6418784c9187e064448d89030ab60a246ac8d8309d20bdc6eb8df90162154c3c98bf30e9a2d5c1d885ef0eda33ec20e86b11a9a108c6e288a106cd01d668480d116ae0ec42f7876d19f6124c09089d108c60b2c0588d110422347468f838100360b0c094831f05d6169c03a870307060c92090cd4d1ac61c14111822b093e1a1c0bf861f069637c40fc85b10c8e35bc6b885f70972205410d8693083a2fca068c0d1107e0484380882502561b6a20ecb57139613ec5ee89c70162154c5b58c6d0cde1bc420e8c05180e07b40f4855c880f271c16580b1080e0aac14644079a8a31b45b5873909f62f7407789d11396271c20a8a370312063412881ad000e1a4410286a50d1a0c342568399061e13244e481910eee35646c184e905ee375c6fc82cb0162154c48d812d0ab62fcc49a86e919e61b9c2498407139603bc34f83b1180a301c0f68b5703d215743ce83c0880f17bc67d841b1a9a358c21187051b8a088c44e822b093e1a1c0bf861f069637c40fc85b10f0e1bfc41e84068f3b0bd424c478784d21bfc1f086ad056510564e380b105960ab20bccdd713a237c46f98de71bd2149c6ed841502f1149623285248ebf088c28dcdc5139e27446eb82f70ebd05a60b9816883c30084011851a83bf07840ef81668eab121c07946078c0e1e1a297c7550a5d1e6e08b85288acf159c38f47978c3e05fa3cacd4d0847124c6b184650e0a108a0c5c0ef0ace062a211c49f0446108a3c8c3f502921e42180c9cb00fe0dfc180479182ce0dec2ec478f85e20dca3afc4a10845149628685248a0b14141e2472d8946128417b8dd48d4f3724396468d9a0e27240ed84808af7124c6b184650af6149624f8223094e19cc0bf8df106960f121f0c3e10d4e14922eecbfb0d1912862ee84a08e5b17746f047059ad235f2249cd67092515ee6b38d7c88e715ec239446f88de11ca238c57b08e1002e00584708d4711bc23844a79c4a129a1efce2507bd0f1671283c48d0f389c253463b9c4e0f7a30fce27078912a6201868680f71aec03d44998932272a158c4e705610efe1d883be888f1c144e640e981d2111a1d8c1f70761033631d83f6808f041402380cc81e7274423180f2883b154c5b58b57139612a424c861f05e6079a0c5c18b0d4509d64e881a508c610740a480e284af272413a82568d530c3424543b393a20ecc39646a787c21a9c35446c399e61b0a217c9c910ca10ba31dc4030c76133a13dc38f10aa09ea316c9c5132218b2279c53b09e5099e4e2815304cd1d2e4e881e30e5a058a320c0f1013112f61db847c815b08740564443938a30fc1e5874a84af272412b842f036a1902158c443097a0e1c158473b80161cea171c84105c51b9e67989c91a0e076c37341f38aa62dac0f9875e8edf1dbc33746c399f6106a322cc3f0d8514a629486490c891e264898756845b341c4e4823b0f11087e10f822c8f1b315c3798c548703009401180c081e30394073838081d703ac07883808037006c00e80c08f13076c33847818596271a322c64503cd19de38c80988b9b268c2cc85cc866f084425a8677066e103c378477d896a35323b1cbfb0ec51d16620874513891dee6a286708983084437040f381e61302102c20504a51aa635483e080f725dc03d477984761dc23b6ccfb0c251d1634f87448daf1a7c36b46a98d5209a2309c7470ed9149630985248eef24a448889028117022c08180fe8eeb21044164515938a0d8c28a4397939e0e0c1cb4773938a310419186c282f305e46e447718ae21a3a2f6c3230bd91d16624867b8646196a266c4cd09922772190c1030641) (ReplayFast.packedGroup 6 0x584135815f0d4a1cac1868cf3025203944d087ed06a635c434f84890bde11943bc8cfb0a1a3444111867309461a1c0bf861f069637c40bc8de70a4e358c2b186cd0d2d03964e6859b139627440f581cf024604940aa81bd081618d41bb8245103e039423382cb006104a638a871b13bd046603a89cd10b2000c4e384ed008a273c48a81910159039e2e18822815b208c48085c10b860e9a022c075139a216436a8009138e02b44e282c5000628dc4e884630732095404782b7036a13b403a89cd10b20fcc02289cb095a0e640c88189031a094416b891b12ae2402056c075139a216436a89c70012274407380ad0006272c1578177095a13942748075139a216423188230cd6156405f835d0c420b1408c81230c06094401b8360824727342cd8629039e06d40aa806c81cf039c05f89cd00ea216441140e7938e039c16589c7000628dc15582d882171acc29a851281cf272c25689d10732271c00184ed146e01d44e68859001206440c48a27031a0a4c12886031236039c2ad890305ae27342cd8859104607ac2048629105a17042e1812f0f320c1c419883d0b4605943ae8123048a18b40e7844f0ad2207c38d86e30255000e0018075139a042c05f86dc821705a42c4400382d200244e3810b02d2271c4e58003068a0d0c2d389c705960a3a085c9c5058a0ecc08580b50b11000e00189cf02d227344e589d100f612cc1d54003938e05a40b7828f057e0b3416289cd00ea166c4e58859001227442318399095a12941d483e30992061435d853302aa08140da800300da04a41fe855c82df273403a89cb02d227440b789cf00f612cc1d5416f938e063c0c681890322272c42c817d0c6e246c2d4890082d3082c4e34129939627444e68399095a114431481eb036a0c041c1879081cf18dc33640e19b86148a004c9c9001224bc4e68075138e246c0f189c5042e141c0a286ea801313ec03a8bdd025227244e6849500ea27244e681ad0a961ec4217874f01c2246c29d8785106620f443280e501ce0874004859b13a2271c0b484ed028a194c0cb856b0c16048c334812706ae095c3164169938e02c403a89cd12360a6c15d81450bea170c2a441299a0e27240ed8cf318da271c4e282170a0e2fcc39d822509020b144e88255011e37e426881530346246c4e688651ab202c43288b5703ee167435285850dea080c2748d83092a05142fa89cb1a8a170c37381a90926273c6e28465073212b4229816f0002087c0c3843f008a04a42aa850d02d21d7a10fc9d1138a134410b82c508b219b4022830f068a169a0b7c5c313a227142688217058a065c2a784590cda05bc022830f031a0942101c9d109a2054c4e382170a0e246c4e682e70c7e156c22c812707de06d41f98957040612544e541ad9a8a01d44e689c90012166c5ee81a31bae27440ed8cf310ca341c6ac8c6d138e19445ab81f70d2211c41128481061a087c2768df91b0605142fa882d17e6170c41e8833073e06a44e78dc505ee06b435d85a3088e2644369835304d61a7c35285ef0dce08c20d6c9cb139a27244e3821f09da01d40a285f50b8606a44e784ad13a20bdc6e2865116ae2f745f9839f10ca20b4419883d1b0637e46a28d0703b633cc63681a303ee1a44238822509020c34058821d0012375c6ac81ad09220d141a185a7047e26441a9869f03e21a9437384231a9a1b0c3a185ee847f27444e681450bea170c0d489cf0732166c48d8865088e10241f9856b0ca6065c27b81b50246116415b844e835b27340a285f50b8606a44e7859b0c06111c204856b0ca613dc0b48123035a113a118c6c30f2906a627c81a8843f271c058821d05560a6a070c6b90d6e168c0cb855101c1087610589c6840b1bf42264009926a00220f1c52f139906a60cb86b282d318dc0cf41458b821d4a093c3b707321daa085c9c7031208741474075938e0b2c058807505560a3203ac9c7021613b403a81910243246c28f410b938e0b2c05882ac80eb04844e382cb01622744155828d0312063410282ad09ca13a427e8df91b06118c029807516d61ce427d8bdd01de1a44238855318da27346ac83c919e6246c41a84950daa08942ad8d09071e0edc06882310bfa010c5ab808f0216069413a83b1024e078c0d4840303e2086c2f78443090233ec11d85db1a22122410885df0a1a088c115851b09be1d5c0a28169044d08164e889c504ce1d2a0f1c053090e09d41ad81b50e0d05f625682510755048603a89c9092a2732061c9d102a613440d485370cfd01d603a84fd138d01d64e382cb016201d44e7861902fa25dc43c836505ea030c03d89cc81872714102828d05ce123c248847f0186048401e89c9139a17f407d85bf132e0e3c04786bf052211d2090c9c5042e0b2c090417d82fa16ac03a89cf03c6271c0c882d08243274448a8120840b21e448a855b138d078e0be85ab02fa274426889cb00e2271c0c4818d03c612c20bec9c7059602c40be82ab051905f60be8075139e271c0c882d082fb271c16580b1043e0a340c68189032235641028d8309ca13a40be8dd713a231b45b5873909f62f74077869104d61a940038075139e245430c8dc31bf235144e58553120616042ad8b57076e0ec42f7847b061a12cc2588083099233cc3b682a718da13ec5ee855316d6186448a89c7059602c414681910b02)))) (q (q (q (ReplayFast.packedGroup 6 0x274c4e886bb138e0abc04482dd037617ac4cd80e5108202fc1d2865d026e06dc1b04031873e0b943744007800e000c04589cc800f03c44e680e7139e245400383b7138e156c4e88153058a000c4e989770c321064023846307ca083435d843d0c22169401886c709520bec33140f181ce000c4e989cf12ee001c1db89c50d760f92073c9d1000e29241cd804708c60edc00189c701ce0b140a989cd00f210f420183f105f6246c2ad815b0062084c363866304b1039e00383b70006271403c89cc808f271c4e48007076e246c2ad80e7138e011c162891b000e0edc4e8855b073a0e6c05a845a81cf273c4e6800313a6271c0dd8089017e0aac10c40e593a60edc4cd843c808f000c4e28007076e01e44e640078006001c04589cc800f2744003800313a6273c4bb8879122a011c4e3843d084e1274201820d138a0b140a982590d8e155429b865881a321e41d140cd9b9237c419d83df047a0f140bf407993a6266c21e406d8dd20e7c5b583ff16ad001e02385ab0006273404589d1000e118c17b8dd713a6360c6ac8bdd034631b44e389c5187e0f2c35d860f1336052c07284731396351421e83a51b8a22444498cf301a2246c1128b5700da07dc5b586910aa602c41658053076209ac2f786a508f633ec3b6830d00f223f42a080cd087610a441683d504f501e62498465093e2f746fc857b094e35340bf86b1078a0d2c6f88673044614346b78d71101e0dec20786f117e5001e02389c70162001c162845a800f2f740d189cd0006274c4e486d916ae07dc348885510460b744e380b10116274417b8dd71b0631b44e2800704d6183c4cd814b01ca1a946a2843d1b8a1a3418688911126153c5b58553076217bc679891b00f237e447e80cd8ae61b2c364866480f3341c6ac80791399030e5b58553077d026616581b08117274c442811080f333ec1168d11092615ec2328d4d093e0844253801b01e205fc04c8504808f246c4e38191031e000c4e9836d13a2240c10a8683139e1d044498339139a039c023860f106a271405c81530116097c36a838f009202341c180c30b4d011e073800313a627346ac891b138e06440c7836d13a21a0c4e782f71bae240c10a8dc50e82224c19c8df917ba068c6368d45008e342403c847d1b06143c0368b5716d6097c27f81f70aa6079c34883b108e207c435281b90e560c3408589c7000606440c78df913a6246c48186831b8a0db46eb89d1139e0bdc6a2804701ce01e44e68d830e82143c5ab8339112601b45b58bdd0aa602c410a847d04be079c0d181f70d220ec40f8847118da1a940dc872b061a34246ac8cf30b0a044c02989d102a6006c10d80f30706164c07a838f0199044e338857b1a9a08446888cfb04022fca085cc410e8a1de42bd8d4d0ada06cc5f940c385fa0fd2045c54f0d2901e66848d450006274c4e68d591236271c0c8818f06da274434189cf05ee375c6e2874111260ce46fc8bdd034631b44e28c3f01ca360c2878b5703ee1a44003826b0d4a1cac186806d16d6154c1d885ef0ef2124c2bd84651a9a127c2b684a702fe0f141a586cb0d9237c4089867304462fcc28686770de101b62a78622808f35144e580e70006274c4e68d591236271c0c8818f06da274434189cf05ee375c48182151b8a1d044498339030637e45138bdd034631b40588929126a2fcc061808b0bba1a44036891b138e06440c7800313a6240c3cc8793126a24a44e680b110aa0db44e88683139e1d0451386bb1336039431483a5008e0fcc4b6808f0b3203ec0cf82dd020614d44198383050e181a036c9c5188201b43a4847d0d4a360c32985eb16d601e45ab85530e8a06cc23d8cfd061a184c244852481cf27344e48495138e064448d800313a6060c4e6818f12062724494893501862f740d18bf30e82022c2ee869108e235641b689d10d06273c17b8dd71b8a224c19c8df918da35146c186530bd62dac5ab8553076207c435281b90d1a0c342448465093e129c0bf83c5069637c433982230dce1432072c60d13a5030e37f826907c21ab433340ad878a05fa045cbdd0dd20e7c5b58b57050605aa03ccc0503ce0714045407581620a7a038c56703ed01166fc834a8007271c02282c500ea273442c8003123600fc41180bf08b501b6620859d046e1bb2022c003138a0a944e6807510b2160c2a78822807f063c0c8836c800713ec00140098b7216d2001c075139a216436a89c7000628dc00489d100da271416283b30b42011414980b7007e02d4114814c808b271c0018a3700da2714162804505560b62022c9c7000628dc03689d1138a0b1426881530d8e168400483b3139613b402289cf00ea273423182890b4e05b403c8191122a186442c89d1024e1acc06185c30a6220a4420803480db18f44e5806d015900be01780de80db27440a989c7058a011400184ed146e01d44e688590012118c03683b300e2169a036c2d9057601b42e0882280db273c48a861913a2042c32b8197074e15d4018873509a613cc17f81b508ce01b2056c9cd00ea216405680bf104502b608c84c700ea273442c8003138e13b40738045139e01ec6a28bdd0346245430c8dc31b0637e427284e9001227442318dd71ab231b42f488230be202b44168b570b8219540cb883303ee0e9c0d48bf308921cd4348800708da134c17f8d09073e) (ReplayFast.packedGroup 6 0x10ec4e4832709da274c04a89cf10f206d46028c070d6a15bc4e681690556045c15589cd13a61c6417d81e7081e020414489c50156023a08bc9d1132e186c040896f004609c43cd40ab90b2097a040c40f03ce000c38b87190a5a057c2bc89cb041a0ebc040828e812b06d427689d3086210ec0018717042227340da89d3110a0e544cb861b075e02ac01180950a521a2408b421193a2118417d82fd016a079c39b89c5050e18a410840ab80060aac38c81e7081e02ac147c0f7081227120eccc2b03b109ae05f858884cb215441641fd83fa272424a89cc83fb270c4e5820b055607f41a185a701620a7a0fec63d139a272442a800304160aac4e58369096607f44e488550006272c04182ab05ea09942da883f0ba215fa132c77503b907f63ba849883bb0dbc01a80590b29076634b81fd046d04a613281291389067636b80f080a3271c00182ab01061c241448051033a019c1d78578833b271c00180830556083402887090512057a028c9c3138e000c1558083139e04e4261864b00ca01a402f80510412273c26189c3076e22141e789d10856169c23181d880a306744e18051031a0b2c0ee419d88560bc41e6891d04d606740c8890084d70b2c4e3405f80c6017c117406580ca09aa144c99b13990a1e4cd89cc850710ac2e58162850320fc1c440258046009400f83b50a0509ee0ff843e84eb000c26b82f1085509ce2f4877501a909ae035822e84d307fc24d4267840e1a12078cc2b0df603c403d425b83ee13d40018c2a84b311cc23883cb185602ca12bc07d0206036212ac17b0d05091634c823f99e6060a11ec571032d052e0a589cc83e3157c0f8423799e606ca114c55f0ce208a20f7c8590b7207ba0d8c465036108c62af876d04531194286822884571194114c223015b27446eb82f7015903360668839069d086e338821a83d713040e981bd03d5087e42a850a843b246c48141a99b0612043bc81a10a1a11940d4421b83a61a5c09581ea8007000c4e1421990aa20d4416404793a613b415584ab0416011a10bc5bb02dd084e37484cb073d011e0238296824716ec196410d93a60434091421184ba17f20fec38101d607f43b7420583fa19ba101c65b0e5e0802005c1c10015080636b867b0ea215920ecc05103b107f61c0801b04ed06f6286812b079206f2021c223008507e662089c5064611ca0f8c50d03d5010e1158042836314346b182230b6206c20d4c49f044606a20f5c465044602b20d4c673036e071430f817e817b13040d681cf08ca351424f83c90179010e02181a9139d06ce0e6877c83533714022418b831619340d440ad8ce6128405640458d4e1cb40db804502fd02b60d981c50159011630f81c5008a0bdc6ea852283c7088c09781b18ce6148c6f684a3008a06c20e7c4c10d2e074c09581ce837b351434b41b1837a06c40bf41e183220e8a0ebc1b1037a07f20e9cd590351073e2328223039d010e0fc84a3036e05fc30f81c50086011205ec50d036e088c05e817e839f19cc25081cf038a1e5a05ec673038a187a044c9d3017a022204cc9c303120262038c30300e2270a0e8c9c30e721d8a022cdf30089073e6f8863a838b37c402241bf99fa1d1a0decdf90d3506de6fc8686836737e425341b19bf20f0a0d6c6f5092506a6241849283430c34249419f8dea12220cbc4830911062e241848a830b0ec40f84183896a1b820bec4b51a9d05e61088d4e811f023c4e1407980f2273a093c3ad024d05de390868c82df20fc412416b873203ca0adc9c5058e27444e185c502b6099c0c4874a82d3274c4b4898d07d1023e4e281ff058a054c002825b0a2a023c0a3416588c6117a0b0c18b138503864e781d30706247439383d68087010c070414d93a605341f6400793a6266c387800682bf274c43c83ec829b2a3c1f3407993a2375c17b849f00f1052e2d886c5025d04de3bf8902825f12fc30e412b83a21c12094c6f30a41042e08589cc81e3163c078412598562f7461f846b138a1cc423b4123939a1734389411989ca1332089c9c502a60b1426886c6822314f4277410b933607aa07acc2b17ba07dc61983bf0342196c2c78c2b0ed2196c078c3410a51039e00d86408013216400440db985603bc61981a1077e1da432d81ed04e5033e41f8824819b067c2de859681170fc452483ee8113033c360828080ff19c43b88381003609dc32d407b8df61d9c0eb4079939e371417b80cc808f0d0c1a2859e80870bdc2ff400793a6266c1f34003938e001c0bb8003058a02c422d40038086000c04589cc8087000c4e280430c1e2732021c07b1396011c00189d3138a1aec00389c7139a266c03c889111260224010802300fe151c4b6804302e2272c0f586290a9e10241bf81bf0ec21af440f404381620b2c029825d01b6010a044c00313a601e41db8047000e272c4e286bb139a02244e7899b13a2271c15780e7074a140c28780b10cb9039e231801d004a014c0bb82cb03bd01e600189c500f2273203dc00313a6271407389cf00f62732073c047000e272c4e884630006274c4e286bb138e0abc0bb89cd0112266c03c8855076e02c41d2850f0596014c32e81e103be00942814047808e000c04589cc81cb03bc17281f6808f000c4e280470c1e2732023c00313a6271435d80470112273a023c9cd1392001c4e589c50006)) (q (ReplayFast.packedGroup 6 0x2544e14007814e272c0018083138e0aac1338369041612bc07e8825015620fc05a80d5006a03642fd8167000e125c01482508157272c2bb82f10931029e05389c6815330ac39c80b303a201743528585098214341118673038a075c6f685230b62358c34b81791a861a4c26b8124814f082c05480a7123502a64e6821913921b541c783311386027e4e883990162000c155820b095e17f407b8105013d029e04e836d1386064403a409f8eaa0a6a003c00706dd02764e384fd1385026603381dc8127000c39b838281031b4436983f280fb14ac0ec4079939e111409d809f0a3101865b5855302c1016e0c7819101a1016602d850107ba0ebc10683e6801f37144e986a7110a01e2005c11d13a50026105800913a5001600289c2801308340ff811d0299001e04e8498800b00244e789cd0c92301c60286ab000a021404189cb04da20d41b840058006001c4e9820b0012273c4e682ab0e2e003c259800b00b2020400389d3041600244e78915000a02541b64005800a003a02cc9c903fa215405886d9068a1dd4020c1dd0931002e040800f001602e4002400b939a12544e440058016274417d8463000600140f28649000e274c10582ab046a04a431280230012301c60281e90e2e1c6404a8099024e05043198143048209fc05380a901761324030400f939a272c6038c050012273c35a856f001e260c4bf82710da9003e4e689cb0c92301c60286ab04da002422a89ce8017000c00389d30012273c48a89cd0556301460386b50c921aac2b781e7081e002c02089d30416273415583af001e1b5400182ab139a082c00785fb13961dd441185e9017e0a12020c041027e18944e5826d08a9010610589cf122a273409e80590966003c020831680b304f44e789cd139609b439e831707d60c6442b88e704dd01060ae815107d5003e001838f10b2215407b89c88017000c10589cf138a044c11c863113a204fc1d7887102b1001e00489cf10f224544e682ab0ab60b2c0588075051a001a004c08100b2274c00488850e4602543a04009939a01644e980411a12002403e8d45000630ac5f981c1001e2dac0e8805d004614a41a083810e321c5c08d8d591b0602040058093041a07fc4e28c3f050e13d40af86fb1b8a06e41c9822919e61612049c0411392274438c800900460e0c04080b105960aac602809501260edc3a0409393a20bec0b482d880b301044e4800901020aac05882cb00461c64602805904160254090405993a20e0c17d839902d20a32020c009004614a40408041055224bc4e9820b012a04b2020c7190012008c4e88383139a215403e89cb05e6130c04185290eea16340ab80970082002401185290102273403e89cb05e621543ba858d012e130c04181570e3227441c180b105960aac6028059139a0edc1ad81690806116c321833480b3024c4e2827b0e8101064e9805902620102049c9cd0b260a1c19a407d939a125400789c900a601f44e989cd010202c400480230a5200146028c070d6a1c5c48d86d5017220d41c7885713a217f423182fb044e138c3c5865f026e1d0418483b7128e045c0b283bd0156271203ec9cd0c92301c60286ab04da020400780b10012008c29482ab03d207b438c820b012a01f44e4809300b20e3c2fe8109123602e448089d1076e0e0c17d80f302320552049c5930172056a03ec495139901660fd8435080a27440da840307060102007c009004614a44e68c05180e1ad432486ab0ade1c6442c8591001e272402c826d05a6138413286cf062206d4201883713a20b841c1804113a501660408719180e301435586490012008c294800f139227340a2859110b2272c04184c305e61dd42c68157012e028c1748311080a1d3c201835b076e15aa020c39906b5003e4e68591004601044e6859110b209b41698311080a06d44e884030706118c07983f10732054c00740418026272c17984c3010627342c88859008227344e9885902161dd40ab4041938a1dd42c68157012e028c188840513a2100c33c40139396130c04189cd10b2008c3ba8157062210144e8840302d5003e4e98287138900260018649180e301435581e903da1c5c0f3840f0e6e2714049800313a612bc03e860504f20aac10580590bf601040078737138a2734058800901620b2c4e9820b00a603ec080885907160e344ee84e504d6208a004c9c901d2272c00981bb139221540b880090592095c2f182e283770c54128878f0505024e03e89cd05560a1c20482cb0162040c0dd89c90bfa014c1c7809283770b742f5838881730aac48d883506da00fc05c82cb012a0a3439189d282ab055415081698386071c1fa41558392072c1fa414793a608340ff83b9023b0a244e2411793a2118c23e40ab860e162a04ac18700e9001e10681ff000e2712047c287011d024e4e68359028d01d61558074811f024c1f340818b0e063c3248c07180a1aac0f6871909da139c27584370852020415580b1011e274c4e682dd108206ec36c80b105560a1c10f89cb050a0b2c38685170e3a12ec0a682bd0895023e13489c4810302041c789c909da274c27584e7031e19240018c07180a1aac0f481ed0e2e0aac05882cb00a615f41c589cd057205544ee808f1396020c13189c506b2051c2028411023a113c38e8822811f2734029826d065e10141ac89c48103) (ReplayFast.packedGroup 6 0x1c7c059805d0226351403f8cf30ed901fe00a800312362fcc6c1836d13a235644e68037139e0bdc6eb871918562f745ab839f0d3a068c059871f00ba1a8c08981b908f600746e28d450342119406e867304461434345878d0cde06fc03f40c382de174c04a82d48157082c4e34099808609ca03fc037139e274417b8dd71b8a33cc0254069806e1a640124049855604d201bc9c3006e027c48a8901138e002404a4043871e216402440378c7a272c4e180ab000612cc04189c70556082c48a80370086245404a89030be61dd2021c49901320bd41e04037802a00dc5ee81f701de2d5c3948b6a806f2f740d18003185602cc636810b1396270c05580691bae00545ee81a3000630ac05984b30106360c4e380bd0556082c0028c6d1a8a2734020887b10fa00dc10b8d59187e2d5c04c825b03ee2104392882519e61a942a785850dee01fc100869d034214ac0ec812b1ac6010c2d8812f0bee1a2c060878d096d02ae4e389cb068a0d0c10589c30b4e01d2034c9c70416270c4388040802b005427d89c280b30db42958056806f0edc438803680af35144e88dd705ee0162028c067091a1214034805f12360db4071404b9a8a06cc0e6812b03a6088c07b40398c4e037201bc0ab13a100966e289cf1a8a08dc0744015938e00544e78009002a273c4e1809f0081005601289cb0106012c26182750b8e005402889c905ba273200ac9cb000604ec26180250096020c00a82b5028209d41b9811f138a03cc01b822f00ae02c40008167020a00e4388856b013a085a01bc4d70146002c00b83ce804b271c4e580b701ae272c06189c301060ad44e78003023e271407984d7041a060405b84c3006e013416583ed076e027430480a513a2048c01283210b5a03840ef8661042a051206bc84101f9030e4e180f101860ad4079814d138e083405b8468818716ac4e2404b8096049406b820d13860ad414f817b0185035e02581251386035c4e280f10546271a07ec83f09a9035e079815e8017135c04182b5041a047c005814c8097271c4e789cb0006135c0ff89c501e6083426180830556049406283ed002e27440538025009600dc2b080d706a20b7c12e404b939e272c00184d703fe30fc4e280f3041a0fb40538b570606047400b8cf3014a027409280c513a2012c6368225185602cc2a78b6b0aa6058402e86a50b6e0094155865d04ee13d432d8d83098604ec6e28d4504ea0b7c1e88d590a7e08c2025c9cf0006135c0ff89c501e6130c09d80830556209407e828109aa155c01a804b04ea0e42092c0b1138d01460928051138903de0fa80f6828f240c35086f90d5d051648d8902826f085425e40f99392014c23180f9044e1442074c1d3025608aa02acb6b0aa6015205fc9d107360be4267891b042a240a038c9cd10ca17d405f85b900e203a410c89ca81d3271c3ba828480e3271c0018c2b041600146368d59139a08546eb89d10b86170405f85b902322d5c0a284ed09ca13a44e18bf300e2017439086a5020604240838105034a13ec03a83bb07f20fdc5ee8189032206340a4839f0d6604dc12e80c1023608046e28d4305f6341c0744145938e082c13589c2813302641b540c5841603120a1c20b028d02f6155800306d1001e0f580070179016610d8007039d009628e802513a5012e025805881b7000c06d40418082271a0a0c0030505011e4e38007008d04f626885a513a504de00384b080eb01d44e3405180a2274a09ac00304cd04c60de89cc802b000c00a412d80061812094c20b000e185a093c0030e6d049600181348243000c312411d84b207e208cc003185602cc0e0876517e1044e615819c82170174390875a8127274404984ce81ef19cc06ec49f01ba071407b817e82032fcc001814e81f72fcc0018c2b038103de1e280070c3d016e02d89d2811f023c4e940f38512274a078c25513a503a600381a88087001c02140dd800e06da022c0070089036632789d281a3042c4e940c58e46274a061c68313a5005e00b89d281771c1c4e9403d807a274a055c00705ad02a600384da814f143c4e940a59122274a04fc87913a5027644989d280df375c4e68d59023606b40d8404183c201d2003c09d000e273c4e18683138e082c04a4007938e082c00380bf008212442c489c28083000c05389c70556272c1b48083000e02ac44988910a9e143c05f820b123612bc302804110820f6405d805701a2027400189c70556029c4e58369095e020c302820b09ae246c00380bf0156143c44988910a9e010442080bb00ae03041b980a507b21dd41c2838719e62f7437b8b571856068c059855316d6061406180f118da07dc39080f508f622144e882f710f237146eb83b71b063514082806f018a1a043ac89cd012e35644e48d090236157c1ed809f0a5611941fc84cf17e2127c24380a881a3037406c809d0006271c15580a713960da425780830c0a082c26b891b000e02fc055850f112622442a78041108202ec02b80c106e60f643ba855318da2d5c5b580f51a8a2f7437b8c2b034602cc0c280c301e233cc3b681f70e4211ec44289d105ee21e46e28dd71b0600141bd87591ab235c44e48d090abe143404f852b08ca2fc434b80d103c503660b3802d0616270a068c2ed0d2502ee04182f505e61e0c06286008083272c0418040815702744e3820b0e82))) (q (q (ReplayFast.packedGroup 6 0x2403a89c28023008c00f801113a100c661f89c7000630ac00281a30e3e13d463689c50ce21db42c2820300623422005c0131396000c0058304804f068c0598c6d0b6e0e4c35280e500b900664e3820900ea270a008c429072d00364e689cb0106004c04b89c7014227344e38013139602c4179803313960bcc00989c70562008c0068011013a0d2400c8091016a020c05889c5069a0dec1ba83790146027c0138441017a0b2c4e140338b1a210416e89c9063a013c01980c9138617e43ba40a1939e002403a89c2812f025c4e3800900ea270a04bc9cf09860bcc2ec85cf06d6028404b82dd13920c7402783d905b502f64e382ab138a02ac14e80bb002e0f4a013c0b10556277428b82c101be009c07f40bb938e0aac00482d8816b02c427582cf0531015e0018c2b034602cc61f86ed18aa088403a40398072003a00dc01b00ad02b600d86088017006c005405b8036016a007c01b001d023e00d808e8157006c07940a9803603344e940a7803602b2052c01b021a273204fc01b01a1022600d8088802f006c00b409d80360d1a04cc01b017500f600d803c812b006c284408b803618ba03fc01b093901f600d857880e3006c2a2404b80360f9a024c01b013d011e00d83ec808b14ac2c28d59008a012201cc693008d006e4e3801b138613f200dc01b00261cfc41a89130072271c155820b1386012c4e48071002620d422b407180ea02c4165804100a606440c4818d007e0a6c1db819b0d42274427484e502da08544168163071e0bf418580f90652041c1fd833e8097004c10c89cc806f16dc127803680933564024402583160092024c13101ce1432023c17d0095011661582010a56091410280448037012402389cb139e006c4e389d10172270a024c9c709fa270a023c071139e271c023801b13a202e44e14047939e020c4e38049095e0e840948047068602d2038c083139e004c1d089c7008e13b41058049016e02a2034cc2b09ea080c03e405180a2273202cc08b13a1015e00989cd1ab20f240f8405187921b7a01bc9cd1ab200da01cc7890025006e4e38013106a006c48987570e7e273402c8003095e0aac10580b10432115c36a838f0072270c231804100a617f404a889d044e0a2c02840398162082c2c489c28037004c41a8059000612bc4e1846300ae00e400d89c718da0aac10580b108ae1b545b5838f0aa60d7c02985fd01ea2d5c08880c700ce089a01cc013106a000c61589c718da0aac10580b10d4a046402e845716d60d7c0cc401b938613ec4e180571a12371425782f717ba00e46eb801b17e500e600980b9138d006e6c18cf30b0a004c4e683c91ab2000c61581a301661a8c10985dd00ba11e42db823d08ca14ac01c80dd0ce6088c286868f0982350c1c0801b01d6020c20789c718da01fc09640598026272410c89cc80af004c10c89cc807316dc127852b0306065c01c4055908220e4069404b9ac6052a022c4c1026100de0cf81ad07921dea012cd451ab2068200ac9c5188217b2009c0131392009400a803d1b06000c61580fb17e600dc6838bdd1a8a0394025803100ba027405289c718da1a940028177040208b411d80690246194c176403780aa011400a8bdd034630fc08e89c7000a31b400a8bdd034602cc01280131a0e272401b8dc5139e33cc48d81db01b208945f984810e3e017435285851b06015a02ac04518da2fcc61f89c5002a2f740d189c7000a1c7c27a801517ba068c4e380050e3e004c68389c919e614ac0188202808b30ac0014025938e00dc4e789cb095a004c4e4820b055604846c18133010633cc48d81db13862fcc0128251008a2d5c02a805906da18e432a8657110e0ccc2a7816d05c613140a040599b06004c4e48cf3002a076c5f9804516ae341c001800517ba068c38f8c2b016601741cf81130b0a1a8c23c8481006e37144e780570a5631b410040558026341c00a8003000a2f740d1871f185602cc02e839f022616143518479090200dc6e289cf00aa025402c404580e2270a012c9c30556082c0c680b7053d004e00189cb010600dc4e789c30026271c15580990026271c4e180f3014e000c0098c6d17e6271c002804519e6029404e8609185600545ee81a301661c7c390805d0d4a2d5c1cf820108f6360c6a2876d049e009417685e11399009601b81cd0049029e3a083ed041a025204cc9c503fe026c162812700960edc30489d1022e2734231815302ce02c401d80988097271c1558741016209ea022c0131386029c07989c70556246c067855b07da1e040ba403988ca00e2009c04b1b062fcc4e1801517ba068c0018c2b01661a8c01b89cf1396130c0418dc51a8a271c6368005017a04b4679871f044a017435285b700e22d5c1cf82010eda273408d86a908ca35642868223008a16c46b181b305da1dcc2cd801300ff30ac13b83630c8901c64e58121027e082c00a80c28097270c00a89cb0096271c1058121027e030a025cbf3002a2f740d187190e3e000c6158b57073e012c6368200809731b45f9891b0006012c05589c3030e01d2025c36d1206240403f89d1076e13446798037139e274417b8dd7002a2f740d18c2b01661c6438f805d0d462d5c1cf8113037211ec00d8d831b8a35143b6824f0096015c176852b00e2342203fc719002a000c6158bdd17e62d5c1cf8c3f0346) (ReplayFast.packedGroup 5 0x2600589c700060aac4e280ab001a272c0098083001e2744008806700be01941068009002e01c402383d511f210b421285c88023271405583af098601f44e7400f938e000c00689cb0106002c155800f075e0314033400f938a02b403f400d8016271c00189c50116273c09c800d015a031403f83af046601ac03189c3015a02c415582cb00ea0a740c888ff042a069c0ea400d801a08344e3800f076e246c4e1855b00e9003e63689c70006002c2d78c3f0162003410681190dda1a94615846f037233cc2db8331138a022c4e781390556192c6a18dd7003a00842108dc51b06003c1d7807f01522d5c03084f50cb61db44e182cb053a006a007c9c70006002c006820d106a271404589cf02720aac32589d102e6019c16f891b010a0bd408a843904da2732006c00b138a022c4e789d1000637146368d83187e30ac2d7846f0156012c02383af076e02a41ea8b5719e60c0c19882250166018437684f50d4a196c2db824f13862fcc0f9866f039a08fc012846500a2088c05384290b0d002e4e380b10016003400789c91386014c00880230032097419885fc8047270c006800b138e02e200cc9c5012a273c011801f08420e046798dc51a1227244e3800318560aac61f89d108c60bec48d83290c56044427184f116ae14d40d5830308de02cc37684790902360c198836700c231b439984f50d4a023c32d85850fae14ac2608d430d2e01ba008c38f0da9003e0058219139900364e1800b001a08644e6400d938e272422e80b1031e0b2c007810f0636002c029800d001e271c0c780b10596043c2c380bb139e139c05a825d082e0bbc21480bc801b003405786d4801f002c4e380b10aa6000c6158005138a02ac61f8195001e0424081825d020e030467989c3059601346c18c6d016a0a6403a80bb0286005c273820d139e371426e8417075e01e45ee81a3023a08940088219139900464e48d09063a117430a832b010e032c07680bd07a22d5c37b89cd1ab22dac14a805700c2096c06d846b00f609f401b852b008a19bc23282230071003e4e689c3138e002c05885f90da900364e280ab0c520262005c9c701620aac4e580830016097414089cd05ba2724005825d138e02c44168457071e17f44e1400b938e004c0058207032601d44e1400b938e004c005818f1385002e4e3803313960bcc006801f139a046c6368d831ab20e040118cf3002635144e380b1000630ac00289c5015630fc00c81630002002c5ee81a313862fcc07d81010596161c03a871f044a02ec1068253004e371402386a50abe1194018850d0446003c2d88d63002202940448d090bc20f1c0344033939e)) (q (ReplayFast.packedGroup 4 0x10fc1628855007a1dd44e881530002118c002803b005d001600489d1024e004c001808303fe0aac33a838305e60bec23e814700b20edc3cc8403027a1f4c21940018012271c00181ff0016026c09380c118da000407d85d50d4a0c8c6158c4108de06e40028bf30556020c33e8bdd03461c7c00a847b002601b43b981bf007a274417b8dd7139a35644e182c5001a116c02d8dc51a0e1a646c18006801b02c44e3400b8012271c4e181ff139e01240204001801200044e7832f0015000600489c70006020c0ff82ab07ba090c124800d0026000405b845b005200ac00c820f01aa07bc4e640018012271c0ff800301060aac1ee800d00260924123824b0136130c09380ab001e10fc4e6801b0012271c0ff800301060aac1ee82430492003c4e6800d00260004008809f10b21f4c3e5808f0b8620ba008c009138e0aac001808303fe003421f809b002200244e382ab0006020c0ff800d087e21041ec82dd035e246c3a0821d139219d41b68136802300444e88017080202fa00dc141049a107c1aa801b0026027c3e584568037005c008801f13a20e0c0a3821507ee01641db81b505f6011c2f380808033271c15585d700aa0e3c4164017801207fc15580030cea0c4c12e802d01bd00460568740801f02c44e3400d80120cba005c08b0025) (ReplayFast.packedGroup 3 0x2272c00182191399000e4e18009138e0b14001800508b600fc48d40058162271a001c00113961b5400489d11392271c1c78003139a216405885ab011a169c039840c80070e3c00188591399000e00489d108c6271c37280b10b5601dc001818d0b4e273c26c82fd0125000e00489c7058a016c22d400180120cbc00489c713860b14001808303fe0aac00583dd001a116c21f818d139a00044e48005000e0e3c42c808d04c202b43a040078daa004a002c009000227244e689c70556020c00680430eea17a401a4001801227344e382ab010607fc00589c3001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000400600000000000000000000440100000200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000400600000000000000000000440100000200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000400600000000000000000000440100000200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 76, 86, 90, 173, 174, 186, 202, 205, 210, 219, 235, 250] 0x4000800080424000400600000000000000000000440100000200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
