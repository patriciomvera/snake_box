import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14d693524)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1722844c889) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c668cb)) (.fork (leaf 0x102a03) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1d22c454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1686c9590)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14a8e4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x73066))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6985b)) (.fork (leaf 0x17a2844e88d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0x19623c45883) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17def42a6)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61d439863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10f1e3)) (.fork (leaf 0x1662ac51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x148860)) (leaf 0x1f22e45b839)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da374688cd)) (.fork (leaf 0x18624c41803) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023846e8d9)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1a228448889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x161ebc296)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a169) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19a2744680d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1de2c45782f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1578fe)) (leaf 0x1b232463889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e2a4538a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2d452895) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31823) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1762744d893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc3382f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x14227c4e891) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234466891)) (.fork (leaf 0x12223c46889) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15eeb6294)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21a433849) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6588f)) (.fork (leaf 0x19a2744688b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x184f022aa)) (leaf 0x1ae31c61847)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62dc59833) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1498e2)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xee1a433827) (leaf 0x7))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a26c4681d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15226444809) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1622b45288d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1776e72a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021c436851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x109145) (leaf 0x1d6394718a3)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635469893)) (.fork (leaf 0x16626c49883) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1171b1) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2298)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19e2444788b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2bb)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15229c52889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(start h 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f69728c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x13e2744d893) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc568ab) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10616d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x10d18f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15deb4294)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x17a2844e81d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x13a2444688b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1816fb2a8)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x156ea6290)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xd219c31827) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x112a23) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x151872)) (leaf 0x1c631c61883)) (.fork (leaf 0x108a0f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x202384688a1)) (.fork (leaf 0x1822844e899) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13625449883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c456891) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14c868)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61bc35863) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x11318d) (leaf 0x120810))) (.fork (.fork (leaf 0x104151) (leaf 0x114a27)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2bc53827) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722dc598a7) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152e9e28e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0x12622c41803) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62b45588b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1de1bc35867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1121d1)) (.fork (leaf 0x14224446889) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x160eba296)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x12222408809))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x19a2744888d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622bc5382f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1568fc)) (leaf 0x1101c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ca2b452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x111195) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15a6ad292)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0x5702e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235464859)) (.fork (leaf 0x1422744a88d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x13623445883) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17a6ed2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14e29451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x165ec4298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21b43584d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x121892))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1d239454869)) (.fork (leaf 0x1622a452889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10815f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1468dc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1b22e44c889) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d63346588b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63b47586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x168eca592)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x19e27c4780f) (leaf 0x122814))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc568a9) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15d6b3294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744681d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0x19626c45883) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x154878)) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61dc39853) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744c895) (leaf 0x12689c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762dc598a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 45 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x155ea4290)) (leaf 0x1101b9)) (.fork (leaf 0x10a163) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10ea1b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1736df2a0)) (leaf 0x19631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x340580a012223846010) (leaf 0x124898))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1e634c59873)) (.fork (leaf 0x1822c456891) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1626bd296)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2bc5588f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18c7112ae)) (leaf 0x1a232462889)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1762744d88b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x20220438861) (leaf 0x11a804))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762b45588b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3384f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1c22844f89d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233448851)) (.fork (leaf 0x16224447889) (leaf 0x123896))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14b8e6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f636c6585b)) (.fork (leaf 0x17a2744681d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x19a2344580d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3945686d)) (.fork (leaf 0x1622bc5388f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x185703604)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 60 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x159eac292)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d81d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1922a444809) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2c45682d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x152874)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021c434851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3298)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e26c4781f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2bf)) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1722a453889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1422644b889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10415f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac33863) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17627c4e89b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc35867) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x11518f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622bc56831) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15e6b5294)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe21a433829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2744a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e32c6384f)) (.fork (leaf 0x19a2444688b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1aa34c62895)) (.fork (leaf 0x1aa2744a815) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2cc51833) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x157ea8290)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0x5))) (.fork (.fork (leaf 0x105139) (leaf 0x1f23646b899)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15224444809) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2b45582d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x176ee62a2)) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c437831) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1422744c821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b635469893)) (.fork (leaf 0x1a625449883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c456831) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1646c1298)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23746a89d)) (.fork (leaf 0x17e2844f88f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x13e2444788b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e29c4782f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2b7)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1111a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(start h 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153ea028e)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31823) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1b627c4d893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0x18622c41803) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2782f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846f8d1)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1181d1)) (.fork (leaf 0x1a224446889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc59873)) (.fork (leaf 0x1e22c457831) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1616bb296)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x104169) (leaf 0x15222414809))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c6384f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1de2c45788f) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x188f0a2ac)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1131a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x115195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722d452895) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15b6af292)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee19c23827) (leaf 0x6a054))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2844e895) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x13623c45883) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2944682d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x153876)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x107147) (leaf 0x1e63ac71863)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69893)) (.fork (leaf 0x16a2744a893) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762d459893) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x14d86a)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c66851)) (.fork (leaf 0x13e23c4580f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1181e9)) (.fork (leaf 0x1d22a452889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644a889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14685c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0x1b22844c889) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0x104a07) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1d22e454889) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0x15e27c4780f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15ceb2294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x79072))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0x15626c45883) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da2f45682d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e6f52a6)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61d439853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa25449815) (leaf 0x12681c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62d459893) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 45 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1488e0)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x107163) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3446688d)) (.fork (leaf 0x18628c41803) (leaf 0x11b806))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x172ede2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023846e8d1)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b454831) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x161ebc576)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde1b43584b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de37c6784f)) (.fork (leaf 0x19a2b44680d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18bf102ae)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d439835) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e2a4538a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x112a23)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b62744d893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x2022043e861) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16ced229c)) (leaf 0x2023045e8b9)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1822844f89d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e234466851)) (.fork (leaf 0x14224447889) (leaf 0x123816))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb656a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433829) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de33c6584f)) (.fork (leaf 0x19a2b44688b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3946686d)) (.fork (leaf 0x1622bc558a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1857032aa)) (leaf 0x1ae33c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1596ab292)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c23827) (leaf 0x87))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x19226444809) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1776e75cc)) (leaf 0x19a324628c3)) (.fork (leaf 0x1021c436831) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d639471863)) (.fork (leaf 0x1c22844e821) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x164ec2582)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15e27c4888f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2bd)) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1622a453889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c698c7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10115f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69752c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13e2744d88b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14e86c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10c16d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x11218f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15deb4566)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x15a2444688b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x181efc2a8)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba35469895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1576a7290)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c64859)) (.fork (leaf 0x17a2744d895) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x13224444809) (leaf 0xb956b236))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1518f2)) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c43786d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x103145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c22844e899) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16625449883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b448831) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c8e8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1ac2582b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1be2844f89b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x11718d) (leaf 0x120890))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2b5)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15369f28e)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x17627c4d893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x14622c41803) (leaf 0xb5563234))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1762bc558a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xfe1bc3584f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x116a2b)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131d1)) (.fork (leaf 0x16224446889) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc48831) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba572)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c6388f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1de2fc588af) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1887092ac)) (leaf 0x1181c7)) (.fork (leaf 0xf21d439855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x114195) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15aeae292)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33827) (leaf 0x6704e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x17a2844e895) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x15623445883) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2b45282d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17aeee2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1d439853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1aa2644a893) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66891)) (.fork (leaf 0x19e27c4788b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1722a452889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1422644a889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10915f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ee9628c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae34c63897)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1d63346584b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122894))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15d6b3564)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1548f8)) (leaf 0x1ca35462845)) (.fork (leaf 0x1e61dc39833) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba354698c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc59893) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 45 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1566a5290)) (leaf 0x1161b9)) (.fork (leaf 0xde1a433863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x110a1f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x173ee02a0)) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3382f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023846c8d1)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0x12e25449883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x102159) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822c456831) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd578)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de33c4784f)) (.fork (leaf 0x11218d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18ff1862e)) (leaf 0x1b232462889)) (.fork (leaf 0xfa1d42a835) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2bc538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 47 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15269d28e)) (leaf 0x1822e45b839)) (.fork (leaf 0xe619c31823) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1b62744d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a23346584d)) (.fork (leaf 0x20220430841) (leaf 0xb4561234))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14227c4e821) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1a224447889) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822c457831) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1606b9296)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a433849) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6388f)) (.fork (leaf 0x15a2744888d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15687c)) (leaf 0x10d1c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x10f195) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x159eac556)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0x5602c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be344678c7)) (.fork (leaf 0x11e23445883) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1528f4)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c428831) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e1a1) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2d459893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1656c3584)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c2344678cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121812))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x63e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239464869)) (.fork (leaf 0x1d22a453889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10615f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(finish h)⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x15e2b45582b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14227c4e899) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c234466851)) (.fork (leaf 0x11718f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x15e6b5568)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x15a2744688b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1558fa)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35469855)) (.fork (leaf 0x1aa2d44a815) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149862)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xee1a433847) (leaf 0x85))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23646b859)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19224444809) (leaf 0xba56d236))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x176ee65ca)) (leaf 0x1c634c61883)) (.fork (leaf 0x1021c436869) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x107145) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227448821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6354698c3)) (.fork (leaf 0x13625c49883) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1646c1580)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746689d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15e2444788b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2b9)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1171a7) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2e45b897) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(start h 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1546a128e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c6a899)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba344668c5)) (.fork (leaf 0x14624c41803) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762bc5588b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023846f8a1)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16228448889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1616bb574)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x107169) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x15a2744680d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622bc4782f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15787e)) (leaf 0x1a232463889)) (.fork (leaf 0xfa1d439835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1161a5) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b23544a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722d452835) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x72064))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422744a81d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x15623c45883) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da2f45688d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1538f6)) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1cc31853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1c629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69853)) (.fork (leaf 0x1aa2744a893) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1686c929a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344678c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722c454889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eaa1abcc3501160934063435592f625d414743538ab625ec49643518cc230d21a6ca1b06990d3e1bc837b05110d0e1a189e9069b287c147434b8cca30d21a4cc3915fe1dea1a3c0ed01de0a321a2c9a1134a0a2a1a1cc3d13ca09844f4434186de0dac144433f8102030a19ec2df06090cee1ba837305110ce687390f685f30be4790433785f23c7a19ac2f91e390cc617c8f1a865f0be478c42ad855a38e2194c2ad1c6d0c9e1568e34864b0ab47194323855a38c2161c2c31c550c861618e28863f0b0c713431d8586389218dc2c31c450b161628e0c86330b147054317858a382218ac2c51c0d0c4e1628e048623002c6fe42cf859e36b2187c2cf1b550c361678da886170b3c6d342c185823632163c2c71af90c261638d7a85930b246b742b9859235b2159cd5f05660ae46a843078566353215dcc3105750aa661682a8824330b4090404b985a012a182c3cd07750c0e61c8781197a1dfa17fc7850da21d3217ec69f0d42313a17ccf1500023c5a177c80910162034407828f131a264462741b1836230e2171c08100f50b4e55c8abb05150b4661b874d19661d2a165cd851b0e02462e6809118790b1670082951c050b0e70f8e2102631ba461c813118810afe7078c7f1c210ad671d8e3d02af055c0b18c370e1e30e2156ce2d053638ba155cded1bd6370c63c8dc4801736c400582cd059e379c1558d9d1b5a36f400582cf0582379c1558de91ba2374c6e18dc51b7236ac1688d9a855737646c98c771b29002e16982e3059e36bc1668da1059636441638d83058a0ab415a82bf05860aac00590f521e6344a005c00b1a410aae1558d2e85870b0c69c42bf857e351a15ac2b51aad0ab61568d66858b0b146ba42e39b623702169c2cf059a0b046ea8dd71b8637146d88dbd1b5a367c168cd8d1b0a31cc6c342b3856634ec1488d3c85670acc69f42cf9b460a5c6d242cd85820b2c6c742c1859a0b3c16082b9056635846b18d5b1a9e35446a58d3f025634f2167c2c91ae10b361638d7e85970b2c16482c51ae50b2e1638d80859335a40018d6a858f35dc1498d78858b0ab41608d64855b0ad41568d54856b0afc15a8d44857f0b0c15f8d3685870b0c16290f321e23442162c00b1a3d0b0e1558d2c85830ab415c8d52855b0ad41568d42856b0afc15a8d34857f0afc16090f121de343a160c00b1a390afe1558d2a85730ab41598d40855b0ad41568d32856b0ad415c90ef21da343215cc00b1a350ad61558d2885670ab469882b3056a43ac8748d08856b002c68b42b385563492156c2ad056643b48758d0a8567002c68c42ad9a4e0aae6188d22801730b468a4009801232c400542a7801232bc00542a5801232b400542a1801232ac005429d801232940054007801232540054005800a317c003429b800a31740034297800a316c0034003800a316400340018002315c00142958002315400142938002314c001429180023144001428f986630bc625428d986230b4624428b985e30cc6234289985a30c46224287801630a40044285801630940044283982e002a140cc11001509fe5f6800a84fb2fa4005427b96ea002a13ccb73001509d65b5800a84e72a84005427191de001a137c8ed000d09b6475800684d723a4003426191ce001a129c8e5000d08de4718006846b2384003423391be001a118c8dd000d08be4578002845b22a40014223914a000a10fc8a30005086e450800284332264005420b8e06001a104c701000d081e37f8006840b1bf400342038df6001a100c6f9000d07fe37b800683fb1bd400341f58de6001a0f7c6f1000d07563608002839b1af400141c98d76000a0dec6b9000506be3028006835b180c00341ab8c02001a0d4c5ff000d069e2fe8006834b17ec00341a18bf2001a0c8c5f7000d063e2fa8006831b17cc00341838b62000a0c0c5af000505fe2d3800282fb168c003417b8b42001a0bcc59f000d05ce2ce800682e3166c00341438b32001a0a0c597000d04fe2ca8006827b164c003413b8b22001a09cc543000504de29f8002826b14ec00141338a72000a095c537000504a600385350009046600385330009045e00385310009044e003852f00090446003852d0009043e003852b0009043600185230001042e001852100010426001851f0001040e001851d00010406001851b000103de0018519000103ce287800881e3142400440e989fe002206ec4fb0011035e27c800881ab13dc00440cf89660022060c409001102fe2028008817b100c00440bb85a2001205cc2cb000902de1648004816b0b1400240b385860012057c2bf000902b614b800081570a5400040a985220002053c28f000102961458000814709fc00440a18282001204fc13f0009026e09d8004810f04e4002407d8226000203bc10d000101d6085800080e702bc0024071815a0012037c0ab000901b6054800480d7029c0024069814a0012033c0a30009018e050800480bf027c002405780ea0012029c071000901460378004809301b4002402d80d60012015c069000900a60168000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x13f659f8b2e89f7178c34181ab1001113e834844f20d513e661c877b06ca05f414744f7987e2b8c6768ae4835b06840d6868289db278c61e41dd83ba31321b2cc39082607d43bd436386ca0d8c14644e39872221c373841289bf2e9c67e8bae89bb2cac66e8b3289af2f1461f44d5955e2ac414544d38e9230da22dcc3f000a2bdc22d44d18d0a063c267c691051d13261f483bc898b198c61a44c3986e052c61b811d037e0662260c90b12220a2a25dc47b08fe313225bc98b132a0a3a252cc3d13d233b44f5418f8d0a063c340449393ca30f2232cadf187d118e04580c288bb1e546274437967e23fc59544138eee30e2202c6b10d66313a1e9c7a90f4a313a1e4c7a70f5a313a1c3c9c3070d0e0647e828a86ef183c52d43699032204c6274037946228ac147403591fe2ae45954033903a313a018c3551259009647f89288047008c5b18033186e008c2c08887004a1e14372870d0f0500961c08023004e160401a8033186e2d1c4438031186a0f2401b800305220da401284930c5630f42488a8b11ea12942024025804a00c461a8033186e009c0018037006a0e045a3836910be21cc11d87d10792008c2c088870522003c00683d305a6118c34786630c1e124461e837705161c1c37387830e5e1b12202c35512550f4e30485e90b6e0e244e283b886d330d41e484b707ad09a673b8e8c804700cc61b8b4700a600cc0128023006230d401b84bb06d217bc1344369806e009c0188c3507020f240198025186e0da41eb8413111a21cc11d87d107a509a661c8c3708ca10dc22e8c41080a09a425a446590be21cc11e8265111a119225dc381004e00c461a8035006630dc01b8003004a12ec42f8873047608f43e8888d07a512fe2f1880088cb18ec3158465097b32ec34543d38702000c01382910bde0f4a25dcc3507920f5c25bc3ad090e17bc5ee8a11152112c650a8cc7141d10664f68c3c876730d41d683b30cb51026459821f051e179c5054381883210240188c35006600dc01288870bde2f743728c370ff61ff41c087d1040608ec4398b4707691066204829100062a5c44385ef0831109e5ea8426888716e41c44435986a06ac0d3865a883312c421a8418881300cc61b8b4700a600cc0128023006200dc01a80030522102422144b5987206ec64081b489670fbc4954443952e30dc61a8bdd0bde110c439823b047a079444680eb100210c43fd842903fa10ec21e83ab04c21082221c5ef17ba30e4221843708ba10143ff82690fa208e2221ca970885117622e8c36888717bc61b8443111a1064258840707c307341f044b197ba08d45088a0b051e233c0d7841b100110263e48031186a00cc61b885f00a600dc001802500460a445ee8a970c1a22042f784af0ff604c40dd80eb0d0e1a3c14782350812101a257cc37086e117440144ad8d9a1b12250c987094112ae84f82a1214112960c681a50d19128634a8aaa8807217c201449f851e22f44f64493887630dc2e385bf06ee22f4249828f05161e14383874a892710ec2e3849289332eac6738bb0892716fc1bb88bd05161b1c1474491877a32841dc448f9f563f02244c70d16c623dc22443d389120f4a246d021053a408a245cb63166912168608484857b12a415e448986c22f745428cef10020ee41de81fd137e3284507834d18790f4e1e98487936a26fc1dc4425884a432a242c425219111ae2358686890708f4647823888e708c4119892688d732e4344446992a2251449544658c5618ec343446386aa23dc4954461918a30fa100cc370e9208043a3445188a230da1d6c1a90759117610382030e890eb61d6828e886f10dc61b441988321f2c1b044538c1216da228c209040a1d12226ca7b14ca0eea1d6c3ad04da249a1d6c1a90759112e61c849d036911265978d071659110e61c81bb036a320462044418f0e1e2c627443d9276252c495443b925233c44934439945a313a212d0c5054a431a1e9cbdd07a6284411a842486d30da461a4419880e2f7420c443783de07d43a244358dce101a219c7d50fa60a2a203c9bd080d10c631986470d0d10be5ff8c20885b25e45a5892a885726d41b08bdd046a20040fe828e88531a046658682884f2f6c627442588360d8440081fd084306bc147441b8f9e1f2c14543d787ae30d220cc7fb14161f3c3e588cf0515104e61a885f0c1a19720e4c1c9037a20121d7ca65075d102e3868b3488131c441f0c1bd0e8d0da61e483e110be0da2203c9bb051506ee0dd8c38880b201467287fc880721cc200c1e304750fee0d58203051d0fbe4bb8979189d0f8661a823d10e60f5e32e8ccb0cb50f4e50588ce879329ec53283bc876f06b414743b5986e1d1c66b8744876706b41aa828f04c2249a1d8cbd317b2313a1d7ca7314f630f41b683ba875b098414743ab942633fc50643a984e20a3a1d0c96b19e225a21c5c8c317822b7a1a1c34318790e264e187cf0c2616da1c3c9c105150e1636c8c3e8707099412143818f920d821bfcc3710be1c5c16d436986d230d41de860d14f619721bbc8f306e722dc4944369986a299430c865c85b730dc2ae8b470e8d0b5616d82d505110d9e1478355119a25c2047c08f0b9e30f211aca0b046a28421b0cbdd0ff50d7e61a824d00fe031a1aec24d03c608fa1adc2950d961c4c36241b5836a30e21accbaf1a02) (ReplayFast.packedGroup 6 0x3ecc32acfa10ca73e2c2c1cf750a7b14cc7af43279e620c9a192cf2f06490c7e796831e8a773ca418e4533865e14ec29e8f270a663cda29ec53d1e8914ee29d8f5285f33bdc17c43159dea0c52185cef3061514fe7778308865f1944197853f1dda160c77e453f8a7e3c2a328ced70c9b3b0c324cead0c773a6431cce8b0c6b39d4191ce6106370ad472643139be20b2a15ac537056a0c8c18d8e131bde0c4a15ac2b51c7d14de6ed83399b66371a15ccd4b05710c3e6a482b8859f0ce4167830f21b90b3e16790e486730ce429b830f21b514de16790e2895712ac84e8537212512ae25590a68a83150484d85372121150625590a48a5f14bc84c8537211d14be25590a2866f0cdc29c901e866f12348164335866a14e480e4335891a40aa198c3310a724062198c48d204d0c9e19383310a663cfa198c53d1e990c9e29d8f5a864b0c9419385331e790c9e29e8f4a864b14ec7ac431f863e0c942998f3a864b14f47a4431f8a763d5a18ec31d063e14cc79c431f8a7a3d1a18ec53b1ea90be617c831d0b063c1218ec53f1e250c5619b83150b063c0a18ac53f1e210c2e19a830b0b063c02185c53f1e1d0c2619883090b063bfa184c53f1e190c1e18383270592385c18f4307856a390a165c2cb064a0c7418a8e1485970ad472042b9861614bc165830905720c1c2a0455f8abe011c61a4633956e1b3c3e085cc8a13111c260828b0af6142222eca1d143211741a6440984361022318c15507d5165e1e885968c5b0f4461e8bc10b2d0a9e1538bf3183901ee149807f00f5148e61b87890a4512b61488508885f0a542564009801210ba288c29308a50e26149838885ff0bfc61b449b893600241f385108c5730d432f8cc10695065e11d8c89047d065661b819518fa065a1f0c3e1186d02c614b80b08c531dec61c46078f0230e221fc43f1881001e003889e8c0b1df461c46038efe30e2300c74f186d0e361c68c3c8bff000445845fd85422de22fdcae1187d17e600288f08a0b0a9c28240c7818e30d22fbc65d186917d632f8c348be70a5c30345dd93d630f22edc9e7187902562f88c3101290a6600082988bb327a461e45a5800616922ebc29d1555045614a8114871f0e3c61e4391872230f21cac39518790e4e1c98c3c8bab0a6c38245d3852601ea065c0cb1869030e0618c34818b031461a40c9819230d22e8c291005d06de0db8c38888b111462044b9854212e20d9c1b31871066e0cd8c368b9f065461b4079800601e20ccc199186d173614a86c48b872b8c61f45bb95ca30fa2dbc74b186d16d63a28c368b671d3461b45b18e8e30da2d7cae7187d16b61538c1c8b570024610456395ba30fa18bc2930b6d0c3661b870d168e1d2a023c0470ac630da164c317061a37d46fb8ded1bd60aac164830d1bea37ac34b8dec859330d407a8dd91bba37246d882c8861b0c342d585ad061a36c41648dcb1b660c2c29782cb06120ae42a083071a9231946a545ad861a37146e48db1059116ae6e18dc91b620b222d4cfd9006e3f6a0c9c193186d169e1ec8a5f0779168e738878d1ce50e2e1c58c3e8a8f0a4447c857f0a8d168651a8a3b189d15062a08d5c8a6b14d485d459f8a6a42e2186c30d1bc50b2e1658d888a5f14bc6cb459d987a230c53a89e48b371de461c459983c214a22cbcc3d07b2165646189ec8a530a4c1b785288b273afc4088ec08b233f645108fda8b1f3afc40b8ec08b1b24c44978b510ac230dc0238c348b170d041e883c08b131e6c0ed828f0b0f001414645839df6223477c457d9f0e25f47c445719682144a0dcc1b9187115be5df8bb9189d15ae1df8c9b077115a65b184c11651159e50e8a19189d15961e383e30785152e0aa824b048115262f783608a8b12740a584768a8724142a98928888f1c4c38c828a87d7094411d438583da07ac144433387d20fac195c5ef0d010c460aa823a859b0e7c5108c3c858b1c9c394828a85870a442a342c18e461c74145411f823e0e1461b42bf86660cac1dc42bb91ee2cfc49840b59882111c21f80b511a60aea156c9ad13520a2a005c2bf0a860ab416182c71c3a0b140058db1058236e418882ab1b99002e18882ab059a37446f2800b1bfd150e15a8e46857f396c72c85431c920afc7254543858e3864190832906330ad472242c78632150c1868de5058e0b346e945439bf60c346f08dd91bf237b463d8dea861b0b1c6e78db105930acc6da42c785660b046dd42b3861a150c2a282c70592150415945458596362a2a1c52f1b3115066ac85851ab514fe78380071e1114f67a080051e8514ee7a788fb1ea114e68098a97202914de61f908d16a6422a29acc3f216e2f1485a430fa1ae0a9c86c42cfa1be002487042cd858236fc167852f059a3672160c30f0a6a0b2c16045358a5e366a165cd85059630d40468d868a673ccc4698f348a6304b40df81b8844f3afc1138ec08a5f364c2f88d948a5b37ac6f686af0d5a0a3a295cf811f2a3e5c7c38f891ef6327c7b84529810601ea293c55d14ca10ea292cbc30f722eba291c5570e9d148661f823704622b7228fc92b1262156c118828e8a3b29c45358c4e8a37203440583548a3309bc147451797e62d14595451596b22cec5974513966233d4595450f8b8a1f92286caad0a172d0459745098c16153c2a345078c12182c14544ff91ee))) (q (ReplayFast.packedGroup 6 0x16da413c31906512096738879b1ce5208e74b8e9e903330e43728603040e201240bcc390dca200c10386029027099411e47e1888e1f82408cebf103e3b02407c80103fa1fea3afcb5f00111afe20c81a90925129e61f8aad11862cfc1024277894e30e2083c2ed05ce0a22013c02707aa0eec17082dd0209009e35f897b004e1d3461c410583be0784144402992da33bc4b7402797ba1afc00181e30fa6093426b81df03c21d7c61e873f07a2022c1dd838d0722029405e82890052009c24180c3019a099c132825f18f201c408283f107fe09dc08347f98aea25b23afc97b0ebe2ef45db8c370fee09942ba85ef152225b43418b5916be0bf23fbc251028e08f2244cb4709111fd67d88fb88fe739c43c98e728fe33c8c2308f248fd3400c1ef90048fcf179c50881af10011afe0f187f103c62f743e98a970fce1afc5e08c3e8d7f30f435f87dd01160e4401b87e88fe31cfc61e8bdd0fa62f0461f47eb987e2ab459f86d507151fa650a8a11119a179c14747e797ba0f4461e87dd0f291f8636385cc8fbb2f742f7854903fa20023e9cbad1a0e2eaa07fc8090fa5023e04785cb018503e66f68deb01f203fc14647db8b9a0a2a3ecc4d509fd1f56147834d119a285a3e9c80f189d1f467e88fe68f7705f40a0860689f3044c087814109f11b1603086c48f63050c09d86828f5f233450a826d12e51e563ca87ad869a28423d3c355051e23344b947959992179c3a1478387a20eea3c0c8bf12591dfe2d881710b651df62238b2a8ef72d441a9430d861a1de666784d28eef058461c4775859a0a323b9d095094e425a3b8c14102f61a0a3b7c80d051d1d9e40685f28ecb099c6264761877e32741dd475b9d3e3aca3a6c74d19de1d6a3afc55b0eb11d6e2bb8b6312dd1d665a3874f925633a4496474d8aee2d8c4b6474b84e2284a1dbc5ef142208d41db86868e93203440042bb86aa0a3c45f82ba8e8f154c1454745901a179c400474195221d023a1c34d051e233450a47418bde1604340473f87a20efa102c465040a16ba39ec239190a08fa39dc55b125605f4269454d8a9a0b0a39cc6e51016200a39bc68b198e1a1239acb3f0e67230c0b9c92902e624c224fcc3d06860d342e4849e898b156434884c48e5f1a3c2f286868e5b30f44618bd109251cae2ae8b5112511c6e2f5831687f71a441fd47118e1a1c941f58c368e1f30d434785c506a11c1661e8bd10b391c0e5ac8b37166516d60bc85b48df70a2c37d82c28e03200c40086e50bc60d5237fcb5916722cca32cc3551032196237ec55105851bee38f871b05151be64b4896d046613e237bc55305851bd601c84628de7046c378c12f02291bbe3908b6316511bb661e85c117a21b82375c19103561a1a374c711085d1b8661e88c30ca51b7e61a85c70d1e0d4236ecc3f0b5e16ec45f86d5051d09ae2dd826b08c917fe45c85fe8db71c5c428419583c2077c35d4091812230d2021cc370386010c0ca46d98e2e2d0459a4463986a095423146c5807205242e846c3987a1384041838c882b105c20a82888d8306fc0e1828c8d7f2f1461f45718e2e15c20b2c03b02ca174235ec61b062d0f7e1ef8a7518791aee17982f50511198e55a8ab7051519661f7881306a9195e55a8655919e17fa329cc3d14be124a328cc35019631c4062464da08a4162198d03520120cc2324cfdf1fe518ee7da8fce8c733ed47e446359f1a3e8a2efc3091eed16267b08f768a7f3d847be453b8a7e14ea2c1cec51db10c8e1918eae8a7b3a6c75745379d363ad218dc31b1d190ad615a8e688a6b393c7344533856a398a281ce4f1cc5140627986591fc113ce27886571f9513c627886551f6d13c619786531f490cbe18e85831f1d0c76184853d1ef10c262788309063a0cbc79544f18a663d8a184c4f10612194477844f18952193476d44a986761924763433b864618ec7584323864618e474e4323863618d4747431b85c60c8c73c42e3856a0c6c73242d58526004c19d82e2856b0c4c15a8e50805f003c006829100ba0b5401744a194de0a7425043f1952e0fc2229c79303ae1622221c9bd0b7a0a4c3e185eb08a50ff614985df0885027613b809c85630ff4158445f8952117a211c4a908450abe25482ae87eb13cc278412589e6049204cc4f301310e9e28183f4867314041d3422b8a0208aa091c50102450ace159866285970acc6ee82cb0a6e37ca189c2b306260ce46ef44ab895614d232fc4ab0cbd196e32d865e8d73419483d46b7a0ce41e235ad06520f11ace81e90528d6340f482846af9ffe0cda356cfd71fd91a9e7ea8fec8d4b3f547f546a19f563f0a34fcf831f3119fe7c28f988cfb3e0c7cd467b9f0a3e6a33ac3271ed90be677282f88ce73b9c17c466f9d763b42335cebd1da5199e74a8ea68017002c742466580163a0a331cddd06250ace33182b31b6d198e6d98dca859f433c1674329a19a0b3a190d0cf21a50c6686690d2858f0b1c7364307858e39aa005c2c7001639ba164c3071ca50b1e331831906520c8416482c71c35198e1838e568cc30c1c72a42cfa1a20b3a212d0c3084914d685985348cbf42c429a459fa15e167a32ed0ad0b3d12ae84484aa8cb7421c2554541a10a150229cd0830a8114be83f852e866f404419b4335a01e0cd2246d00d091a14e480d448d891a40a232ccfc70caf) (q (ReplayFast.packedGroup 6 0x30dc2ae897e81eb30d46e280f48a6314c461c4009911e0022536c36d09c2136237acc3507a21bd461a4a67987e1b4c232460398721e14372860294c72d6c5b0856694af1d2c40783b694a317b43e78360949f3afc760858f1042313a525c169001a0b9401d8a4694933b3c7558eb2948f17441444a438afe1c2c2a782c2948312fc408828e88ab115462645478e16151a2e7cc3704a2173a51fc80f100210845074a3d93a6413251dcc97072128e62e3828e9453310424b843e9443115c62046538116023432946f182ba1bc250ac11f0ac5284e098811494131f24502cbdd176528062df88bb051527ee44087fa812327ec61f408d811a02424fec91900060a324fdc5fb19a216ba0fec1fd0c0927e65e18bb293ef30e40db8c69037127c608d8255041d27b65a38b3480a72cfc46e402b80a600ac0db48ed987e0a2c33188ec93d715f47c849e987a20dc43b041db926205cc136828e83af39c473981d703b60a32267c68f099d279e3428cc50d11026e107809b042527962c0868493c730dc36b8b410b6108360378069041903d6155831301ea376238ac3410f051bde30f87150af61bda46bc4e1071906fe61c812d037e06da3f4c29b051d17fe33185fe8ee729bc53c8c4e8d5f30f446b85da8a5f1fa435743318ee61fa4198430f861e14ba246c7e9091919862b086608a771fc429d43098ac21fc415c83091ef90c7e3f8831e8953158415c84a91dbd0c963f883248ceb1fc433a43078ac20c1a164c56105910ad615c856105690b1e2b082c689e30ae43f8856109e23f2218ec5610fe20ae418e45df857215843f885de8647158415c83228677158415c833a89e70ae43f8856109e50cbe15c85610fe20cbc7d145338572158429949e1857215842548ed88637158415c831a85c7158415c82e28627158415c83128557158415c82aa8ccf002c333465b861e196a255c30f0955197e187865e8a830c3c2a04539861e14e2359c7730d651ac63b986b0866b1fa419a43378fd2400419b49df8ee640e24e9c7732075274630886150515273653c85ac9397184430a82d29393056c0af8288938f182c39186fc938b059c0b482888ad31c942b449a9822615cc2684523986e148c2ab87891351270e23a907c8193032463080c68bb3176c67485d8935f26bc4d8828a9383125c09781b0937302dc1464601986e18044d4ccd109a5267601d80c293373afc1128ec09333301c0cb499785ba0b8414449958f92264e5ee8ba69323179c507498f849a065a4c6c14f07d51bbe60386ee931737b434b8dea930341dc82a905c92ff21a42d8496ba0d2246483549658572158417182690636168c72f4961955a30145d8495984aa030a4abca8514b52556045808d0925254e61a80c518de03224a8c8f311f20a2a4a7cb470ef9253640685e30ffd1f363e287cd128709340cb493b88b23102462cb3f1665199654b8a850921002e2b08665118a397442e893b00152316183800a90bb20d47244773a05e2af481845619c1e047c708430f9882425c3b988c485730ae442e8c350ac20c3a3f4d00520061fa44a0ca7b186924ee16482c6926f09943fb493580c6017c06348e582a62392492c1551247125423b492182a6237a48fc23304da284a48dc2610462284a48ccaf915ee0a3a30ec16102c62caa2f4c61d0bd21a2a48bcc350dea0412483c96f06ca0d52310c28b058218842bc82c281eb37b407a8dea91fb30fc45f893104de158a478c3d1078923be61f86d511db22e423248eb8c3a188414548e984da08cc50648e7986e1e24186c70d0619239602e88de91c730145568bb291c330dc14584470d961dfa46fc0390ba104fe09f81790d0504ce099812b0d011d2e343813d0d0108de11b874a91bb30fc14786dd117e09bc49848db97ba1f4a262cc350d2215642628cbf0be91d262f187488d2b1a4c34a8c4e898b131461a48d98d1e178c34548d79982106246ac28f0aea1342468cc3916c6160416086f891931a3c2f18686918f125c23b4193925e24c42b088af032514462f485108ebf2f6c3af48c596c630e245bcb47081522d65928b1f174d22ce0b088b184ca120a457cb53187d22b661b8b510dae0ed2455cc370aba2d1c2238200854f2d0c15348a996c616044b442539256094c49442ff986e1c3417f486f90de21a411e88a7828e30da15bc2b7053122961368233141d228e2ba869a914300f42e8469b8bde10a22cdc1fd0b351a6634d8699189d227e12881550479227661c87850dca181a3c0c3550f020a3a44dcc390f0a1b94181489986aa0a3c45f89308da3082430342ff986e1e1436882ff196e180244bcbd90ebd22563c2828e9127282c3d78a1503420a3a448cbdd0bde282a43ece7103a239ca25fcebf10363b02165c5a31cbe140a159c3550a3612fa155c2b305560b2a43bc0470aba030a430c2e105ba041242ec30f008e0ae242ac3550e9d21267b28f7a908739c43d18e72907741a457c906a80a3031c02880c2906b39c40e38e72804f20d43b083bf152e009c5ee87e71076210c61c871116c61be43d78577051d210e1268196907709340cb8c390e222d8c40b483992f61d3241ac3d1187a20d45e08c3e906f175c627483587aa0f7c1e88c3d187e129c39a834d0c5920c650f85e5142120be824905c9057207c1474829970a2e0c59547798ef2) (ReplayFast.packedGroup 6 0x63c37c431b983a36c4299826910ba0c6a611c21d189915b661c858116c618a22a6c56d0a9928065a08a0081772cfc5568b2a814302ec050828c805b00b402b84b49843156c147409f813e085a54ecf711539307e85e8be1217d29267ce8a491f3a269c7cf4a49987a0dc47cf43519d722922112c351196a0d2a110c22504420a320a6c725029a30e260ece8703ca3a2260dc3d507753056080857f18292fbe82e8fe317dd243e51e906092132424487828a9487160c29d46178c2e243c5214c198c72192260bc3e9077930562608028953326fc4da89a315320f02189cdb11bb2262c17140f59b620c4c07a4c13866a3dfa608cc3d14e6172c2764c0f87a20efa606c8ff120a0a2a601cc3f167e16ba189c98b06252ff661e83bd077229d44df841897f72a5c2f783aa94032cc467b8b2e894b30f43578a01094920b612c882d04750f8e08f846487970f8c1e583bc97f3092c0f1831097ef15fc30b86fc97eb0c2c7648edc86c73e1c1b18f8897e3078c11d4bef891a4122036c38d00da0e52185c9a9061514ee4d4853a862b26a418a4673935219ca17cc9a905f10c764d4831c8bbf26a42ef432f93520cba5f6cbb50d292fae3078a6514b52fa639088850c512f9e1ed8c3c97cb2fcc5ff86948c671b9c3194b5d8b7609ac105828e940b26d45024abf8c1a216c42849db821a042461c858116b927565588abe90473b345248593104506a60d489db13aa076a5f1c4d71786083a40cca2112760a32302cc390aee181227bc8af09ed205e40c8cc9102d1eae73887ab1ce526167c389851f1127f649d89fc84131dfc10485b28e83221c3a049dd93ba276c2b14bdb90621d0a5ebc5770f1218a21a1c34318792f3e002828e93fb28844fe4bcd810a033251cc259111a09021a1ca390685230661e8a1b11811c1e08081090e0e1b3437387da97972adc2174bc98e4a1c3411d87c3849630da3e0c7c10f860a2a25bcf87096e3e225e2c88d10fe0d723a6c4f90e992ee622382c5058230dc61c824b032d2e964df8ba693572ab460289aa974322f451985dc93533bac12c8ee8858f26a41638b931ccd0b1e1638e7e972739c47398e5f191a39725c2c25d18812df630a86fc8fb7198c3ed4b7986da1e0a34ec4d717820e420eac69d0d460a3a0c1c18303aa0a2a5bbc5ef14ad2dd64468881090517ee467857b051502ce2f7874a815f02bc0598392817302ec05c8392867f30d419f82888b7730fc2fd8ceb0b752dce30d861f05152dc60e281c118992dbe5058cf91419295652a88fb07752db654b83b896d72ccc66d8b2896d305841224b679c9614d461b8e7b1cfa20d472e850296cb0fa4083849096c3092c082823a96bb30e4160841296af2204306868696ab223440046db980e220430686da96a7301c1628881169b18344284b4b96c6102a5a2c24d047510e6512843896772a2459bca9707791a4e43d86930d152c66045820e9183230435744ad820612b2587c24d04752c2e45c872a96132a4434d4afd842a31d410b49ab9356274a256c4470959130e61b824b09852bee75f82211d812b5e61e839318ea0e5255cc4e70a09274e5e086f2938f026c146477d96821df2335c66b1d563ada2fbcc3f178611920d2c5f5034a17da4e0c24d03c60912379cba919ca2ec2359cdd91b620aaa19bc1470b321aec0ef86f2863f0cdc359430b86160c7a183c3071cfd26a61638e808d67274c359432793a6413a192c3250fe20c9c7b74873864a3daa19ac3251ed109de7fe833484bb2d9c13b425984b230dc12e8873186906561268195041d256626a8ad68bff042c2ff4915849a041411f486f93462ae2004cb6100111fa608889a88aab154461a85530aaa256461b415d82ba27023dec85b10dd1c4639087108caf26ec32b46bd8f7a170435e42e5828a1bca0b2c2e502c90ba661a83d106ad0b5600682d4856f0ba415b4547920a271a1b1c98306c626143f444558aa6151a227d06920d6113c22a46f188221bc22ecc5d91879225e54788968a6b198429a43898b7e17b41c44913922a244c1454af9968e094a577c8c3167e24a2574ca97150a0efa573cbdd17592b96207841105112b8e2ac892e95c3198c5d542b7881e0ada56fcffb06692b7603085d095af0a2c16086e70f6a2afa56acaad17822ec2568c88d04ca30e45b182c10afe1be2564c9a3178e2b1e3dc88da958b1b9c55f4ac393462f745084ac1986e153c4f14abf8d9e17324e3c579138d234661c88a9119e2342302c7890c092aee446873c95732f1c5554ab3849a084a555c7b914092a0661b8c3f1502278c38c84d495532a0461f4aa787d20f12552c8c30e551ac626a84dc8a5f14bc35843a385c60c6c13488351cb9019e1d185911879017e02f806704250aa623082a893bf3f8c246c9df1fee1232551caef20d52a8673883c91ce5074e73881d31ce522560368073042501a6034806f04251f1e3c488948f8b1f1c3e2828a8413082414743a39fb20e8c7ed401f803e007407c898b186926064c08538953f2f2c2d64a9d9f0e327c7c446498c920cc21c0c903070125b62c0896c9537298452d4199986e066c633819895330f3461e4a938bce207c546c80119aa1ffa543c14f02a60a22064c0c918692a0636b8b4108c929fe61b855d10e616c253ec20f00d6085253cceab0b2625fe7598ec8911f)))) (q (q (ReplayFast.packedGroup 6 0x12961e683ba88bb0de41bd8c9a861f412c82e90770a7212ac18c830f0651104e209862914c21b9c3cc845d0949322602283d50185321e270808b042531ce4858c1c957f1ecc55f4c6f8b02221c5844485828e310a187c485061e41cc81f864c98a33d74624470581960314328808d0e0916ae5ef85aa83b339c40ec8e72989314fc643857c8a773a5c755853a8bbb330c2ee4c23822e043c1a142279d7e3b041138c22988f32247384bef97de41c24fed06913fa41aa622cbdd11c51e4e73887931ce52e862b9862895a3040c07b8ad08db7217c36d465d91f2182c32e4a6b83c62c3a525cc3d14d62e82383c10d0f961c1a339c011001e292a192c67306490be617c83248ceb19cc33a442585f219d2190c42506410c6621283188d4331143504c15988a3efa607cc451f790c1e1838c48858f0b1c62443159dc60c525fece7d188d244e2488bfc8c43244c3104bf798a230f24eacc6f186d26866398c3c8cab268432a490381ee3052416c90317ed12b607b84ac8bff040c2ff441f957a107a3dac7b513a915862de85608b97172c61e46f783ca20b2112c2251869060e47c86f682bb057461c4121823e0482050c073014104e609c8182805f054c0174a9f86da303a07ccded1bd6328407c4a7786da0f443b049fb8bde27ea4f0c815189d052653b8a9e828b05240a282888a77278429d4cbb85ae0f5460b4cb990fe32de3d9885099673f147e647e982261fa2254c36d06090c2e254830a996330fc59f88c308c932be4978cf3124d32b61e883410ec118d654486348be717942f9411b899e046c2684cab84d214da654c2d709912ec65f98bbd17610dde602890115120dda567c5730d052b365668ace96cf2d9c6234b439872397c41a831c90db2fcc5a1886d1399329e4cb88a08d671acc07a89371b85167e824853920ba12ac83884250b3d276e61c888713b5231655688c4994b09941224ca396aa1ef264fcc9f17a230fa650c00503a9327e0cd811f08c9326e543823a993324345964c97864e4182625c57513cd0cee61c8e5f106a0cea4f5cc4b13d532567bd8c86992704141224c91980e2e1455688c511ed276e37389da991f3b8418a4819a0d220648354c8d9cf6311a596cb2d1a062ca24e9caad13a5160e2c1853a9913114c7394c879f22312a2e7c0450b9d31f60f381e905112cce023804512512cbe5978cdf166508461088c7d04252db61348ea0904f09a429e45e38bc62db22cfc827061e12162cf8484990b3f34640cf9118963ee2628cbc118a1300e4618c02833330dc1258147033131fe52480051481160e7558dc3186a3764191898b13c2160c2c98e96985b3a847558a791d6630b263dcbc1176531e676e830a8647370c61a8dd913160c8a567cacf0831310e12581e3188531de2ac892a98eb092c5f84c7391862f0435f4c71a0d224648354c6f8f0a1b4c2db46d9980e2ab436c4bd797ae30e202dc05b02c90b0e5b9828b0af60b0a635c71713d91af601d85d08c6b297c4808a5a83530f5459f8bd10e0a165c2e08c0d035117ae2f586bc8b13162431a4c698f6a1edc1454c59943e176262bcc5913461f2462b8c3e98b3268c62c81e303ca236c5e08c3e98b311bc2418c591882125c236823b04b2268c61b8c390e1a223444d8c3f17ba148c3ca8a970cca22ec63448d1987216046658a9118d618244684c6b8bca1a0a634cbc10a46307a633ca910bde1a1a632cbb70fa5318e631828a93db23dc4f646db8f921b6a631c2910a11318637385cc98bf30dc2ae8b4704012f6e5488bda98bb2a5c54483b8848f097c123824089db230c2764991943e264262dcc370f12155c2694c59934630fc2378c5518ae2f045fc88da98af2f045568c0717ba2eca62ac1e50f92092c11d4a6194f629841dd49d58e3a1b9c4ea4c53858a2352621c265048922ee53d8a610779195645d86548b97172c62148d5967e23dc59a45ab952a16aa464c8c911a914462df851098a3230c2494c1f91820d0a3c9c7930f360a3a0fec20703f9307645d865696db046408b84cf0d1632ec4644a499d7e088476047e9899e1fa42b9811b998e1a2a08ac11b022904f609e81790c5126a614b828e8b37081c2cd45df8bbe18d24b7c96f197625ca3f8ca8516d90926124825f04810a6646982988cbb15ec37e45618f6e1442280c24904be08f21d1c65d09090cc660e8db107450ae65248db1183a26a419887f1057215842808ff292cb30746d889648c6b292431a4309983a36c44d48308895336c460e84a88d432924350448f9492123a15acdb1056913c65248db1183a26a427845df9b6230742ef43239b623074191433b9b62307419d44f3949230746d889a909e514ce6d8853293c336c460e89e085c736c417142ab9b620aaa134cc1d04d1199e60e8666801730740058e951d51109660f8424890b307c2424c4b94923e9a624cc1d1d25311e60e8e90988b29247d4448b8e422cfc6038aad11ee122a621ca730e5912f625e868698772a442ba87a698670d540144c31952215ec4b4476f87d20ee201ec80b0edd00be01e802e91532a444544c2f98161864428432f8c1a2a4439788d4863b30745248db1063a18d454e832e9233206414b891897d330e42b9879b17d130b67658e970a792f8e6148be298572d0438b8b2a98532f040458c3c984f1b3c2fb4c258b02) (q (ReplayFast.packedGroup 6 0x9fc2a5907d134630f44df89b50f0630d44dd81010a0e04d458b8b15137a151c61c81610dfa15440f7833318aa1f720f7d07d162e2c5483e8c3d0f06040461a85070aa21bf42a38c370db607bc61c87dd1156079412c81968a970a3c199872e87f72a4444684fb101e0d9a199c88103dd09fe4748261125907be61c8161186a2234336823d089a33a20b5c33d20f904d62a58a97137604044d18c3d137e26d483e8783186a141c2f78291188226f467f8b27160e2c7c592816b088e0b1409b8135186230dc34983330d122fec446888b187e0cf40f7827104fe133c57686950ee62eec4e6892904b2118412182b7020907be4df81ef08c20adc1fd454b934630f44df89b50f0630d432e43fb820a152a0f7c5af0b8624b45c3826d099e0fec0f787fe8ed322341b04635933e18d2024c1b9009206c20d9c769190606ca2e7cc370902173a5b3caad18550b2e1658b669ab330244da8d5795ce34144ca4a6797862eaa1c9c08107250ea653383a90b5d18ae26b84e1175d0d2e315834b0bea02341ec838c9aab2cfc26e4b19849a13840f18b1890d73f6c7ec886510d613c2513c1e309c2026a2abcc370aae16dc2d8887107a513c65138a2f189d0ae627886490572354e2c88fb09aa33f9424649f98f7e27e2210c23508410ac62308d510bed049e09082a90562049a0d2c1a50f8d35465a88c3e80e702240398210825b30e4360828d025a27da6a7c6d70bed01ae03580729a9b2f0c3318bb29a5316a4324498984b221da177c989130e0bba51dc089112a0e5a500cc39028e34a21c7cc3d14760e3a039cc3d00e628ec50042cb8cc230e472f8e670595352e74f8eb910452806039806b071d1e360ab8a0083971e340e58c389a9323ec48084909a8f04043644c03980630fa6a2c8fb01751d462ae8b510ea1350e1e88aa69a8322043ee4d3f94e61f9269eca7507a21afa571c97b15c534ee43a8ccb000d346e09888751006332e40a865892833d74665487d826206e22f0c5e1062d1bb661e89ad0dd90f661ec894089fb2a2427e41d79ce239cc0eb8c370b4630e443e8d1a9a731f245d3437794ca26d41bb4d37888e2cd269ac1e1131d34ce0f2898e854f218c5dd82a686170db45d2426981ea19847338c8d0a0609a46168e971d560c2a698c481124903e657d80f88f5b203c3d6498981fe26241774cb78c4632da5f5cb5119ad0e061c08bea9a5f157426944b391ee12ca696c23500791da64468768996f220465b4b4d91021f245a646a5891e1a920a4cb4f029134ae3a583b69a532dc40dc4d2790861eac147476584be1d92692c7890b6d348e11a87c6893f2f1c24f41db91862f0466b81db0aa6198c5334aa594e62a92666c689199a1a0a690ca730aba10ea66fcbc119bd2d3642f8b4c9a3f30fc5a886cd156e0e2a573c7c915cd34760b084769a37072c1464d19987e345e5a08aad08c9345654b83e914ad177624f834d0bb91da6098876903610b960f382e485970b2c42e8c8c9a271dfc3ca409189ae0242551caa320d1157e2af804a83d307a403d4d0f9a1e30fa688c7b1027e16da687c6d30ac634360ff820b0ff925fe74f897f18f10b2e29a8c8d05962ff2685c8810655342660389a3187e2f045568a089a072234407498582c209944e04983955a282233ecf710d3e19f47c38f89130a3dfc4c18335148234067648314997b206c5e782208fb70cd465e46c98dc61b243ed4cfd82221b541944b2f967e23dc5974cfb986a156434885f4858722041614cc1808a0f54062425d84ba330461f4cf78bde200267ac881119133ce44a828c84bb268c12e8c0713a630fa674c2590be931ce0828b6884bb30dc12e8c730496078c0cb4c73986e09740a388b1049630fc5e089a318e6236c0f2841b07d609042bd8ce899e323ec2244c1199f23042676cf950d410c8e6e18c351bb20c8c4c58cec918b23dc4624ced9486164c29d4ce9911a2c2461a4ce7883607342a445cf8b9e30da66bc8c3125124ce461893299973dc42be8588997320444cd8c4698af0f541dd49cb94e6154421d446f911a1cf212ec9a3188209746658c3e84bb11bc61c8c3704ba30fa27ec5ef1421097612e8aad1782236c3e787cb09fa1c9462a434399ce0d0a377c721180e1bbc42d89cb197113f660684fc88df335c62b846f186a339446d81e50f922c3a252c34109491e661a687990acd339e45e86ae99cb2f0461f4ce3820a2d12670c24b020a08ea66fc6630de50c86520800314910b3e19082ce99bb159c507ca1119de283a31acc0b0c4618d2652c3851949336e1c28b6899b321fc3d98a7899af30fc660ccc11996125c6204cd197a23162667c57f16f9332e6608ccb187230dc2458cc298b3172462c46bf8d7e076c20c459b8b36200a665ccc118ae30d23f4c1110fd133262678224998f21cc7bf42779fca09da53cc6e5101629e2662c3550f4e15dc0144cc382aa29aa402ccc9100927be0a881148fcb171c50f89ee8b7f1b3c23243298f6600f43f2431986320ca2249c5bf092529e64028cc90e711e4653c8c788f1f1e3c3c88c4e9983330464842c38bde2a4409982c2932333bc4c84cc1986e2e1459f8c75029a23dc22443ff85ae2a9a04ec3f1013a0ffa32acaaf0ca93296128814719491d363a68c38997f0aac2814cbd9efe32867ca8c0e94c33f1431c44ab86da) (ReplayFast.packedGroup 6 0x3f4424786ad1fce14bc56f86b5147a418483a865f06320e8c2a0907120ba41242468fe31f9a3ee4624832316c2392c0c485d0846741f462084970262015c50389ff11a633fc4dd8a29088a035c26384ef09ea117c22d84cf0d0e141c0e681bd13fe281c2148aad1146256c48c88d516fe16ea118cc390dce0a2c2a381d1a0fa26d402589a3187a26fc61a83d10f060bcc48b41b582aa315205cc05903690136446889e8097268c61e89b503a230d44df907d13d21e0c17a82f301720cf439f83d1186e012c4d18c3d136a074461a89bf20fa1e0c17a82f3017207bc39f404b85d209340458105017e21dc0618051048a012c079804d074e0fc20f7cc3505d2093408280db0489074602b8c37137a26ec4df89b5134630f44ff8a07187e0744223828b0cb9074661b855d168e111c83e87070d9a30e416d837f02c222cc19e8b75085210c421e41cb846208cc49641b18d96223a0c9c6150dfa1544234415d937a26ec3648406826b0a540ae828b13a2161437e40b993861e0a031c0711371015e09a805700c6223461c84071376106c3738548815f0bac3b7409396c630ca031c057187204d420389bb083617bc3738063090621fc1b04063a0fa055461b8707187d015e09a8407052a26f416989bb083641f462089a3187a33fc4df8161032623ec17582f305ea119c23882df0d760a9402b82a520fa064c1758135080e0a5435d847111f6058462084971376106c4d18c3d19fe26fc1538131039a1b8c0de85ef00c6146c1aa8b550e5e0a5c0d880490b0a024c3de850f178630fa049cc3507a20204574896915fe024c83e82f505e6094466d81ee812730dc057828d039616cc4c485b680c741f4620849702c2064c47d89b505d60a941538131026a101c2f781bd1376106c4d18c3d19fe26fc031880d16aa06c42c2897100522a5c39f8c350f7a143c5c481ee80c704d420382a70dc626d483e819305be0bac47d89a3187a26fc031907d1882125c0b0819311f60bac15282a7026204d420385ef037a26f416989bb083633fc2c281b116aa15d401e8a9112de2bfc50682610bed018e4b88029152e2ba457f873f07b230d43748c3e80af04142cc8bb90be2018c02b81310ed209141258c37085e30fa02bcc3d0b3217c483e81051772058424b841b0126000c00d804904ca1da41fd81bd0b0a06dc360805703a230dc1748b4705a1024e61e85990be241f40828bb90106058424b82d30836024c61e8083020a0f4469a824d180e18ac05789c6812730d404985f120fa2ee40b0849705a6106c61f86c901722cfc2f881bd015e0f64374827f16aa06bc5488a0c84ff120c122824b06fd02e63b4842f0f860912049c28d09862d1c2ae80930ed206f436d8b6114fe08ea049c1b9090614c40e5885f09a5018e2cc85f1052e024c03182e915220eac05c888d1102120a05cca9120fa203c58488a306aa30ec1478aff04c209fc65a8930815f02e40578444854f41f40c982eb026a101c23888fb137a0b4c4dd841b1882268c61e8cff06b630dc15385f1066d0a9e15386cf187d0a9e83e85cd162e1ffc28d896e854b41f40c982eb11f622a20c9c135080e26ec20d81930dce21f20c9c9a3187a26fc4da907d0f0631044de8135080e26ec67f833d09220eec1e783c7032626ec09a841b19fe09942f78b55080e22342a481bd0fba268c61e89bf136a1e0c61a8a970d3626f4169869517f606bc1478574832741f41dd83d9152e30d40b0841b057641f41dd83d9152e05843b783ed11ee152c61a907d02c2125c169841b162e2c4c57f8b5916be22c41998c3f0d920a9c0c9825910ae2da40f18baf176a12cc1f78c4f0ab219041d9889883270a9c1d082a50262173408f848504962ebc5da8adb0326346c1f742a593ee06c450081c70b0a0a944b883ef06aa1aa469d454b8a9622c215dc5ef09060b145ab868f0d2230fc36482ba90fb221c2a447e18dc61f82397c87d0ffd1ba61aa88f718ee0aea363ccb512591a5661f8b3f117e170c1388bfa8d27161434d454b85a6301c16288d5187d0ece51285d687431ba436681310ea2071c4fb4333986a30dc1bf885f0aba1cec363846906ce0ecc2f38a0c826b26d483e89a3187a26f44df89bb026a0cf4199907d137e268c61e89b5026a0cf44828291188233fc1798475074230d42a8854b0b0a15fc61c826502ba1aec349869486671e0c1dd876f09220f6454b8333187209940b08483186a15444828c07058a19b461f8aad167e11a459a469584ca41f44598105180e09141258c3718d62ab461f4693a0fa30f44df8b13161a2bfc4a28469125a29ec23088b301061f24315838c8a970e8461a813520fa11d44de89bb0a9630e4458866d920a0b145be454ba0fa26fc09a83a1186a1544175847505e6241414889bd19fe26ec5b182c1199e25a45748a0307b2152c54688b3020a120c11d888d04b210d4483454b97322e7c62a89ed186d0e8683e82eb137e268c61e83d115d20ccc83e813505e60a4461c826502d50cce2bf8b63074107be83e8b13161a149461f416b849a31ca09ac291020241f44de8cff137617bc09a88fb05d60bcc61888a90af62a4458b8c3912e21974161897b186a34cc1fd8914826b121c4dd8101134630f44df89b520fa1e0c61a85070bde33fc54b8135162e2bfc58a8bfb02d6154437e85470a9a))) (q (q (ReplayFast.packedGroup 6 0x70c05c45b18aba16c22f9c68f143e17ca3bcca970bde2d5a3bacb510ac5117e145895108bd014e0298c3e8d0b33ac495418f831e1a140bd828e87bb240405d423387ba08ca3b4ca911a15064640181910ff506b62c081ac8e7704f4567472f832e30e238fcbc30dae2ab465846fd87a221da378c105161d1b8e2a98bea8d9730dc2ae88ac8c2330dc61086108d93268c4f48c3c8377179c50f8a16837330e40dc8c6d03751b1e2f78a891102188c34346c5908626a40eb46b38b022a4444385ef0d051aa60f189428c4f2ab43544625919a2dba30acc3916c62f5a308cc370e1a1f1c3bc44df8b52000c0da430b911a21fc11e4063987e2f7431286150c4e1844422884f155a30d41e883ed0616137c03187828c4b18440408c39108a20f44278c3f1aae101c37385488c37101c50446118c3e186c3068c3f0c22020461c8845109630d4312828b1172254432b462598c22b1408f8b188c23189461a86150c22135461f46258d6629dc312862709aa30fa359cc3f010230e45b186c50d660034148800f04fe189433146b3907a0204422884b102e094461c86b30c4a189c26a46c596f2189431384d48d6723ec54f82f3152e0e146628bdd0e8a2a4c64346af8e0e0a2a356c08b144d1aae33186a997860fb21e3cb5916be03fa040cc3f010230f4422884f0abd08be16f8d1c832b0b7c60d4081987e0f1c0ca86230d562f8461f83c718820dc435684eb167e1abc3068c3504a21e0c17982f5070a329404086bb052a1bc45b9811f117208bc23241958c4606543068c4106e230d43c182f305ea0e14354419597ba1ab40ca860d18691abe53b860d18691ab6422884f155a2eba355c6ab078e065461f46ab8c1a30d20cac9cf14a60dc41e887830c1a018e12884d7178630a434e8195018e0144031838c8d53103453645d796a2175a34acceb125d0f1e34a83c70c460db4620840d02aa09443c18a7705e60bd46528385048a183413382e5010209fa34ac60d18690f1e1e38c3e87cb092c64943c7909e355a16ac2f5068102761f283c7077d02061bd81ed186a0f4416a80810e7e24d40638095017e0272344c97b0ff11a0652f8cd68cdb30fc36b8b4104d5176e2ed86af011a030a32ac84d10820fb22fbc41b17ba295a2f5ca8707d5178644685ef0d0117762ee82388997079426545dd911a2c222ebcd4f187d17361268105048516e62468a611fc904ce2f781328997132c5d345b38bce287c5ee89a313222b0a292caad0a49157e5ee855e8b57242c32a455f93462ab463d455182621fea2a5ca730aba2d4449945318d8e24c2295c14b118d0cc64b28331186d06860d781a10ff9146e61e810f022e0d344d185da88d7183c544846a8a170a2c2bc86fa860f0c1c73882c70592392c7248c8b1ce505b60ab816c89df2f7427745018abe30da27ac3d51a79076e0ed8c3e835306a461e4343987a29cc1a144c78bba30f2261c7c916a512ce08487e089431cec61b4473825233f2238c9b5188906c608681b0837f2a140df4285850a332a234c2eb1a89119e6608c3488bf1c7c667445b991230d2227cc59187910f66688c3c881f220455f43fb8232308a1f6cbaf19fe2ea21f3c80510050f0e17686c4829321c40a443b3903e32f21d3cbbf10d90e8644585aa86c326942f541b5836a3f6200dc2df0955006600d801903ad0d6e010801d03ad0cde386850a866702a4056843e8637011c061430389ae2f0c61489f085b72ab46aa42d38b72178202bc05718790b2e14d85a885872eec5f642bb8f8e0c0a153c075041d0a9612c885f047d0a7e5118a83094109fe35d8b78846711fc55c4063823a018a118cc3d01160e340e8cc3f155a18aa0d8cc37088e2d1c0d841c5879e0f1c5b841bf952e0efa0dacfdb00ce1dd20d5c3e7078504d6267828f0bca1a2206cc0d90199015e14f838c8097012c1258056819330d41458c0d0a0e154412984cf0be9015e83e89b5009630fc4d18c3d137e05540df848b187203241328245038a015c83e89b5091630e44de89bb058a2ab460388d512722d645af895b188226fc47b8265134630f419e804b02aa06d44f98a0713fe33fc336813502ba06ac43a8c4303c2074483e8155167e2ab462181e1175e1aec5dd8bb5089a313c35586e883a32ebc35d8bbb046106ae83e8b3f036a07440f088010d7606ac11941d1955a301c46a8b5916be41f40aa8b3f155a06d462181e1175e200435d8bbb176a113437485d713c1071661a83d10f060bcc48b40c9937a26ec0df82c5009630fc59f80c90202241416140c9910226f44dd82c5180e41f44df89a3187a26d419e8aad036a015c50389ff080e057414a81c5186a0f443c188fb0d762cd404088cd12b607440644233889a1ba2118cbb5089a20da0e8c1d50d0507165ab8b530c8e190423984ce837f41f40258155036a015c50389bd137608ec11e888d06c208c402b8a0720fa012c0da8155047a22341b0823b187e27fc132826703a210a43b6903f20fa310424b9055137e268c61e89b5067a3d7476a804b0d660b2c7558661058e3a9475b8823191e0cd4005866b084a397c6ec81550a0220d402b8a07036a0d840988cff101e27cc7ed8fc513fe3fbc7d88429131616140db81bf038607141198471081a103c3c183bb2152370c1e783c70636113c6168c791eca14ac7c08c0f0cf6) (ReplayFast.packedGroup 6 0xa322a2c2eb0a89071e47b81c694df005c00a89970949143e287828e8f4329bc4bb892a8c3318643d0449f987a268c24f47a19812255a2dfc5bf0b5111c65e184708a5b210c29645fd8f4217f2583cf6508e526b65b68caa8b7f1e8420b447395ee2c1a194c6d717862d44239878102320ca2156cc3f17a226b415684d50b7d2006479880092af26d44ab49e5910a27925fec9a317650ffe1b683cd07fd1236246904897f73a5c5b348e78ab6239a5f6c4eb09d2313246bc08b11ad127e24f8c3c97d730345774be78e4e2caa4ffcab91d2e352a3decc3713fe1ef23bac775187d2f5e548889097ab0f641de48c782c2231a3f0c7e11869255e5328956827704ec4964bcd911a220411c4bbf9512188c5d4c8810165116e22d8c34900322e432b44d18c1a13420d9c801151a06cc3ff4b9f85be315a021cc37029612040214af5a0d22bd4835441d890210725c3c4071aad26564dd8994953b33b454e86a092f303d44bc8e4a963f397458f4b0799422c1c54eca9d1ef509160aa824b0489124e61e89b10925233612c8859047516c64668a0c824f30dc5a885b080830a34020803f024d2df661a83d108c503d607a8c8d17fa2e4c2814b7184ca08e225ec0c3019a183434b84bc8dfb022c37e4b6f9486075c4134b6799562cf4579448d891a137c7f14b61872201444dc4b5d8a063924125838316af37644c5853296a7323442e82aa8f33209c42e853c84db28743c78798840f1b4c10385b684c30984136892c8d9721a43654b3d9d56209a59ac87f0ff50aae1558c8d17fa2e4c65f4b1f957e399c5fe89791c9632fa2e5c5cb18792a7e2a984d48dbf14d45b68e4b0b462a7c72445cb91862f4460885ca8ccf199c36f42f98a6e2a6c3358ab905f10ad655f82b4960f3e5c6074af99f2e3052350cf970d4121ce7ca8c148cb321cc32c4af790e63e0219ac3350cb10c56765831495e73b2c63c4307860e3a8a005c30700150b1e1638ea295370b1c7524537858e002a198c3310a6d14f6198853c8a6b0cc475040f581ea14d2330c0f50cc10aae155853483530f440d4450b96e6142a431c7cb1a8d13b62768c3c8c0b078c54d41518c0a30e2032c065187104560a881148ef32f0443146c987d21de22ebc9b50d91096e2eb8c3e8467096c11945e184ca1782259c10d096511b647d846c88ef26c423b44cb957a132a0d8c10903612bb634b80cc92af23d44ab46df8cd61b7a17ccc8f05f11b7e36f82f895c72d8c27f4ac585be0ef2256c91109592afe15586608ae3301c5568570895b15ec2564ab99d56164c48c4a21868e0332200c24b0801116e128845a88db2e1423684488f5330d41ef80c68f4b1e943d48566836730e444681310365224e1ea82df077920f641e889293e3022c27081e713e1069e04589f0831b06340d388008d2b0d5434a898889db2f4427649698bde2a24505483d907a25a2362d06920d62bdc5108e711ce600643628c71186e1e6c54fc83518712a6e0f288da9517081435f4305802600341a0830494c3138426cc40d09b128f65218a2980321eac63f4a2797ce015a50bc8870dce15224cec001138914464de8d568a0b2a2419544778f9e1442225cc3904ca120a1e7cb510f01095e2738257079e141220ec2df08ed0f0654b8a8b07810f6e61a808b07b609344ce406580ca112a08ac41d022928565ee841b174d18165eb8cd50c09132617584c8940f2e1424b8b2c940330dc5a082d093ff29cc31049f3828e22c2077c0ef007e03324f0c10500f527465ee8cf6939f2ab461f416b84ca05aa4e6c3d505ae305a1c1c1470705271e5ea8c6493872ab428940ed81da2f324bccc391cba168c4b746df9a96323a012cb3f117200920d2c1a509a51b0e1258c9a8b5f0f643b04203978230fa010cc3f16ba080c01085ae8d1b30d461f8a7311861b7c67d8205051d19fe6138c3e85970b2c0da44f1986e153c300441789e23f621bacc3d06ea1b0a172c41705c919ee1e883ba8cb319ec33f8a9d1efd140e07a8502850b17bc548868c806725e44bb82850066196225fc4bf102226224d4c8f71989264647b87a6909b2f84426498986aa31dc44c468595c625ec2ac868493071aec1dc4971933e2a6a4b7ce67191925964cb83d507751fe63fc8c3e85070a0c139827d189d176e61e841914ea176a4a1c15518a924d66038d388c43157457c41338206221c3108a89026524be5b18c9892333adc766490795da2bcc62748d3968e34ba457cf710afa3252195c887065522b65ac8875189d22a65e084a6913f39c473987970f3a313a2e1c5c3187d1b163d586c490fb301c5b342699cbe30e461b8e4b04d11f8626787e090db1f245d7486389ae30a41c6485b987e2f0460145c3823e285468285c290af168c61b434b88c20d2a3f0c85b0fc1213609889fa903f217c40f45b18b6230da41ec14112e520de6038982904717bc5448234903f1c5c61747f590b6130a3d1c8810bde203a2f9c5910fe9171e47d82f30175071e60380ba8333071c3d18c36804322fc147401d8042007461b811d0d820662058c5c70be501ae61e8895011201ac0584805915e2d040214803981a0b6a2d6cc09167a218c5348bbb0b591fe62d78cd30b8513c62788fda84d320d4134437394e60dca3f0c5c504491f0e5a886d7111d1ef6250828e8e3726f438d40b99872)) (q (ReplayFast.packedGroup 6 0x2d9a06ac66112f102b65ee80ac816b2d0469b40ad93462eb203ec48d159201f2054d05d059e41dc35b407d891a1ee403e8627187d01f661e807d04fe035c0a38c0507d60f0c0ef8cac80fb1234564807d040e30fa02ac1c300a901f661e807d091a1ee461f8bc30f0626fc46d405584ca015203ec07d091a1ee43138c3e80fb415413f80d7091a30143fb888d126e376455f8fef17e62ffc47d8f710f723b545648bdd0bde1d143ee8fb116aa12dc404807d1c960aac54d82f90d3e123c054827f111d02a61438b1316c62d6483e8e5f082e32fc61f903f067d01f62468c05159230f41e8827f01ae24dc3dc87f7111a1f745ee87450bde15445aa8267028e0fac6838bf317fe23ec03e827f111d01f65a382b3050626fc4de89bb077e111c236828716260f1c054829d015a01f41f883f90846107a054c8fb0a2a03fc14e83f107f20fdc15e83f5187e02a436b80b505620352143ca910b690a0e5a387b917ba17bc5aa88091522236c4488b6f141e147c143828281ab13bc06e80d50729253e6638a1e8bf3272445840d78f7230fc2468bc301ae2ab41f6421f888e144a06bc0d71346253a06bcc05187a0f444a789bf077e2a5c61f8bc3186e1b5c68c821f171a09fc06b8d3316822ab413589bd088e22c424185ef111a17e45aa494f891a30fc5e18ac691af111c4f647658a820e8c18c449b8eca126a457cc3710d21d22447c861131d184e309897080132f64004486b92c62574448471f8eda00a229cc9bd137630344a7444588c230fc36b8bc31a2d0c065ee88ae81af035c602816302c20f7461f42758cb6235a06bc8f704fe3fbc61b8b4702c241f40af815b02c63924164848d1daa11241808f5d187e40fc36b871f17862ab405d85bb111e09ac61e8fb117fe09d482a8dc5195a03d47b88a9b091215f432f8e5f084a140c34f848f01ae0cfe7e28ab9191e1f6c335852f0fa22b7c48787a70d721b1432d8b6d06321e441d1863f0a723ee47e6845881af30dc7ec8fdb10d628c410440a981520ccc22280d709dd0c0661b8b4702be056c0b18c3f0dae2ab41c58c3d049a0f5461b86d7111e1c5418082dd067d306664b830f8d720c3a059ca8901650bf617e828e90bb217407a4c15a0fa14e24bfc96f12fd247e43d888b189d246e61f8bd111862a022fccd11007908de11b891f123609840e585f897df31c41658bee953f28c44fe4a81986e2aa454f8a8096df17bc47b8a9116de2d541e3868898071504838864d107634a2600c1ff0ffd2f3e5b1833683eb07d43ff4b6f9a5a2d52522cc0116be0e82517c55318d121ce2be8872943f15f4676439d9eba3f147b8853d0572290c00c8941059630621ccc399073a3132246c27f0d51116682a8c4120ea41dc834906b1076417422c848c934f3ec461e89df1aa23f647ed80670c720e7c5b7894084ff09fc61f429988c20a6246ecb631351235e35b82ce90bb21744b742b58556217415a47a78d721e9a469caff0e9d1e7e32d879e90c73dc42be869e90b308d414747b3919e224235ac52f15be1ad448787a78cb641d43cfc3190d6f14e41d1464d8c9a41ca193c3270d6d1a9e19390628cdf3f4c7f4466b9fa21a9a29bc5370cdd197e29b866a8017002c335465ba152196a238d0a90cbd0e8e85483a2862f023418b43ab87b229141df4393875630f2136c00d194d01ae50c826c80d3017c034806a86630e4c61e42078f7211c2099c8d7187904061038c3681ef03dc0808132821b043443142578a6a0cc20f3c47f04ad04560f381148a6b03d429a474991a630da38bc24d0df91bb6440860d05090f4e7ec8fdb0b5228bc1e942b5856a3232371c20511b909fe5e1827f038e20dc3938729080d1aae2f78ccc8c8b0f641ea86e28b7f16a43cf85be8c7f3d7437645c9911a1a1a2dac6890f4d09fe13f8d088757287c2e4843d09da269c2d7427f987a09fc3d98bcf08e10ca647d88f5077509fe6038c030b6a300c6208c3d06520eac47b8b3f00c62a4444087b30ed22ea4633827f0d1e19143c08d408b6b1aac2bd861f0ed10ca654888810bde301c3d98c3710b21b5c38b88fb05be2d44194860d04fe1a0c2da8748865330dc42c8a9111021da45d48c6704fe191431f83288e2f216438b8cb716f1300e4c28852979f29dc429417b82f61ec43a74b2d94ca262234ac64b0c8a1a522dacc370ab616d23a4cbdd0e921e8c1b348af8bda282a441c883112d0a162ba869105091f6e7ae8f710afa1f6a376cf65115d0ab661f86ed187a230c5e88a5f167e13541568a8a8cff210c3d5867e8fc330d430681170fc110de557843695f32a8c57a8c4e896b1c845b18b2c80ab015425a486f9ee2331c43749f99ece3dec4f549c38afa177a4d2cec110363afa43acc3d069a0e4a437c57d194109fe13f88528d571efc28886aa90a71efc601467f979e075a29fcf5d18a214fc57c45c1980e270a1d5c497081a10720a0c3df0775001e42988751012001a09dc14102750e4e2e089a50bb109fe61a87b3167e301c5ee8471155a21bc4fc8c3d137e26f44dd83d1058a0efc54b81c711aa256c4dd89bd137e30f42f785750af60eac145815d006e0a5433f827f08c20e4a20ec14b08391db62c281310eda06da608c55d079d303e53285ae981332d43c04b539cce2d4a601cc070c4d1f8608c87e08a1f00f42874805900a) (ReplayFast.packedGroup 6 0x95e74b8e4901ea3a7c61b825705c615a65fa899b1d2e2d9c5fa88110cfd10a621488b087032a244da838089bb22c41f48d490c390dce47f83728983243c83a8d510b3d110661b8b4718be1ef2214c61d11ed109e163865e884713744828a14883f0bac209c3e9092109fe33586b504fe17cc3e843b98c1a1f2468a83b887fb1f2c50b43f58e1a219c3c38748863b370c61a8dd906390cde6e18b5718690c561aa854a83fb2cf418a40eb8c920fd431c40ad815a03ac61f8c070f92157a056c1fd18720cdc1ca8c37015a30d4075824b17e62ffc61f8bc107fa1c9438e8723047626bc30243fd98720e5461b824b0aee04445b18bc107fa23ec485891113461814141873d111a117420943fd872a30dc61c8b631346181455d874c872b30e45b1870d02a10cde19b8c35187203ac1258b63187e2f040fe89a3118216ac302823b0e7a1c9444685b3051e205c1fe8364866f0e5461f8aad18722d8c61a80eb178207f461b87070e1a0cdc26089b117ba23042f68a0f0b660d343e38440882f0a3c2f28abb08510fee64b8416872b03ac61f83951782250c5fc89a311b50e5661c80ad186e0e541fd888d0e1a185461b43fb986e30e42418725162605421cac1fd187230dc0758c35187e2f042da82df134623045ee8395117616cc54b87430f8e1b4c1fd888d0e1a226a1fdc4830e4a28021cacbc1186e268c4608bdd18720fec60f87c70e1a30dc3698c390dca226c168888910f22d3c5a48567141e2b343f785d4815b30fc0758c39015a2d8c5568427186e157c3e787cb0ad23152056c0eb187e2f041ca894317f202b21cacc3f155a30e461f8c370e0e03ac5e089a317ba2ecc3e78aad09822d045a5438982d2120a1a1c34d068507f60758c39186a08f461f81fd180a243454285ab125e184c16042f9a0921a9c159865b063226041d141fd85f230e411e8c3f155a03ac5b18c35071230e411e8c3f155a03ac5b1833711f6268c2488a9703f90e2661b824b084613fc5398725090608ec44681e507290be661c8c6f18690a0e20d88da847b30e461a8c6f187208f45fc8c370506006c1888c3e850703ac11e8bf9186e30d42da8c3e847b03ac61c8c35187e08f461a80eb0b7e30fc4d182df0cca0cf420f830506d62714241888d186e07f417c423d87120a0c61b8707047a242460e45bf81d630d461f88011782230c4d18b3f11b6272c20d45b591862d4469040eb987e30e4075848a863b262c18e4523a07e1ad228fce970d8a25ac41388111485145656f84f193be12da277c9df207e12de82486a7056611643cf448d8b5216fc220c6d3140103ae22080eb187e30e4141cbdd136a24345b18aad180a123459487250e3a1c8c63a8c55050512365fc8943174d11060758c3f18720c4461b440b97da2982188cb63155a24346028b41081503ae61c8c3501d60c442208c6e88db0f3418283bb06d61b0a220c4231879109e5a0870d1661108e211886105ba1cf4361859906de03842b54423879a0ef418283bb06d61b0c0828a8703be09b40738482883f0f3416f8155158a0cf4241836b01ce22846704311987230dc1888b63187e2ab419b88fb01d630f41e683bb137e19940fec90b122230e43868b630e0e054420d8bdd098217b41808235141e2a344a581af03fa0a3a1facf7113850ed661c8c24862303ac61e82df079a30fc61a801b158a0eec54b8305137e0dac4e28483111a2ab417c8b231222242c50a42f997ba30dc61c8b63155a2d043868b4b0c2a1d7c3d7889b17e60a3c41e85e70fce233c507841b0dee28b4512844109e103ae0758c3f18722d8c4628bf317fe122447b8b3f089230dc392824b0476079418588f716c620045ee82c10bda29445468763006600a2159d0550d7108f630b86ae81d730fc61c8bdd01d626d45428801047a2fe40aa824b11ea30d4532868512860c2c3f3842b0bda0b045ee89b5100223d4416828b0cc631840868bab15b22cb211ec0eb11ea30fc61a8a650d0a30e461b8b510aba185c3838b0b04a60acc145828f0da6275437283b502ae09641858a5081d730e461a8c6f187a0be40aa824b047608f40f081df0d7603ac24842f9987230d46378c3f187230dc3838c350aba2d4461e83f502d2059c1a082f917ba310447d88f912a211343f88407052617b421d8a0b138a2b9414c42f9987230d461f83f50e4a059c61e81690682221c61c82f9186e15745a889d5079e179c5ee8c370aba2d443d08b63155a22dc44b847517e611344958033151a2e641884417a0aa0c3a1facc3d0906105c2418c39186e30fc12c870d111a30e461b8707186a157461e860107ea23ec47988f912a2124420d8a97070e2f7420385ed1a450fd661b8b51187230d462d855d0c020ed41fa4417847607840ef86bb01d612421fec57f08350fd661a855d16a21b4c3c087a10f161e1c5b18aad116e2ffc5f98441084e20742f38439151a2e64507439591ee2cfc5b184490e461c741c388010dd20b043728a50870f04640878bdd080e179c3f38cef147d0ace38382b285f315dc17c433f88e241c43b24311986e1c345b1855d1002179c20d8a0f120628b422083ef10ce180217ccc370aba1a14291878912f6191c2d242cf84960c4215ec2df09510ace1fe828a85633fbc35a4283870e264a13fcfc50cd63f3433786b481af3aac7598bf51972))))) (q (q (q (ReplayFast.packedGroup 6 0x248c23d847f17da136426d849b189907263658c36838b0b1420741c1987e00840e08c35038a10dc0e180bb120a1f040108c350886303450b8c39028e10020e2c1c100422f0c5568aab137626f41608c3902c6111c2008c3683871f0c61b41c1804230d42078021187e1ca43938407155a2f0c504414b9d7e3b042c784bf10421dca09dc729120a2caa08dc63b0b710196659866e806b3f14335402594e6230c59f87350a3214c2010cc3f0042009461e8c070f92157a012cc3f167e008461a8aad180e019447b85c1165e1bfc5f3872916be038c01a8025090a02b2071c8810c1a186c1618c66806b310461a8c3f004201940718c390f92009408d8881028e18341728c91180e138459f8bdd0bde27442a88035029623ec08384690526020c1628211117204ec1d9414b986a30fc010806511022f742f78377180e2ab41b68b3f029630d461f8021155a2cfc48288810f9215246a083770bde2f741b683b91a922e2420386c9037a09ac267414b81762f9c3948407077104ee09d86910d15046e07184851871038e3e48c07155a0db459f87211aaa21fc3068c0f1a92214454b86c90bde35043208bdd011303242674065804231043e4836d187e2cfc61a8a6117c223dc0448025004230d46208065090a02b2044c5e30c1a17bc54886ed11021e8c3c086870c861ba2032c40d06da298427484eb09c21254175806505d60db45308be110fe17bc2a3837707fa101c1dc40659872052c04486190776088c0e28064811330e40a5860d17c21f244fd8377109a22043d189d10496088c01a81c1043a1db457e821102360474044858680cb098c0324059903620aa01ac0591871008661f8b3f004a30d455681c3028e053410280250386051c61c814d02aa30fc5568b3f186a00840e18025028e02b40a781c90e7a2d9407185288043151c01084e102aa092c00088b9006a2a1c5c18083046d0086010888708361f72010c3fd0a0e151c1fe84070bde2f744438aad167e34ac3f48a971a920b6c2248829173a2d6c2a489d10ed6236408d868b00422bc45f24205987a230c53989a317822684249841910b60e2c545820504e2303414781bd0ab232bc3dd888d0e79070e200802480b3070c02c81b6846f0f8c107422385d6159425d854483930ddc61a40d79c9614d474b80d704d1069620f88b30159032645f88e9124d00960128c370db630d2012cc3f186e30d40128c3d1a3e1b0a036c41b080e0b4a012cc3f019241f41b684e1186a262c7ae8dc30cc23a5c21382c71c9203d46a586751daa323c19a903f1d3e30dc5a88eab1d66088c7d8848f1f8a0ddc7f780251ee21f6c2be848911ee19ac72f90550a5e140c2b4863f1f723f343378adf121e0acc03680251522191c06488f7015a17bc61f8aad06da138461b8b51186a15745b8842904ca10d40cb815717360a941008a7f17ae08dc26786cd1272141c1a5853080db37641fd80cf06a629ec4a084610c7201b46a8839d13fa0c3c3628811057100960648c3506ee30fc61b836d16a215740d28c0f004a23dc2fa86150269069661a8377187e2ab41b68c3716a21adc45c88bf039230d41b68c0f0bde0ddc2708c3f186e2d442ae87070a8e1c3428384070516106c0d28293062e096435782a716c9072661c844b0852056c0e44223954a347c23b8c0c8193032411e8161098230fc61b8b51186a15743238bdd152217bc2018bcd0bba228c2bd841b095e1bdc2a440cf9d2e3924755853d186e28f429d40c984460584123849d06da1cac1758565098230fc61b8b51186a15740cb8c0f075a100c5e6824f152e1a6c620840d118e102c01280cf0eda152452887cb1156032209ac4ad15222ab45a8855d004a094c49586850836252449e813517ae12cc20342238e56130461a8c3906da30fc60785ef186e1c1c4438c35075a2a5c34d85790ae6101c44887590a0e088c585475997ba2d4452b83b70bee2e2c45c8d0e8e570ddc61a44c1986a22cc0568377083d0e767e6866f04ee13021a9cfc51f6215f47558dc30a0630d41a9853112ea29044d3839d18310fee82a8fc5186a30dc61f85b51f6215f47558e491b86140c5a88e970d0a12fc1ce89a707f51bde1f0852c8d8730f455288c314e62f042498c0c86870d0c61e46b791ee16bc39546af84b2217c5f846799b86376419b87988cef0d041e683c48c9317841214647952226ec3d94621937a285230bc5851611185622487130a0d184e4338cdc803f370c00f452d97ba101c1c388588883257c58443d78906303c446892b12922c2200fc257003e3a5c6e18e4901ea3a7c61b8b6707ae046433f442da0fa415415843d79d2e370c72480f51d3e30dc61a82570a5a2d9a0ddcbdd11ee30dc1eb8977168e29cc2ae842d1346120c0ab844916be24e449f81bb088221c443382a5189e07944e345f58b5e251c49545f3828e10022f1c60d0bc517963488c4a8bc722042f145d5894216fe4f98c368b3f1e8c14344a1968e22c40b18448886b12144588c3702c62d1c22443d78aba1d621d6c2eb0921066e125814703350ac660282b0875726d45ee84fc85c70ce401b83a4839330dc5a38c350aba0ddc1f4826511622d946a4816303c20dbc2cc8bdd13320a941d585f114fe0f5c25082010c420eb4267828f0bea10d430586770cf207242038a1080c3051c16b80611141) (q (ReplayFast.packedGroup 6 0xcdc6ec879915e62c1c7b28c37106a392c1918c491f7201942138425066a123c01a8c3f167e078c55688f7118a1c0c5af814b0541062656e8189036d0a860548b43023506ae61f8c39186a22cc5568161035623544b3822796ea2c220d5cdc30cc23a5c2138f5d1daa10941638c391cbe21746a58c8f066a007c0f281e3187e157c7d8848f187a3aac74f8eb3186a22cc4c583371bb21e645798b07006a3d940ef81e1020e2f745568ba50aca2e9c4de804b13762cfc7f78b17164e111c1d08c371c96079c41a832318923ee403280210193046c0544021803e077c0f081071d563b5461f8e971eba30d418e84bf029629ec15081ab044d007e61f80c9003e008459f85c10e4e301c556813b170d02a656f831f207e02a213bcc370d9a0dfa0c3caad18a503260648c3e8153412435382b30cb6415405440c9986a0324010801f17ba2ab449a854707fa101a05ccfdb036a137c4fa8d03017103260648c371872007c040818684b72f740258934830f061c0648c37187209941258b68830f30d4010801f0ed215ec0c1c5ef1102178c5488801180e2cfc2888b8709860b1408684310dd1032600f848b186a007c0648c411872060c4008433152209945b4816116a2217c2ae84971a8222045ee85ef0dda1524296855107c2061c4fb40c9803e060c61a860d16a215745488801086635044408bdd0bde2ea467a85e3076e0c3c06483cf137e2d3453d8a54803f30d400f8376843b34145d6412786d60ada07ac2a70b1215f200fc34b186e30fc61a801f0b6a30f40d2801f004208741a58c37091230e461f8aad11ee12845af8dc3186a397c5ae82650aba2d443d0907d1daa3d743308e97084e10941638e4901ea352c64783350b6a3ec42478c3d10023fbc74f8b71054a057c0ad8157024e0d0462f85170e921b342fa83d30fb600d47e287d115be0c7c2778fcd1f7218fc5fd825b0a12141c4de87cf05a509d655683b884833f3401a80650a5e2b7c48786b908b209d200fc21d06963b5461a8e491b860c4c6ec801f0cc23a5c16380f51a96323c7ae8f6515ee109c2128335153a30dc61f85b51f622c1c01a837318de30e40b08e5f00422004548898b17ba3fbc5a8855d155a23dc25687a1083641547e28241100230dc2568c6f18722d444de8407088e1b3453f819684832f5c1418a15116a2eec5da8bff154214ec13b8c3716a2157449e895f125a2c2456d888d14fe090213bcb13128231443448fbb0c76046c31c806504ee0c7c64b86b9207e0f8e824845920ba11c418c8c0307450e7661e8bc10b290dce10e834b1daa30d47248dc30626376400f86611d2e0b1c07a8d4b191e3d747b28af7084e109419a8a9d187e30dc010907d06e63ec4583839d069630d461f8134873b18fc2448fb91cbe415411e4301976a0b0c48f8c66847b30d461f8065006a3fbc56f831f06e63ec44c58dc31f8a3f342778fd91fb6019c1668a3103ae27f429d823d073904d661b84ad1002106c54888f7026a30dc25681090e260f8c3ec89bf10d504d6283828b080e04d438d83010c7a257c4f343e3986e12b447b8b510aba042438985f50fb10ee6383853907710dce5a8855d14e6268c5e088c306e6150c141406d80da0a2a1e3cbc10f96236a1a9c11b0c7612da112c0651f9a0892012c9a311860d4c482802487732cfc55682db11fe108a1d6caad17922b8a1cecc970f4d0d2e1678c3f06962ab4125823b029a2b8a1a9c9a31782230c14188ff004b2ab45e08d3f10b6129c012434b8496065c61c430f9376339c20340ff96c61ee407f8ac7040a2a3450189a8836330d4221864703610bbe5d0834c84b723dc59f88430f561e02112cadf096d088e556880104b5087661f8aad00421ee45ee8c3f17862eac4de89bb043a09c461a421d987e2ab461f8c351872070c5b88a910bde00843dc8bdd187e2f0c5d589bd186a2cfc47b821d0572089411142b98222045c4058c010db9070e0b1814703850a9e81f8c3f1f7601947e68adf096e277c6a9811a84e3151c4ac4269987e2f0c61a8c37043a21a433685bd0c123322131cbc3158e26ec4ac4237987e2cfc3878cfb00a60a3c60686cf04d5089611b87450ce230d42e2868f0e8a28e411242619f9a14520e0c5c50d1e1d9a010c0210382301a12dc2c115c508e661b8c3f0b762d442284021986a00840e08b9704722e6c2b0821c849f141c32341cb84c2072c258421d986e30fc12d88b9043908e661f8b3f03822ffc0108c35074e2e3c5ce8b9b0ac217bc2008147029a30e43198547151a2564606823884472cfc111417382e61b8a11cc8b905de14c20e4c265139208e20e0c021039207043df8d40838300840e481c117ba23dc61a83a70f7e1f8444086ed0b3e0a3c4e8829f078d0926521823d9282046a11bc10f0232105a102c5e7101a2a320e4c237186a008461f820517f2072211bc20511ee0b6c61f4223931232d43c085750bb906c661b81b118c508160108c39186a30fc22188010be608720e2cab117cd01560a38054838300840e08c3f0f72157a0e0c021186a07041fe844317ba1ee42a384071a9a30fa0e0cc3506ee30fc0108c3508862f743dc8aad17862ecc4dd821d004230e461e836d186a070417584430f722ab45ee8bc3176626ec0e281610aca09241028c40843b30dc22381c2840b0584175836d081a) (ReplayFast.packedGroup 6 0x844da8048804b08745d34021804230d401280ad18de22cc24485be804b007c61f80a9187e2cfc00f81df03c2041c0108bdd03ca30d444385470bde0ff43ee84070c0a2f0461e806d0c12141c2488c0d117217fc54b853111960092054c3e903be07840838413090e02e461e406d8bde221c5ee8d150921008600f81e317ba30fc0f28021136a01266028aad174d00866208ed51b86198474b82c71872397c42e8d4b191e008461a801f03c6012413288b3015227cc0dd8fb10fb63a7c7558eb3186e392428185690c7e3ee40328f5d1ee2304c2138425066a15f467680351fde2b7c18f8c3f167e23dc5ff85d516b2052c83e903f085a1b144138a431f8a03d2024c021187e02a400f81e317fe2fcc7ae8ed51b86198474b82c71872397c42e8d4b191e3dc46098427084a0cd42be8ced1fde3aac74f8eb3186a376419b898b0f322bcc31f8873006a049c7ae8ed51b86198474b82c71872397c42e8d4b191e00847b88c13084e109419a857d19da007c7558e9f1d6630d44c583371bb21e64579863f10e600d405481e31a0e2ffc5f98c3f10023fbc5ee81e520fa012c0b08b251626125c3028bc1176a3ec47dc806515be0c7c064903f00da23dc54886890cba17bc59f880117ba15743d09055036e243c08082870d720a2c408842f148604c44a0863b02361164824847120ba0c641d1854120e22fbc57c8049102a2d52036ce4b20aa30fc7ae8ed51b86198474b82c71872397c42e8d4b191e00847b88c13003e3aac74f8eb3186a262c19b8dd90f322bcc31f88731f7201942138425066a15f467680351fde2b7c18f88350646250408d90490d4e0acc31d88f7152202a45898689164a197459f81e300da0f8c084810d09e62044143406d9fde370c3308e97084e3d7476a8425058e30e472f885d1a96323c19a801f1d563a7c7598c3513160cdc6ec879915e63d9457b8a9d160e00d42978835064631247dc806515be243c35c8a9103c630fc400850700da17944b5907508e20c641d1854120e24174824811b1686269460484be819319742f788f7167e30dc2ae87a101920404145842f037a0f84500886707920fbc38f4127835620d40dc8bc11f623ee4032903f15be0c7c5e08fb11d56007c0f28c35026a2ed447b8b3f0aba1e8482a86b520d62a8c569891f024e14c20dcc60513463ec47dc8065207e06220d5cf5d1daa370c3308e97058e30e472f885d1a96323c0108f711826007c7558e9f1d6630d44c583371bb21e64579863f10e6078c2138425066a15f46768c371c92033c4a090551f7608f20c4cadf063e268c7d88eab003e079461a8135137a23dc59f88010aba12b422387a1080e415436686b515ea2a8c57c891f10ce274410c8750826b392c191894106a5049e01989d08043007c61f8021187a268c05ccbc10c0900963f38771051d00866208c391cbe007c0f18f5d1daa3aac74b8dc30cc2217474f8eb3186a077c0f081070826262c19b8dd90f322bcc7b282c71a96323c57b8427084a0cd454e8021024e051c41a907d187e3fbc0f284a3004a041c209880111ee2cfc2ae84ad037226fc4de84470bea1f62012ce4b064614fc6248035207e00942978fb11f7204d47e2903f17ba3aac15382251f9a2d0c4ef8afb017104d661a81b8824f007c0ef81e1020e104c61f8135186900866208c39035620d40f380a91646370c3308e97084e3d7476a8425058e397c42e8d4b191e0cd400f8eab1d3e3acc61a81df03c2041c0f1841313160cdc6ec879915e63d9457b8a9d187e2cfc5ff8fef207e00947d88b07006a14bc0108b2503be0784083865d187212740b08d0703ca07d44df8b7f080e1b342178d19026211840938105057e06220fac1df03c2041c209816103710086725832318923ee40328adf03ea26fc025856500420d4a0facc3902c2077c0f08107082606e65eb895f044d06de3ee887b123e0fbc48385fc8357007c61c8c3503be078408380a908262c8c61f8bf317fe341c0b0849d164a30dc2ae8b3f035626fc1eb41ab967e30dc2ae87a1095a2a4440081e517ba17bc0648c390c0a2ed4080828b0d9a10bc500855702620f243c081b90eda223427d41019522157430482d30bca0f3a064cc370da604040fa8a0081533fbc6e186611d2e109c7ae8ed5084a0b1c61c8e5f10ba352c6478335003e3aac74f8eb303c62f7461f81e5186a2ab459f855f174e3ec44dd804b137a123c0d587db11ee00d40db8dc30cc23a5c2138f5d1daa10941638c391cbe21746a58c8f066a007c0f281e3187e157c7d8848f03561f6c01a88f717ba2ab45d389bd009626ec1f68bbb167e3fbc7558e9f1d6630d44598dd9066e262c3cc8af30c7e3ee403280c90aba235c3d08b5916be293c12480a8836f2314381877d16be052c61b8e4b17ea20d4281863f104e3ee452180651282046c05440c99daa370c3308e97058e30e472f885d1a96323c3ed801f1d563a7c7598c351166262c19b8dd90f322bcc31f8fb900ca109c7ae8425066a123c01a8fef03c630dc72588350646250406441ab803e079461f8aad0abe30f459f8c3909ba06ac00f81e503c630fc5ee8aad174e26f44dd8b3f036e111c28941b7803e07940f18c3f0abe3ec40d58bdd155a2e9c0258fef1eba3b546e186611d2e0b1c61c8e5f10ba352c647801f1d563a7c7598c351316))) (q (ReplayFast.packedGroup 6 0x2a4400f82cf03ca01845ba87e7046a228c3ee828e836f41f47e2903f0357015c6028fef006a30fc0a58f711daa14bc0d5883b0a3e16a44fc87d11f7209820d8cc6f1872051c5488b75114506ae02b8c051fde2ffc5f9803502963b5482a82b104fe1f440d58fd9073e3f6a0d5ca911ee230d44fc8a43134a2044524832100060a7c4c88b59149d04be5648c3518de30e41258bdd003e30f461f8aad030e26fc1e68445025e065a0d2cbc1134629cc46184a70fca062647b8314829730fc0a58bc113462f743e987cb031230d428385aa8313052c0d28bc117ba268c3e981e5186e062423781b1179227cc4d18bdd186a06aa0d8c189186a31ba0d5cb630b020a141b28bda834b052c5e08bdd13461f4c3e787cb186a064a0c4c14b17822f744d187d303ca015c61c8189186e092c4cc40559d2e30e46e186611cbe217474f8dd9066e01520c9c5ab18c506260a58bc117ba268c3e987cb186a093c0a58bc117ba268c3e987cf0f9630340a5805717e62ffc2f78d0717ba2d045e089a3186a216c2a58279114a283c2b388670d19061e3dc8a66829730f402b801f079a052c6028ca8829730d40a58c6e82bb123461b414b986a007c61e8057180a0f3416b8c3902ba0eec182836b1392120c446814a83072a845128d2682bb007c61e8057180a0f3416b89bf0775052e2208bd6825f07ec0fc838c80af015c61f89a313a5008661b88690041015e61f812f029630dc13a814b025e30dc5a08aad00ae30e428981571161052e02b801f02962f7461e82d707d200bc54c80250cee053c62a414b93e602b209acb41043d04be02b8c3d186a06944da8bdd004a1f2c3e78380824f29242ef4061937e04ba02bcc3518de30fc5568a91186a30e40ae8c370496051c5ee814b186a049c61f801f187a2ab461c815d186e04d40c18fef1f623b546e186611bb2262c0848a9b1d2e352c64786671d3e397c19b80550cb2123c0548f6708e62f7483e81470496392c7e29055137e061c446824303ca18ac0c48eab1b86376461a898b02123a5c74f8ed5066e01547b38835187a007c1e689f913d63dc418480611d7e04140f8805683133ee481f8240830f30d45568a910d3615ec1878b3f0a25052e0a580250af6182c0f2864883072f745568a91136a24343078a4514b625843818a5d14d20c020aecc35187e2ab42568b4102ba30fc00f8c35095a2ab461e8bdd0c8e106c50a8ba5136a0cf20aec5130e26101c0a5c647142904d616781e517ba00945d2812f936a0cf2093cbdd0a4a30fa084c2b501a9040616c8d3081ff3b543c840c9882204bc0ef89ee80a73dc44a740218e322b0200fc02103c6007a010c02100a6214c61f4029874e179c47b8a910886070443d888b145a10e41f78b3916b200a44b98449039a17ea029c01f03c600840298bc7003e268c30240b995be0c7c81f82f880a730d40648c37004202e40808c35019230dc2ae805311ee2d1c3d08021074e21a400f81e502120fd417f870d115e1e2c07f4109817222cc61c4101891230e461f81c3116103fe1d888f710722d8c1028991151e15bc07f40f5987e40fc3138c710561032661f8021178602e456389bd01ea00845e18ac7137a014c47b8bdd003e07940aa810104c608142bf80c90125040605c89f3187103d611189f31871032653c81f7061502e60298fb11daa370c3308dd9186a262c6378c39056a2a6c4ff8c8f0fb6008472f83370dbe1e4431f8fb900ca15f47b88f5d1d56164c29b84250d3e123c01a81b1106a30fc61a83771fde00841d3805318de397c76a801f03ca189c5e18bff158e012c81f8188815330dc61c88351cbe392c76a858281130c9c19f4053803e078c0298ac90041014e02981e3003d014e029802110a630fa029c01f03c6008461a8c3f155a2f0c0298c370aba21a436b823904d1014e61f802100a630d42a3844304c5014e00f805305da0b9c0824053987220d40448021187e2f0c5568b3f003e079461a8ac717ba17bc4dd82b900a6141c367826b0152008461f8bc3158e26fc61a8c0f167e043c37440a98a1e00f465140539f623b547ae8dc30cc230e472f885d1536197c2128c3d08260cdc5b68351191e0cd424780210f222c1c01a8c3f1786014c556801f03ca2cfc5ee85ef05722b1c4df8f651d563fbc83e85af207e14bc0108c3f178630d42218aad098a08dc2d488691c960c8c6288fb900ca2b7c2788fc51f9902260108c3f003e0794044405380a6078c00f4053987e014a044cc050c4d014e0298c39003e30d401081e5167e221c5e18443142e27443ef88ed020609c2029c02110a6273c00f8021116630d40e18b3f178607943138605164626fc2f78bdd05722a445ba8c0f0e8a228c029406d9cbe30e461a898b0cf101565fd883504ad008661f801f004201540f18d5880ab30d400f81e5187e00840f1806d015a02244008bdd1d5607840ef8fef1b86198474b8427058e3d746038aad167e122c44188f71aae157c2888ba504b6397c62090551f620b140c3885d038e2d6474f8d4b0d76052c7598675089a3f14680867d0d0a064c3ed848f02ba2e1c33588990b5209dc14b87d100aa206429140898c1a1da42bd818280db07840ef81e303ca041c6a085ef17ba301c5568b3f1aae14444ca8ba5090e130c6078a970d9219040444021987e007c0f281e317ba) (q (ReplayFast.packedGroup 6 0x741b683cd07821b6c61f8aad118e11e423e81610c1e301448681e314da091c32383ab17c2102c2f789b508360a741cd88e300da17dc34e8bbb062e247c5ac80b4803b30fc00e8c35003631ba00ecc39187a30d400e80291882125c206801f083a30dc06b8b41155a08bc5ee801b0bde2f0423b89a3152216ac0c984ad0836111c25986cd00aa28045e584f717fe015c13d8612807b00f414786e5100d035e5f98148803b30d400d8c6f0039035661a801b18de0072041cfc50105033e4d681fc8193288c55040b98cc2217406a40b1963e2afc5a940ada0ee3052054d0751829013e0278500811341f432d40838d4219aa03cc48f0cd501ce18d8c3480d32a0461f4061980e22c2017c19b186d002654a800880430044537401d9872007461f8021003630d42218bdd0f72301c30687690fea15ec4dd8d4d187d007661c8c3f004230d461f8aad003600a400f87c9180e15c430688810ed2220c01a8c37028e15ec61e824b06da13840f1801d00d223dc6a08703065e038c00288050389008661a801b00e6018403c8c370112191c256841b005213841b681e30bde2a445ee801f11ee065c254825905ba00bc5cd8a1100420a4c30489c90151008661b8b41088e0a2c08682950d9a265c3bf8083004100be32384ad08362d042f78a9117ba2ab4017861d137a1824054cbcd14ad022632384ad08362a445ee8aad0c1e301448689b5148a0eac4b48a0516d600bc3818a5b00da09cc5dd82c312b6247c2f440798052051c2004061986a17bc5488bdd155a00a44d184770b5617cc61b84ad03262d040178447083612cc3668bf317fe01841684073986a17bc5488bdd155a00a461e89a308ee16ac2f98c37095a064c5a0802f088e106c25986cd17e62ffc1688061958616cc3d2874280af30dc36688c1187a0f843bf8209183e02c431787ed0dd5014e3338862805f12b426a8134803700bc014801f07fe006a010c037071d006e0178029003e022400d84ab06da0f3447d82dd00c2015c0398445187e2ab42b8807916822ab461a886915d209945b881c90e7a055c30e829300422e6c029837480f32f3c61c4053968216ac0294073987e30dc014802f01120db400f83cd15d2015c03087b917ba12ac47d801b186a01cc5b187b50dde11bc39e87390e8a099456884070f5e0a3c5e4874c80e700a461b848518710186044801f005200bc25582dd06da310461f80ad015212ac17082dd18fa13845ee88fb079a0db400d8c070f9200d42b88c3705ca01cc0308293010614a41ba856b042217c406f80d308c20a8c17d82f70cae1b0403c8bb90442281c0d940a9916227242b580e50b3102264868c05005230d461f80ad155a078c4da8a85090a30dc5a0861d0c1e2dc452d85ad0f921b6440f888314ba22b4036cbb517a62eca030c9970955015e0f581ed132e12aa02ac41b0abd00be61f8c3d005e069461a405397ba0a2c08686cd1a25012e2068100806b268c5568bc1180e2822017cc3d186e00a41258c3f003e268c5e08837090a2fe45f88c39015a05340a782d7005e3014497402f805e0d3c3b740298052301c01a40439ce239cc0ec81dc806b30fc0148035187a2f044d18ae6806b00d461f8029038e30fc01487270e522e1a01ac01f187e00a40308d56805300a40a580ad04ca30d44f98c37187e00d45e089a30c0a0a942d58b411162058c2d982830a9e08040c44035829602b402b8029003e22c40af815b180a30f42528341132e21842b580e50a5100a60a58053186e00a44d18c3f015a092c5e08605032d00a661a8c6f1daa370c3308dd9186a262c0848a9b00a6392c29a8351191e052c7d88313186e00a406b886f187a02b474b833b0cbe0c94431848f00ae31046028eab036240fc01a8147003e30d416f8481019214ac1828ae516ea185c1364035a0fa3f140d54029986a31bc61f903f17863b546e186611bb230d44c581091536014c725853506a2323c0a58fb1186e30e407f886f003e3dc405489f91f72019432f832510c6123c01a805720aa1ee45ee8ac70362012c07a82b1008625ac3a280291299014e0298c3f186a2f044d184ad0b560a0a029cdc31bb230d44c581090cc22a6c4ff865f1daa323c192814b10c63ec42478c3d00a639246378e5f1d563dc402b801f180a3fbc0368e97187e0154067886f13f200d47dc806515be0c7c05c8ed51b86376461a898b0212198454d89ff191e052c7d88c6f1cbe014c32f832510c6123c036805510de3dc406789f91f72019401a8057180a3fbc56f831f187e3a5c5ff8bf31c9217bc5ee8eab15224154620907d00962c945088235207e3f144878fcd0d721164238831907461504093904920ba0224326906920d61b1441d893b08ae137c19080ea817302e408d8fc51f9a13bc7ec8fdb00ce28c41cf8a2b06c6075c19085de824f3ec461e8e49186a31bc72f8eab1316376400f8dc313be046c7ec806702ba28c41cf836303ae000c093406d986a12b42f78a91088630fc00f8c3d088a30d443487b9079a015c6838bdd0dae2f0c0c38b41137e26ec20388e115ae12cc01b85b10a1d014e61a8c3f00a6268c23b83c70325014e76a8dc31bb230d44c581090cc22a6c4ff8c8f0296197c192886318de04bc02a8053187a3ec443781b11d563a5c0368e5f066e06dc61e8c3518de30e40a385ef17ba) (ReplayFast.packedGroup 6 0xf4404586ad16f211841c88527016e0d1c063403d91ee00f2096c32907be10ea01ec9a3187e2f040d588c3006206c45a881a5049a00f41e8864509ea04b42cb859d0da62e445d1866313ba05fc0ff820b0ffd00f64618b51034e0eea018c1a505e62f744c28c39036206a45e2889b11f606ac61f8b51007a00c40d281b1000e261461c8c3f0e0e06a45e2889b11f606ac5a8824d052601fc14584550aa606cc61e807d09c20f443568461072210ec05b8637068e1ea2018c9c514d61f2401888c31782268c3bd84f5037e1e52018c00703c6093461e807d190e1c5c2308a93006106ce2d98854836330dc61f89851872330c24541ab834a078c1ea82df173e0f140d581a5187e261461c8b9f062106ae61b82451986011406d89530c3106a6392870914d5069e32988770d0106961bc837b034a272461c89c5150e122461b41a594d60db461e8c3f0069066e3278cae83272f7469c418982ce077c5878c3d17822ab4603818797ba21b204fcbc1135e2b82043c087013d04062f781010d05060e2f78771027e1ec42b985a502031a6c0804173800e006a067c3070162352c6478ed510fa30dc7258835019d015e64b86b90112015c18c412d87b20f440968c3c82bb0ba461e415b85ea0bcc23a8c9282a3001c0ef81a681f3376474b802917ea14cc4d280f8825b30fc4618a8a819f32fc067402d803630dc01f8255188200b40664127946628d43c940c787a2031a07fc88d10fe08fa06ec24d001a278403f85f1097902f60a680ba815b03bc096408f86221cba03ecc3d07a204ca034c0dd01e202f201ec801187d001e620815b015a0db461e80f70c6a01f461c8cd906fa00f40348c3f17a20544003804b1976023a003c06904a2056c056837d06da01f461c80f719b230f461f8bd1167e230c21e815106c2049c3fc87b5181a03fc232811f15520de41bd8a87030e1c840b98a71000e011c01c892d070a0d3c20a8a130f75001e08985cb187a230c59f8bd118721c142ed8c9f03aa2fa43cd800714c503fe61e834d051e17642ed826f01fe01143a74127987a230c3908ab1155e13546068b730a161534093408f82b602b41b68c3d11862cfc07b836106fa061c034825100fa30e4022808f0bb61cb41a6891d02ba213c30f86b082bb15cc3f481830e6d02b601e815d0ec20f540568c3d187e2cfc5e885af00fa30e407b839319b21ed40a8834519f224142768733051e1f8c47e415d81ee02b461e818700fa30e4390815d00d102b601e815b14ee03dc03e8c3918161c8461f818908d200f40ad8a7707a201f461c8aa70159062601e815b14ee03dc605807d18721c8461f8469007a056c53b80f700fa30e41e8818711e22a9c54b8bbf19b2188c1db8bdc830f01f461c887f01ed060e351846682bb30fc2e58b3f11862f44128807d1872267c52f89010dc22ccc046808f08b613d434082ad0daa1b9409586d10ac503de07b87eb02b903de0ad806904a203dc61f803d0bae081c0a8876082bb00f40ad8c3d14ee081c61f415b807a175c3dc88db178630fa0a8c07d18721ed40d440d587a21d841b78cad020e2d9401c88df077a161454b85ef0d061a6c11a80d481ef133422e403d91ee01f461c8b6313b603dc39188870f720e1c01e828681ef01f461c8581110e1ee45ee8205019103560ea8650819323dc61c8b6306ca024a034cc3700d201f461c878501922d1c17f855301aa1b94405888707cd035661f87b70fae31a426a88ee819330dc5a3830c80d303dc61e807d187230dc5a380c9069a03545648069187e1ed436b839311862f4465886110ac621d426a852115d62bc41378c0d1236154c322893310ca1d8428e837d17be12c206ac0f7187a01f461c8c370e1a267c06a8c3e81ef01a407b8c3f040d03de53b89e9158e2f0c61f40ad81ee26dc4d98959187d01a60ad81e300fa30e461b8b630e1a05440348c3d069a02b44668c3f187a30dc38687b517a216ac4f183310e8d01a661f807d186e30e40ad80ad0e1a2d8c0a883d106da2ba40ae806911ee1432034cb63186e1c3417982f5070a26a44668bdd040a1edc5c58069187e102451789e282bb01f461c815b16f230dc1888c3e82b72b2461e83d100fa30e461b870d16c605445ee87b9040a264457489bf158e2f0c61f414f9222242c5918b1d1429045e4da8116815b30dc0a7807d091230e202bc3a300ae02b20a7c475186e053c23a816702d201f461c8715062230fa0a7c8f700fa30e441c8b63187a127c5e389a30b4e113c54b8990807b2f743dc85ef0079052e3f3842a82932a5c489412f83ca21041f54127808e0d342ed411b97560d6408bc9bf0f0504361a08d42817b02f462641098d320bf2080c1d506ad03fe046864f00e503d62f78bdd0fa9035636b8c3d16a2297c46180d5098d03ae02e867281cb30e43c48ba081c730e4443860305dd035606a8c3681bf0794423863081af14141fe88ea807b04a408b8111110e00f206ac55b1a4903264738c36816b03240c1406d8afa3ec464289a6803b39241648c370fa200747ec8fdb00ce2124518867f12fd015e81f882e80ab2fd4514802880170c1c0054029935a2cf4579402180420c142fc401d8fa201942c88fb11901006e00e801b186a31ba00ecc390052035400f801d057a30d401480d51882125c00f82df081a006c20e8c37095a)))) (q (q (ReplayFast.packedGroup 6 0xf5402288610e2a0ef41ed8a97014e120c35e888d01ce1a4a022c0350142301c00d83d5049a2c3c4c7823f187222342d18711186e0114236846302a623ec4cb82d70682166402580e10e7d01ae61e80b7134600d46038bff17e6006c12680071ce639c403589a319ca1812035c98f1872168c41287f30f2e01ac61b8175011a168c61b8e731ce2135c5c08b7b14fa08545498452811b1764046834308b502de4d18035180e006c126823b04061812053c15f02a6028e42b8c388143301401acc3f004600d44d189d2813b1a7405b877880c7078c04e40358046018c61f803509ae2ab43794035987e018c6ab809d006a30e42d18c371ce2092c00d8007187a022c1078175161d02760f28bdd0049018e61f8c3d06e200d461c8063008626d2031c035187226f41fe88028087168c61b801b187a08cc0aa808b000e092c3f9878307a223ec17a82df05e61cfc1f286f1020a2a5c07980630132010c04e80bf13ca0ba43478694813330f4272821301d20e42040c5e717ba283a039c073125900d60118035106a30dc3238c3f16822ab428981350e32188203ec5ef0f560d344e38bbd158639cc7388a83152a0f2202fcbdd08362eb201ac07d106a30dc1ad801b134630f467f89b5137e05840b9824d032a022c1e8878302b60bd4179888d04ca0414378805f0f9208c40e8803480fb008c00d8bdd00fa2ab461f407d974e064c69940778dca0da43fe407582ae1c2411d4051801a0054671403b936a17bc0a540358722014444a89b880630b8401d815f0ba1008e0188c3f004600d2037c24d15da030a025cc3916c62a4446883b4808317bc27e8b37142100f61a68148806330fc01e801b03c61aa461c8711155a2b8a011c03d0036001c0f1824d187a0db42708b1907a2022c356807d023e0e4444a80b7051a014401880cd007e008c1bf8a6b0d5201d40b6816f02460482018c01b000e093461e86ad03c613841b683d101160e4444a807d016e0a3407e805100621a5c0208abd014e30fc02586c70062006c61e83d1000e093404586ad03c613841b68391112a01f405b828d00a2183c58c811f007a29ac354835d18722234388846b0e6e17c42cc8a87186e28043ae878c8097006c0038c3d06da01f458c8c3f014e01dc1e884e101160e4405b81e3049a225401e803116f229dc1df88fb00960fe41fb82af01320aa44b2809503d1012e1f880f306ba270460384b510fa229c61c40418036001c1268c3d0d5a078c270836d07a2022c1c8889500fa02dc14680fb01fa000c64380e9006229b40208c3d0036001c0f1836d07a2093435684e101160e4444a807d016e0a341bb8050808329dc1df80f107e20fcc1158339074a00dc40d8228807b006c00381e3049a010401e8c3d06da13841e88c8701161ab4174807d00de2d8201ec0a1006200f4025808118722a442c085ef17ba203c27d8625051d0286018801b010230e42c0804b007a1d044228a6b1986055c61b889d069a17bc5488ac28103268c54885ef009600f40408031003630fc35488450ed215ec2d587c481031eb45ee404b8036012c354803d006217bc05080310036012c354808117522a42050c57515221da409f884b014230fa025c01b03c630e43888031187215cc01e8a91014630e40258c370f1200f4018857306920314303801b0082044408980e5152219a40a181d51a22134c17481bd106630f4535816702d20d3c06e83d5032a0d7c4ce88ea81bb2c540bd40c598722a442b98031065630e2051c5ef0d05012e5488031187215cc0898111007a010408781710c520d24620804b162a0574087803d187215cc0b88c4100960bac206892508fe11ec00d8607026204543148b851986055406e8041049a018c3118c3d079604cc53a85a70b5e0d3c46f8039065a031421f80a317d9057639b818f028607543a7815c82e32a440188c390ae6006c66181790d55043e00d8cc302aa2a440188c390ae6043c01e81a50f1205c43cd817d02f204fc2e789e500c6060461e818b12a22d8c27141a5807a15b20c5c8d30df104ce61c8573007a30fc59f873511862c5427c862902e2249a06ecc39007a006c0f1835d138209140ab8c3701ca17bc5488c370f1200c401e874b0f6220cc57f84d281431d2c3d888330c0100f600d81e3049a223401e8b691871010602080310aea044c0888a91014205846378c388143006c0188a6b16ea1342020c041187d017e2ae87c90c1a1e8c5488c671192192c5a388f704a5010600d81a918721aa40208c3d1a11010600d824d035230e40b08b750d52078c5b4826704be06ac05081330036001c01886a9049a05845ba82f30d5a078c1e88b1909c20db44f886bb03d2037402f8041000a069a099cc37034a069a050c2df05e623ec00d8007049a1ab404581e3190e0f4458c84e106da00c40998a3b072e29cc4618aa5186e09740f389f10d76037401f818b030a163414680a112fa06c20d5c01b035230e4354860d16f20ebc0d541b189720e620d5c01b06da23c454b8901180a045c52d41a9806231ba0d3c01b000e078c1268c8700b21f244e841a5823204a447d82df182100f6446888506b900c600d8031187e00f461c86a9090a30dc47b887c807b00c40f18711187e00f2063c8a9187d00f65568ae2806300f401881ab187e06c45a881a5000e093461e807d09c2) (q (ReplayFast.packedGroup 6 0x6c603804b131a054c1a04049987e30f400d89bf04aa2f7402280250fa6012426b815106de0dac1a08a8705221bd4241888d014e2f7400d8061078617bc4e887dd17ae23dc5848a0f035e043a053c0a70fba0352053cc3917ba2ab447b880115c62d8c055871d0ec60e1c053410f92b60a1a07bcd59187d03564f480d481eb268c54880f4818b03dc00d4089818a008c044410994be2f5207cc119022604a454b8742805b00b4146401f825a007a05cc0b901f10276614809c820f09340664045980e011207ecbdd126903ee0038ab281e707842e940f183c2174a074c8f7168e1122047c08f187d00f62d9828f117a00f205fc7cf0f963032055c2c1029a0c2c528408f80360dac61e8379178226fc0478bdd106e1f4c0f2898e811f0dac61e83791782023c5ee80ab000226fc41b8ad5180a1f4c14181e5049a08fc05f83d5139a03942d9891115a102fe1bc89bf06d630f45e08837049a2f743e981e5047e2234000828315aa301404780ab120a02fc53a80e5182e16cc56840bf920a2cfc61e88c318721c8c5e08bdd0fa61f3c3e58ad517e62ffc5f5839d0d7e04ac50c8a1d01e1023e1b58c3d137e006c1bc80ab187e023c50e8a19178203a405f824d0bde2f740008bf317fe1f4c14186050f9e263c11f8bb9187222342bc8a910d0603b4078c6e50f1e181a076cc39143628741a6810916b604f2074c36b187a0de44df89d3187d039e443877716e902fe1b58c3d0f922f7405f8c3e818b031418c40e5952e29341de40df938a2c3a06ec15507d5036672f81731d2e0c1a003c0070035031601183a28187026c67940bf9782301c5568bfc816f2d441d480a196a2028205acb470a8502c61fe8b72814f30cc61c86e50b3500f65ee803d0f2902862ad843a811f2f743168040810b0bd433d403b9512035c5ee841b110e15cc01d407d857630e2039cc3f00e607940358c370f920934047407397ba008c5298a59004a30fa035c9b502aa008c5ee8c55009230fa034c1590072036446f40558f922f7459a4045955a064a021c53100e500d644688810b9900665ee841b175d003e00580b112de376416489f31c91002e0058c390b4630dc0218c470036093401a8c0700320f44007836b06de2a1c2f589170de200e40768c6e801f006c0058c390fe6003c021801907a2209439f8761152e2d8c4c84019808a006c003803517fe2fcc0058c390b4630dc0218c47010a1e4c1268e71187a22f402a817702ea006461e88bd17fe2fcc7398e710f2e1e7426b8b7f176e083444f851d0196261c0cd8a4a803301a4093801880d3268c2ed4055987a006c01180351a0e012c0f28bdd187e2f044d18baa8087006c01a805509ae30fc0218c3d118601a47398e71001630e43cb803517e62ffc3ce8043187a168461f88c300aa135c00d85a3186e09340bb89a30bb501a602581e50141010e61f804300aa135c0344043806a002c61c85a3186e055400d80df187e015426b80a7001630e401a85a3186e0554007801b00fa0fac41f80df00462f740c886e71ce61d54098884f187e015426b808b07a201ac47d82f5016a002c61c800f187e26fc2d98042816b126455e8ab513de1aec1a0829300861bec2aa809e80d7003c035801a814f30f446180a080fb003c00d81df03c21aec03580350036002c61c85a3186e037c0aa8c3f00aa135c61e88c3014101ae3c189bf00f9015661f800b187239cc73887970f3a00d402a806b187a2fcc5ff85a1004630f4461801b001630e42d18c37049a39c45ee89a30fa6176c0bb8c548143006c0058c39049a2f74185818d0a3501ae02a801b001630e42d18c3702a201a401a801b001630e42d18c3701be05540118b1b180e01aa03ec00b1872168c61b815500360934007803506162f7406f8491152e1f9a035c06b0d762f7408d4069801630e401a8b3f1a0e01a43928ae280d3008c01a8d07180e006c0058c391ce6012c24181e5111a2f740c8811b0ea61d5c6784055801630e47398e710f2e1e7401a8b7f05022ffc21c8080803328dc44f400f980a00d2005c01b006a301c4c78835186e2f740f280231a0e39cc73881990142006c01a8c07131e2f740f280231a0e20d461b8e731ce2066400589a300fa2eaa005c035180a006c1e8808b180e263c0ef8d351ce639c40e781d3049a002c40980a7033a067c4e4871506820ccc052873f071a2b5c273806880173f1400c835b036a01147ae8b930036001c74b800b001e00d46038ed5084a30144c78eab060e20d461b87ab18fe246464783351f621a941e88bdd03be079469a80231fde2ffc5f98d071c9237640588cbf0eb6015458387d115be0c7c03681070bae010408d827d0169028661e89a300fa2eaa036cfc51eba3dc4424806d011b415402b400f806a301c0b08835186e39cc7388199008a006c01a806b011a003c0088b4509062dd40f281a3014200d460240a185ea291c5828b23008e028461e81b2814717bc1a68ac281432f74022801b0f0612444df8a970fce072c693408d82c2006c04680170de102360228835186e30fc5a88035003605840358e73011a00d4602408d80461aec699871516462c6c5ee8c3d07162f0439887d315de26fc1ec83ba80d7014400d404b980e2c3a022c01b006a301c0228013001e005c0ef898d0de22724051404580d600d40508c070036) (ReplayFast.packedGroup 6 0x30e4015829102d20c2c602841f07a21aec1de80e500d21f9c61b8c3f10021c1c14585ed101e2372015c003187a041460280708027006c009801703be037a00ec01b00b605aa00cc019134630f200cc0191346000a00cc01b00f6022c1e889bf136a0cf43c183bf010a01c447d8a97020a26f44dd80550036041404583d1049a2f740b0816b032e1f24440806f0f4617bc00c85491882154425e84970056020c00d8007049a15d42bd876d07660a2c0438217052a061400e4083820213ec089836680ab30e4044808300aa245406f80e101e5022600d8c3900de11d4378405588be0a5437386bb00aa17c4079408385d207bc0698599138901ee4da89e90035003e0078c3e80f3006c1e881bf05aa1992038c01b0022005c179871480df02c43a04023820615e406b400f8046003a036c02301ed019e011818880cb008c04f405f8046017a022c0230089015e011814e804b008c012405380460a0a027c02301f9012e0118d568093008c66f403f80462ec201cc02313a500de01189aa806b008c4b04033804622d2018c0230fa500be01188da805b008c5d5402980462e9a010c1e50ff500760908125009d006644089d0801f000c6038aad1782061a005c8f70125000e61f801b000630dc2b88aad168200a42898c05001e30e400c81df187a002c4308715004200b2005c003186e00a40748aad1682144c61e857100361c5c47b83d1001e30e400c81e517e62ffc5ee824d011600bc0078c3902e63a5c0018c37004615c476a80d91cbe3924164800b12de199c6a58c8f1eba0cd47e28029155a41542be801b1682144c6028c3d07a200640ef81e11fde3aac3ad808b1f62057c4e48715195a0d040528f710fb640fc1c68ad700f214bc0f98ebf17ea00744248adf1902015c4878fcd0566277c0448fdb00ce2a7c054402f80c2120c4468a910bde27443ee8033008622fc080857512b60f3c0d78a0c805b00c41ed815f0b0a2dd45844029801e000c61b85711872006c61e81630e261c641e8802916422c440308d33090622345488bdd070e101c2f787dd050e2f5c11a895f020100a60018c370e321c4c2038003186e008c38c8bdd004a191c20d4019931e006a007c003186e1222001c023187e00640018049003630f46028c070f061cfc64e8f71152e23ec0628e97049a002c76a8d0717e62ffc59f802d1872397c4cc88611d563d74014800f0eb61c5c017884917ea02e44d288111b8a0f3c37486370bc900be024800317fe2fcc6038ed5180a3fbc00d824d187a1cfc06283d10f0623ec0458c9d1ee2006459f8d07152e00b461c8999028e34cc4308b751cbe003c74b8eab0eb600bc6ec80cf1eba304c55f82c70cbe109419a8fb10fb615f40418c8100ca2b7c18f808c805f00d47ae857d152e3ec461e8461117e2b5c1c681f31d7e2fd44248c81005e3f6c3ee81010aea00da01ac04300662742014c0030092006c61e8c05180e1e0c1268bff17e6341c47d873f152e327400c802d187226644308f5d018a3aac72f8e971bb22afc163857d1ee2002c7f78ed51f62392c1558d4b00a6323c65f80290fb6331c4248c8100ca2b7c041831f011a00bc7ec8fdb14560b34190806c805f277c7e28fcc805b006c1268b6315c625b43928033061604bc5ee87008033000c024801b187a301460387830e7e32742be8f71018a022c47d83d11d2e09340058fef1daa3ec449b80ef187239747558fc5091220e41658e4b18fe0b244b7875b17ea00644ef8fcd190221247ae8c3f10c20eb200ccc3d0036000c60283d1180e0934062808b01de01243c1873f193a23ec49b8c3910720b2c7e28fb11daa3aac74b8e5d060e31fc48c8c8f0016122472582c912de1d6c5fa886f0fa2014c3528fef15be0c7c0464003987e012400c801b187a022c1e8869d09ae09540038003007e02740618063005a1de408280a5022d006655683ed014e006c0f283eb0036012461e814d187e02f41ee88fb0f05000e61f8003017a23da001cc3f155a000c6aa88f68007006c0178c3d16fa0f4461f8aad005a095404580491872012c61c801b187a022c1e8810716fa30fc59f8007005a095402480c100e2000c00d8c3d01160f440838071002e006c0178c3d005a01240458c3f155a0f4461c80390b162a5c000810716fa2cfc12a88f7118a1c0c2898b5f170a310400c84d7176a2eec04e8779144e10140568461008625dc4a285ef123e1a0a00cc3ed0caa079409c82430bc215ec00c4003820a026405584d7060602743bc8be301360a24510828d08c2170c03d80030be202545ee8035012e3434171404b8d3a2b5c1f680ab014a07940538001002e162c1c18a9700de012a055c10500362ab412a83ed014e0e0c55683ed0f9e006c0378aad07da006c01a86f30f9a26ec6068507051602ec09b8736814f2ab459f813b108210dc219404b803609541f681e50bde061c00c82430c16172201cc00104aa171c052877907da19540f281390706090c446806f18cd00be61e801b07a20ddc231402d987e2ab40168c391aaa23da016cbdd167e006c47b82db155a144c008800d028a00e461e808b04aa0f4406682910092200420d8a150c562ebc2038391013a1c4c0e680710d8200bc08e8549111a00b2024c04900960a4420d8646809726fc61f804903ca30f4025801b155a1bcc18183408097))) (q (q (ReplayFast.packedGroup 5 0x12c61f8bc10079007600c8039187d005e00c8045187d005600c8015007230fa00ac01b003209345ee899903ca00c45e08c3e801f006c04782dd1835001600a8005002e2c0c0078d0718722b8c61f4017800a003c61c802b00362d8c00c80170e22080c302401780321124488890b00a62f0461f40158056006401c8c3e801f0014007801b04ca00ac00c824d17ba08fc0f28031178230fa002c02b00322f7461f8bc10062006c0028017002a30e4126802905be315c047810501fe00ac5ee8019112603e42d987c912861bc461b815711360e541474017987e00dc015401580360074459808f00da0652002c01b005200ac00c824d17ba00140b0826502d622cc5b48015002e023c179806d005a02bc4c185b3152e01840278b0d1602007c0638354803f015c2658973053224c2002c01b005200ac1268c390092007c446887f01fe004c48a81e10d76023c0168004803f00ac014802f008e012400f8c3e805b006c52f8140803f00645ee802d052617b44078a0f00362d44461834d0142275c3bd855b00ce007c0478288808f00bc0158c3f003630e4024845511f21c2c2a9801917ba2d44012884f03662754026889a805f006c02e802b009230e412681e501fe01d42d9802f100230fa017c41b0afe0322002c01b005600641268bdd187e2f044618b51014216d44aa843b008e154c37e80cb0bb600bc4d08bf7068e02dc0028b950cc60a3c0bf86d3151a082c3ba405d805200ac02e801b009230fc5a883e905d6042400c87c90f9e004c08689a1073a02fc0ed405d805630fc5e0801917ba00c2024cc37128600645ee8c3f178200c2017cbc100320124085805e8053006c0b48011001a00ac12680691872019407582f100ba23942e88c37008e01441f4830b02121f745a3800d0022014400c8bdd005e01bc5918b1d005101be00c874f12520d544ec808080cb0044006805100560194034801b02d230e4126830b17ba203c2d98019141e286c1478577001501962f68011052200340158051187e00b600c8bdd1782019455b802c80d300ac68488b280b7006c0018c3d00e209340f287c900a208fc006805a80ab00645ee8acb15b600b2028c01b03ca1f2406f404b8036301c23a80510d7500ae01580190096018c61f404b8036000c61e824d00aa01a400c804b187d01a6009823b02d20d0402d807312ae0ba406d80d111e2166435d405b800630f4038805a80ab006c00c824d047e012c61f402b8056301c00d8003049a004c02a823a80b7006c045834105121cfc07080f080ab301400d800302d230f423a87148057301c00d81e103be079461e808b000600641268bdd1166) (ReplayFast.packedGroup 4 0x600d80050bde039c00c8bdd000e01b44b4882300d601cc5448013186e02cc1db8b771a1a005c0f287fd131e016461c802300760004116821b051201fc04880fa800f006c003800b002632b461e8009003600644c78605178230fa004cc391882039c004801b05d6039c000800f011e0adc2d78c5d08c200540f2841b01ba02d461b4015803630e400285ef00322f7401980270f5a2c5439d4009820a03743888c371522001461c80090bde00645ee8ac3046a20c450c87c701c62c345ad803f00ee03b456780a28017006c00385ef01ce00645ee8a91141e08d400a801700ae002c0b086f11a66023c013400b800a2a440738c390b0206b400540178036039c37287dd1a6630e200ac01b01ce2f7401081a1131e03745878c3702ae01f2003c019008a30fa002c01b000a0064003824d002a30f4045801d180a005c04d8063187d007600a800300322f7400e84d700621f24009805a803b006c00a8c3d000e022c0028019049a026c00e801b002a000c61e8071020a07840ef89c507a2132403c81e5000a0a6c00c8bdd180e01841c48c39111a1f9c46e401d80c630fa00bc01917ba135c01a8c3e802b30fc00d8017186e005461c8b6300322f745e08aad006207944a1871109fd005e00a8c39000a0a6c00c8395002e007460284890026)) (q (ReplayFast.packedGroup 3 0x17ec0028999007230fa002c003000a30e444386b316c60b0409e836501e9000600d80e717ba17bc000800d0022014440789d105ea002c000800d002201440738bdd0bde203c17a80090036044c000800d0022014400280e717ba17bc40782f5000e30f404583d11676040409f87b10ee216140b28921186e2d1c61f801b00322f74012824d00662c8c2db80550085002661c8009187a30fc00c8bdd178200c2005c00b07a2006c073800d002201445ee85ef101e0bd400c8c3d0f5a0d3459d862d187d002e2f7801917ba010459d84208013006c089800501ce0f4459d8182800f00340088051187e00645ee8bc10061) (ReplayFast.packedGroup 1 0x40018bdd003200140188bc1187d001600d80010006006412681e50f961f3c3238bd70b66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400080a000008000008000000004000010084000000860000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400080a000008000008000000004000010084000000860000004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400080a000008000008000000004000010084000000860000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 122, 159, 183, 205, 207, 215, 230, 235, 243] 0x808400080a000008000008000000004000010084000000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
