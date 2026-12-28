import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2246)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x620bc1682b)) (.fork (leaf 0x17627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10760740c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xeddd4254)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11fe38270)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021e43a839) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe0dba372)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c436)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11f88e)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12fe5827a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10d613266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11d80a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc5a8b3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x117e2826c)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13a2540e815)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10a60d418)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb956b236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13a844)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f725e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x120890)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x114a27)) (.fork (leaf 0xfe1dc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c440871)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5b036)) (.fork (leaf 0x1a625449883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf95eb25a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e88c)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13c8c8)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x131832)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x140850)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b826)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11b806)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x121e3c272)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63cc59873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844f89d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2043e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14620c11803)) (.fork (leaf 0x16a2744a815) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f8ae)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758730c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13e8cc)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xee1cc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf75e725a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc05792f0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12964b276)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc838e)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac678cb)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1378be)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1035ff260)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcf597242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x137e6827e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 23 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d432855) (leaf 0x142854))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1338b6)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12c8a8)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbc5712e0)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x125643484)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043c841) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x14227448821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1368bc)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1005f93f0)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110e1a432)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2102202402803004)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc3d802fe)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12a824)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb355f2bc)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11de34270)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x105e04406)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d4d8)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd5da4246)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17627c4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1161f7)) (.fork (leaf 0x15a2744688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee5d53a8)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb6565234)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1398c2)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11361f26a)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8623e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x130e5a27a)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdc5b1360)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23542c855)) (.fork (leaf 0x14227c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10de14266)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x128649276)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13766727e)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10ae0e41a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf25dd256)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba56d236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x124e42274)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1422744c821) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x115623444)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf825e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023c4768b1)) (.fork (leaf 0xee19c2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x72064)) (.fork (leaf 0x1a625c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e8ac)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f23c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12c651278)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13623445883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xeadce252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb255d2b8)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x138840)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105603262)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x139e6c280)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2844e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c416)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e4748d9)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8569236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf37c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822844f899) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x114621440)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf625e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc8589310)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13365f27c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdd5b3364)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf85e925a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc157b2f4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12a64d276)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e00260)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122894)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13866927e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf45e1258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbd5732e4)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x126645274)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac5d8ab)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11762726c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x114197) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f84e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b434)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc4d82302)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xecdd2254)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11ee36270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e4da)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439833) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x132834)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1f7)) (.fork (leaf 0x13a2444688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee5d5254)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb5d64234)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x139842)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12781e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1358ba)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744c895) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc658523e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13065927a)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10d613424)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x11d88a)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b8c6)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c7250)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11862926c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xcdd94242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f45089d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf1ddc256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb9d6c236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13a8c4)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c124e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f891) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11562326a)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f73ec)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc9d8c240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x6a054)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12e82c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12be50278)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x11e23445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11c63126e)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1422741081d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1408d0)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b8a6)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb7d68236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12263d272)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43a86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe35bf24e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc7d8830e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x132e5e27c)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdd5b324a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1be2844f88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x16228448889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf7de825a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc0d7a2f2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x129e4c276)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10716f) (leaf 0x137e684ce)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12589a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf3de0258)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbcd722e2)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x125e44274)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x14e29451883) (leaf 0x63e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x116e2626c)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda1341680d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x130830)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x134e624c2)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b268)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4581300)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12a8a4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11a804)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11e635270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x106605262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x13ae6e280)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x141852))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x1422744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2344580d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeedd63aa)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb6d66234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12163b272)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021e42c839) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe2dbe24e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2026a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13165b27a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb224a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2844f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14426)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d8aa)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128e4a276)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc8250)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13783e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x102dfe3fa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xced96242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1376674cc)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x133836)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12c828)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x125643274)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c22844e891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf83ee)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x73066)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfadee25c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f2fc)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13a66d280)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2844e88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12363f272)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f42e83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1c22844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e2226a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf63ea)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120810)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xde1ac33863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5702e)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf8dea25a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e80c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13c848)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe95cb252)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x103e003fe)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd0d9a244)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1386694d0)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb215c2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x12223c46889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf4de2258)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbdd742e6)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126e46274)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1722dc5a8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11762744c)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde13c1780f)) (.fork (leaf 0x117197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1021e43a859) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe0dba24c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11f80e)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12f65727a)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615429843) (leaf 0xed5d3254)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4d62234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11f637270)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x107607262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd45a1246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25943b640d98a72036429a43078ece22ca182c7d911690bf63d387ad02bd0b9645a839b017a0d92171c5c30b8a145a16ac39111fa0e2a165c20905b60b0214dcd191a360a6c43488b2857b2b8457b42bb927a14fa15cc76f116509fe43c827e856f34140c08d06856b242c0da42b3839609d2158cc4305aa3112157c2ef12420baa156cc15185505ee645817b19190aa669282a885570a0c1754297852e34ba154c2971a590a9629d893b0a790a8e3e0849b05110a8627a84b8853f17d42fc88c2853b333c1ce8cd08537346420e8d1a852f34a40c68d2a852718c4317815a851b225445142898a6a252c29b427f90fa230a13dc62d0c56056a13bc92305d909d60bb81b284e7168440842698cea258c336426781c6044c0af42658bd2255c2f542618a32252c28b425b831a112201bc8b506c20da401b839902b909661eb83d90bd1095e0b286210ace157a128c2d3059e0572126c32d0819091e145828902ad0526459876702921daa121c25704ba0572120cd4b1ab5073e0e78b8e847f073c5c64233839e2e2a114c1cf1711089e0e78b868327064c551422583262a82111c193153d08860c98a9c843f064c54d419b83362a5210ec19b1525086e0cd8a908433066c547421783362a320cfc19f14ed08560cf8a74841b067c5394207833e29c2102c19f14dd080e0058a66840306ac50a41fb8356284a0fbc1ab142107be0d58a0e83d702a44f941a5834a278a0f3c1a513c1069e0d389d4835b069c4e94199938a06b40cc89b683cb06b44d94049915201220f1c2010dce22d20f0c867098e19220ecc753062a0baa0ebc2fb05d90756142815683a317cc2b685dc839f2e0c0008b84837b29e42ba8a7a835322b42ee89390bb506864f584c913d9067e535816514d9066e5448a8b0b01065e53c88f914f506565528aa701f703ec45685a283272a5c0bc8a988157296452b88f3145d027604e8a428017002c5298a430322002c0ce81ab14a602ac5028a15144e002c0d580a914a602ac52a8a3b147a28bc5118a13037a280a0c8ca1911e2286a055ca4313f623944fe400b839e02ac0d58a17033a28240d489f9034a27a40ca8193032e066c0cf8191001635646ab89788017002c4c34191832226520cfc19f133d066e0cd89ac832f065c4de4193832627320cac1a113b502ae0d5819d015206940d38a2b145a286c50a8a05140e27f44fa89e313aa07440cc8195136a26dc4d889a50156268a0e8c9c50a5e27020e7c1ab033a02a451f8a41145e06c45138a15140e06f64f989eb11c227b20d8ca2f143223b450d41ad835a26840b089a2835b06544d241ab941605c4506419d815206a44fb40a9835606b40ce8199032a271c4e489c1136a26dc4d889a50152268a0d6c1a713ad06ae0d289e4835306a40d381a113b106a60d289e6834f273c00189d0834b27740b189de8343064c0ce89ca8327065c0c989ba832f066c0cb89aa8337067c0cd899c833f067c0d08d571aaa25da0d0c00b1309067e0c88992833b064c0cc89b88327065c0c989a8832f066c0cb899a8337066c0ce8d551aa625d20cec00b1305066e0c889908333064c0ca89a68327065c0c98998832f065c0cc8d531aa225ca0ccc00b1301065e0c8898e832b064c4cb8195032e353c6a6896e832f002c4be41958322262a0c9c193032a35446a78970832b002c4bf4193931a06464548988801722944bd4009801224dc005418f801224d4005418d801224cc0054181801224c4005417b801224a40054007801224440054005800a234c0034179800a23440034171800a233c0034003800a233400340018002232c00141658002232400141638002231c001416180022314001415f9156229c45f415d9152229445e415b914e22ac45d4157914a22a445c41538e16001a0a6c709000d052e383800682931c1400341478e06001a0a2c701000d050e37f8006826f1bf4003412f8df6001a090c6db0005047e36c8002823b1b54001411b8b32001a08cc597000d045e2ca8006822b164c00341138b22001a088c58f000d043e2c580068213162400341078b0e001a080c55b000503c6278800681cb13bc00340e389da001a070c4eb000d037e274800681bb139c00340db89ca001a06cc4e3000d035e270800681ab12dc00140d3896a000a068c4af000d03262568006818b12ac00340c1894e001a05dc4a1000d02d624f8006815f11f400140ad88ee000a055c475000502a623980028147001c2378004813f001c23680048137001c2358004810f001c23480048103001c233800480ff000c232800080fb000c231800080f7000c230800080f3000c22f800080ef000c22e800080eb000c22d800080e3002422c800a80df1154004406d88a60022034c44f0011019e221800880cb10fc0044063887a0022030c3fb0011017e1fb800880bb0fd4004405b87e6002202cc3f10011015e194800880ab0c940044053844e0012028c2250009013e1118004809b085c002403f83ce002201ec1e3001100ee0f080088073038c002403781be0012017c0db000900ae0578000804f02a4000402580fa0012011c057000900860298004803f0144002401d809a001200dc027000100660028023000d005e002801f000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x108e689842288d7344421142b799de0ada234cced056d0fce67583f287bb33a41f943bf99ca0efa11fcc7b047d08ce63c823282f731dc0bd83dd190905ee0bd8c9288cf2f7c1fdc3cd1795088e5cf822284432e74110421b9736086a1f2cb9704310f3611383fb07ca2e541e68ba487cb0f945d943fb977a2efa0e7cb65039d081e5b1820683df2d840f743f196ba079a113c465044e0fc45ad83fb16d50fc61f88b7888cb2d14231cb3108c32c6c22fcb0508bb2bd422dcadf043f2b2c10bc195156d081652e81ac832b0f6c0ca821f042e29f452d8204832b065455443db948a0f6650e8a30834326c40d04241935e0682100c24104020f646a0420184023522120c24107b60f6469f43db8402351a15bc2b71a060f6c67c42b7856e34321f9c3f31a020f6c67b43f3856e342a1dfc3bf19fe0f6c67a43bf856e342211fc23f07ba322211fc17b192d08ce11983dd190d08ce0bd8c94845308a41ee8c82845305ec6484223844608a41e68bac84530f945dd4223977a2f1a110c22104460f345d5422387ca2ee2110cbbd1789086e10d8221079a2ea2110c3e5176d086e5de8bc28433086410d83cd174d086e1f28bb484332ef45e041cf839e08641fd8b7284330fc45c04207847e081c1fd8b70840f0fc45bf41ef846607bc1fd8b6e83df0fc45be41e78452079c1fd8b6c83cf0fc45bd41e583ca088c0428a81043507960ca8aac835b06b41108219040e29fa0d6c195155506860f783bf0342079c0d681e507e50fde637830318d90dc6101831902b6125c1b8433b9886311419d83f687270a1c18a82ea87170bec1c540b182ca0cc405b80b086df22b42fb839282c7058c1b7445982c20dc2146c16501fe0334058400980120a3222bc7c105550a860b182a083a3074445641dd8d92077222aca590a96295a163c2c512360b1a229c2c911c60b0a228c51b128614821ddc1b5120a06e20c7c647128a1912073c2ff031e0eec22840c782f20e6c0638151017a039a227c6cb001220b43df88a2870f0e1c45b444d80021b72225c7db116911260c68890888f063c228444582e213ca221c769116507b600081ec88831dac459436186c222d221fc165016110f60b0802886d30da445a435f86be22d21b2c36511690d8e1b188b488770e2445b438f871e22da1c6c38d116d04ae09588ac824b04944564127824e22b2094c129115907a60b2855e800f001c0f444398fbe22d2219c5dd115910c62eb88ac88371f8445a4269831e2272106c163097107de0048456834f19ec134419182ca188c2af857e810b08340428a6114ae152c52c4085883607dc521819103ee290c20d8085034e28d450e81ef077e06840f381ad07e607944d788d9136106465178a330322069a042ca19010a286a091c1231159022e047808b02ad10be56d85fb15b9109e3d087a911850fce1f989c283ef07dc525429b8536347a211c29b1a39106e0fb8a4c834306844f743bf877e27fa20ac67d0c85101e409881704fd097e5f8825f17e50ffe5968681165d0ff6621879718890016304816f02be00140ae43fb96d21b245b343f996762cb4597890c87ef1e8c46143f585d623ac17a4399847a235c11c438b84da0bc219bc82b05a30c6440342cd916a07e41cc8364840716942d4815a83f707040da41eb82fe05f40ab41b18b6e16e40ad41ab871622da0cfc3e3066d06760b08480833716cc2d6815a832f191c4a9864283272194054c56b0c7d027616882cd1181002e0cb83f50326066c0d28a87033e07ec0f5800b015206740d58a6714ae29a450c81b1013a286c52c850713d902764f98a07013a286c52c852313f9027650a8a03142628a451d809d149d07ae0f58a23040602ac51b41fb840602ac0fd8a3b14a2002c53443f5832a2ac20cbcac515860fd4559819715690fd60d28a83043a089410ac195155d069610a83f503ee29440d281fb14790fd653281f71496290c5318a5911ea295a0fbc1a5147228dc0d881a78332287a0d2c19903d628920ccc1f707ea0fdc0d281a707e606621fbc1a113e10fd61df8a0087e726fc24e89c087e32dd40038b7687cb2ebc0028bb087bb31f43e08c7e87b70f741ed88b519e2207c67943dd915a33c41e48cf287b733c41e28cf285370a6c68d88731a310a6e14d88b487b334ec0c78d3c8403350c0048d4483f707ac5148201077e067450241eb83f60f640d081ea87b30efc50143cd974622dc1098ba0878f21942b9863e877f27ec26c89fc876b2fac5ff8c0117e22fcc5f2891d17b90eb60af839f82e205721cec8650c2e214a1c9c4890bbd0e0e000838286ff1ce41bf439190422054405438383e607b21c0c4c10c910dfe39f815e86f720644054373916a054c0a387da86e313dc242848086df1d4425e84b886cf0c9c1aec4f509ee056a1adc8670c810d6666783a119a10d5e0a1812f06a50446068815f0222045c32043558bda0424068815e86a722cc1a7896b0ed90d4645a87dd12ca1f7a072c0dd01ca14da1a7c765116504262f481090bd90d2e135826302b90d26363857f0bd10cee6218c4505621eac4594339909a25ac42941d58502075219bc211070d0cd645680f9077a0492194c5d91159041e08381110bd50c9e29c80d9064b15140af432381220bba18dc3010606147a18cc70d0e1e056a18bc39907360572186c8b30ed6)) (q (ReplayFast.packedGroup 6 0xa6e120829a88db090423643f384820fca1eec24107b912c664c84b08c773264257463987ee08ca11fc3f718d608fa31bcc99194118d664c8ca28c67033c21f463182ae075410782be8bf31aac2fc462f8246008409440ff81fe040c0ab462989ee16cc0ce410d821604340ab4627915a0f0c0918033006a09822fdc485090e22b41dc85fa8c47204c40b88c28bcf026c247832686df22b41b784890bee179a308c6930d1e057a307c31105d5183633e81968bf703e409145f98d8616c43524213842622da2fac74f0ea2056a2f3c95106510b765f8826b17e50b5e16b82dd1181138e44b84e28bcb29642a58a568bc7286427d8a1a8bc322cc60d82b10359177e0f2815a8bbb072c0dd45db99ba32f466245d9999e0b3c66845d7834206f40ca82bd085d175601983c30259170e1d388b684ef0c04112c27705dd079645a88630dc60c12005c1bd044a079456385d30b86002a0f2c1e50015174e0ac8ab2837b29e42e98a7914f606f405f88ac8ba722d42bb8a7a848333f441541a18ba6068424582408ba722b412080350341170e0d280848107020c0e9855a8b7303e429ac3d507650e1e2178ab481ab22dc10883d5070d034e06a80d30a69067e0cf88b6859f1fb43f5815e8587136426b82c28413082416784528323056c2b5819b0322056a2dbc21106220b222d7c87f10a116ae45a85710c82046c225450b899a142a106c4d3041916a62a385491185169e2a184cd0a7d078e45981e3098e0c1a15cc943057116960a681470885164e2c9894109bd168e0af8491064d1676415849b0336139a2ccc543099a14ea2cbc3d707650e3e09e813b071d0a8626982a08b2b0c44415855489bf19ec26f45938cf615c432245919056126c395458f81ee22b22c6c6b70d6606dc07588ac822718fc08986428a131acc284430986121ecc459458b805a10f22c4c4d70511043e08785ea81cb103c20640d781ae03921fac31107e9161e6088523985230ec291442b8856103229bc08906020bb206fc5f50bd9035e06f80d70a6d16166628cd6835b308c61b8c4c833319044a786428157066405581ac8b072f445f2456d8ada15ee35981e08af3200c4274565999e1fb4668415995b6056456e456398860b846224561996233122afc2150401157656d860915b90e3621b842910a10bf648d838c81e3310c17e8c4481bb037406b844081c303c40708440834f15f40d3417582e605d40ab41c9839206da2adc1c101d606da2accadb0c022b722abc8b7197a0a742598cc719b6146a288c3970a21148e2558461095a319425782330a45153633c854c8a9f153c45b45558f82126c39740e581ca11022a9c5f3105617aa2a8c1e902b5153e10782d48a9b19fc461454198763142299cb9103fe2e4a297c08906020bb2294c1cd04e9149e02d88c08a4b056c24c85ec8a4712cc651851b0a4332d46638cda8a3712e41ee829708d6085415482008a230e54460450f8cfa057a286c59b0b3e056a285c67d0ce114262b6863e8a0f1eec26b849b0a69083625d820c837306cc48181b88a0b15f433d86728a07131c35985188a0316842da81fb1159107643a841d116513fe3a28741118507fe0f181ff116513f61de80330469136e20b84da89e722b409288f7025513c6085810d03a913be26685430a8113b62d785ab02b503d607a815689d71b84376844c89d320942fc85ec89cf1cac397813706a91396198832f02ad138e2d8882b100d138626185430a39052e21c814b0609137e2b88640898b22cc262864301e2110226ec865109d136e20e884e89ab07c40f644d1841e07b225fc02d097d07d60fa81ec8197032c21f44cb868a0d0c0ab44c981220c5417b44bf83fa0f0c11a4467882e103216ac2d5116d1076439841d11691196456803102aa049a231c863109d11866288c53056230dc60c8c2288bf32b46604229993a31cc114445d9892317222dcc1f18650fee5fb8c0c87e32f345f043e5979a2f9a0f3c1e707c90fb61f883e487d72ccc5a3421f843e2c721edcb0716390f665838b22842f085c57b404380862b4a1e6cab915a50eb60218acc86432ae456642278432119c5fc421984320fec5f142198642079c10c822717310c861e68bce83cf0c840f3846516bd0c86190846316910c8615b846116690ade10f845f163d087e10f845d1611087e10b845b15f1085e0ca821f15c506560218217159d010e1028195157500a60b08043005109ae135873d0e8e098c1d640058c02059c002404b8642012a10ec3ed07d506660cc821c835b066452381ad07b6297a102c199040a0f64524429b856e0a6a234c469053511b615b846c897311a423644b7999a338225acccb19c112ce6658cde8963329465d44af994a32e2256cc69047d12ae6208c56895330fc62b44a798823152252cc3f18a9128e60a8c2c8943305c615449f97da300a240cbef180511fe5f78c0488fb088c5ec41cf96a6073a23dcb55039d11e65958b3e88ef2ca459f447596562d02239caff162511c65808b148017002c577422580162bb210eca470409066610e81991441087650e8a34840334c410042159a6234da042c08515ad07960428ad4801702140058ad8834b079455e408588e20854112821d010a0694542447183ca2b02237c1e5157d080669a8200852f349c14b429b9a2e0a6a236cd150535) (ReplayFast.packedGroup 6 0xc0417646ff91660bd418186fe848b091411e40fd8cd6331a07ac0fd01e91c2e1f583ec8e13122c01a88ac8e0f00d428c4705839a02440dc47038bc6290c2f28194840b178c10246dd961a2c8436e47018bce2fa237fc4c7069d18760ab807380e60afa290c61b0c3a056a102c5e504090a362c783110a41007e265828c803b007c00e82388d1b147c28e868d006a1adc091469785f21a5a37ec8670c2e0e320bcc2db0f4e05e2169c2d300d60b1a308cbff076a2fc45f986e117a21cf430886fb83de2cdc5a546f997e21bde1a58bf2858b17840bd420984a20824162806b02b918d612582388be70f9431a4415882a17ca37ac0b706c114ce45984c70de5033e06780b083df14cc0f743ed8a660fb2103c533040d11ee299847a839f14cc0e742198a660862113c533044d1bce4598867060d05e60bc815c8de320ac0cd88108ddf025c17646eb912622542d446a3898e1a8a374c27905f60bb2047c1cb0365010604780410879141e04884fb0a0d1a1641586848237052c08d815e804b0b2401282be8dcf10a421b88528d4b075426881568a430bec13682f689432f445f583b508fe304c2508c27094a30ec2378c51096618e4290847c89f313e435586a480f701fc03d849b0add170e1ff8b3a8aef06dc15a8576862f158c0788003062d0e961d285c302b91a4624986908dc32fc43a38bf28dbb2ce458183da8db7329c65846558b861952283c6c70a0d1b6605f83608daf124c2fb85ec8cab0e9432a45698d9206ea2a8c6b70c7d080e4598791040501de03b807b0b3615a42bf85508dab1884312815a878b0f141e488b5103222b231dc63b12721382299cb590d6e2d5a042c533010a1b4c5684085810a2ba2369cadb15ba242456346d198120a1c60346cf90ca18fa366c8c30cfe21ac32146cb90ce185c0cc419f916e067c1f18211125610ea351c8670d66188435145d18b9e174431f46c584da0c4433846c1956a0f344568ae515ce056456383208d7f02240e082b5856a06da35ec303088117ce089815e8adf066c2f443fd989a313c1fe8c2f08b510ce45685f30ade10ca35dc03503391ae635e85470a7d080e37283f680f301e4101459f8632167a34bc2ff118119c617d82f48cdf022413b463b8986150c28f433f867e0d042c744598f761622101c20308b118d65fd825f0c8d11e6431860688eb11e423a8b2d165e2c944868b16860b22d443283048c0f213c4b188548c07290c2f180aa89630a043074021916a0d94094812300420c5a11fc23f0961086e11f863a83df07bc10d4533810a2baa258c6350961088e31a8cb684430884299822317b517e61108bd68bcf08845ea458f81261a5a2c6c2b1116603c430386030675113603f831903fe11321c7c4f90bf10bf604385e6827722dc09d813d05fa0e3a2aac6ab0b19140635586b70d66163c0db44b7862215521c4c5b10a0107d6197820f03e90e0e19f84b686b31254337434b8e7a0d2c3a381788573333c66883590ce1051e0a388b3029a0ae42d24051865e0a041078382809b22dc026805107110f360de83cc85e3024417846af80ba2302356c33f0682055a354c61f109d1a9e0e188c08d47159c31f46a1867a22da1e3c4c70d660f1a34fc2ed012a05d231ccc650c711a7624d85e88207040c022843c8783056c0cd857f0c261a4a1cac8b507820e541b4469b8e96219c30b85ae8d3315fc3494697812a055a34ac48b046910c6456848508611a4e2b581e8890f18a424382348c53125431446918bee17ba134c86f04d110ae0bb842a8d071a0c31f446f88de18ea347cbc917a1085e0ca8217057a05645634637989a05ee31b8c6102f51a3628e89390a3d176e2ed83dc8d171b8c226445d97e224745f9422988ba08a2344c8ad0256236c094468781e603dc0ab46858336201a341c95f0c7919d658b83ff16422cda290c6350a410fe659e83f9162e2c82339c33f09a1167e24c859f090a0672338c3a3118119be2cf84588c232cb43088b2e8aeb22b40e0812482db0b7c12d416982d205b446040bf817e15d4456466d98a2336c6328cc70c7219ae31a8cb4874b0e9445b4655859e000c0ae465380060b6c0ae464d90ce18fa324c00302bd15de3648672817302e405b863f10ca22d2093c8ad024e02fe05f85771169191e5ee8bfd17920fc206fc6bf01bd155e56d8add02ce05bc0ae43258a860c9229ec1fd076e08d228dc539128e14f20d5c5810355135624d8538896f09bc10784d480a7014c0ae4431915a15cc40c8430895f13ec28e44ad805a03dc091417982f2057a0f1c8b310ce078a1fbc8b30572110a120c241199212dc2ed851a846709041fb8c9917d611fc15684a5095a12bc2ab8cb5194608cc6328c511876309c1da8c128b0f09041fb8c991802304c5fd85868a4709041fb8c990a451916120855688fb090428d4469848211a2237c3f7095908a664c83f704510efe12083be82f70fdc0bd41bd837a11ba1f6c53307d9086e299821a844314cc11041a58a6611f20d0c1bd0349010e0d081bd008502160de8084843306f429981a10431079e0d08533037a079a10fc1bd0342087a15bc1bd03420ada113c1a1037a14cc1138c0c875b06840de83ac842f06f40d08216832b06f40d08194840b06f40d08204815706f40d080aa88e7002c2394471801611c225cc2410971))) (q (q (ReplayFast.packedGroup 6 0x66a051c6010c12057a04fc0a3013e0c9429f893d0b31030619282fd091e252429f40bb98761d146288c230d5d02d605d851f016a03042f640bb817603142f6405b86321b4202bc68d02920c9202ac801109d00d601a8245050e0bac3e082ed061207643a787510202131c2f183b1105e04b402b849b0336015435b81b70d920d2408483670632016a02ac035048a0a1c17682ff074a0bac185806d06121d3c3a884c710ce015430c83af07520ec4417863f04c202fc2e68627037e149c0c9831906ba12dc270826a80b70d5c3954057875e0ea41d88597116d00f639a81430ee100d643380550c32015c42885790202131c12285e307520ec44178117093622dc1e9836b0d6e1acc0db84050c8205b41a480bf0632048c0948035007a18a402d815a86d722dc1e983cb0202045c24d886700aa186402b88510af2131c12285e3075e0ea41d8882f031e18fc05f8405038606fc1b584f509ee213c400805b02b6064c27e86970c8a08f21b5c5e3105e0ec4122886700aa186402b857910a2045c080849b07520ebc263818f080a06fc0e1863f017e22dc1e983a50e0e122c2a2854304ce09ac36d84fd072e118c3ea836b1002106439a814307ed016e26383af0752016a202c1b70d9219442f44117875e0ea41d88597116d04061d783a9076214d445b4055880a178c12283b1036a070c0dc803b00de1b2402b805509ea13dc30b83b1036a1adc43384c70c7e02fc1d783a902020a1c2fa82ed032617ea080c0bf098e219c1d783a9105e15e408b884f1002126c2f4810100b6056a307c309064517ee17c852680b7016c2eac11d025a1bcc1848224825b09b40eb4107820e043c31e405b8b221a2c3e0836509fa0bbc02d869680ab09141d885e3036a1adc43384c70c2e18fc05f83a9075e063c20281c3037200ec03781fb00ae20bc096848b0a8a150c133826b0bf60a1c3a8805505da075c27e830906ae064c2ea45fb90ce06e4364882f0af2214408b849b0bd219422eac3190e69045e1d783a90762165c45b410f822e043a2ddc1d505d5122e22887090e661472202c3b1075e0ea429a88b685cf0a1c3074245916e09143a5874f0ea20a1c04a809309f60ebc1d483b107a61a940b280b7033617d418c84050da2121c0e181bf0346122c17382f90a2202c4212836b070a01941644245898e219c04884fb00ae0ea41d8882f048a18640d188510af222dc1ea83d7093616ec4008893083e1b1c2d3825909ce17b432886630f6e066435c827f0c1602dc09445bb90ce015c1228619109d107e04a8093075e1a921a5c14901c2057a135c1130e0e09ac00b834a848b219c02b88b70d8e0912205c69705be1102202c4970bf60672122c49b07620914058858104b2200c3034245812a024c1d786a481cf0bec0a440d7848a0bd202bc8b70bc6107c30c840b02fa1c4c201817f080a0f5c1ea83d3075e0ea41d8882f074a039c3528161005a162c11a849d05f6175402b87510e9e17d40cd834880af08d418484c710ce14cc02b81bf039216ec0db84f50d92115c2c880d7023a16722eac82f100a0bac39286c706920a8c2698318883f0f4c1e585e3075e0ea41d880e70baa06e40da803b0506015420f80e48bab0a0c1eb849b012a024c07383d307960ebc1d483b1105e10a435280e5016e02c42c0837906ca185c36383c70bd617540df816b02511d560df81c503751d4e05f81288e6b1cc449e87348e9b21c42c947138e26163a0e3c1bf038e06ea0b6c6150541015e11a823900ae05b424547498e7a057a2e3c1bf038e06da0b6c51106d20dac438830d017e05b4340864080ab1a5c460823d00aa0bda073c1c301cd07260df81c88b7706fc0db86c9007a049428185c70b761c72124c02d087a092411c471985623062389c3af09a222da368c4990d75039e20980e68d5f30dc31c8c4d0cd605ec6638cb119b633142368cd7052e0fcc2af846b88d60aa22eac5d50d2e08f22eac05d0da1122e11a823900ae1aba096c4c700be017411e870706121adc2ea8129025a122c28146db80ba1912368c6971182015417a46458d2e230402a82ee881f103c20988c08bc7187c44b838e86470c5419144a18da21c6425042418e32088c12086450db5085e38985e3042d1d1e38c82408b0f1b4438c858684671b4438c82328baf1c4c2f185d68a471c64291447d8e3211f21fdc6d107f5128e36884a2855b1b4415640438bc6010a0f3c7130bc6079a10fc5e30e26087a15bc5e30e260ada113c5e30da21c4c11343ad8bc60eb20cac5e3032902ae2f180aa857b1c4c15e44738e2611ca005c71300162bfc58a42978e320a5a154c71905511d163688c108e831c4c57e473f8e262bea39cc6d118251cde34b88c106160bd2383c23d06120e9438382388a770aec29d418f832e063a287c67b0a1d00a601680288e670c2411a46d9816e10fa0c7c643031e107436c472f805a0102394c147029212dc18482f48e4f02fc31f4725862a0aaa293c3650a4e13f61b0806306c90e9618084fc84331c4c36885e304320fec38d8226859f0e940b882ce8e4702fc22543058ad60c1238ec49b105617b2061c3c3024502ce06180b3087d1c6e22e8bdc8e3322dc69084371a4511c63898afd08e11c5e59383f88e2b1364035853e84cf18fc1338642819702dc065471395e2186457947118112) (ReplayFast.packedGroup 6 0x2ffc252873908de309c2598c3b0651114615e8b0c886709742504421857a0f6a20fcc43188a158c0bc441b862a0244175409f899a027a20cc3bf07fb108c15443d587da05ec1f883fb0541082e55a88ad188631142b183970f5a155c10583eb07da0ec61f886f907f505e63d68178875f09b417a439f97ba2fa46178ab5115a2f245e883b517ca1ce425185230b0e1d145f88bf30c8e098c39e8171073d0ea61ed870a86c312046178ab5115a2f2411d82fb17a230645f584a1055a161c1f28c43188a0e5c1f687a702e20d821d2c54301ba14fa1cfc3ed06c3082c1f5417195b62b742ab817101450d666178b250b862d3c10385e716422cdc2408be916962ffc0f7873917a2128c5f2858686732c3433a43298cda11f2191c4ad11590c3e6588c370c6d09765a581ee80a70b240128052847b00c412e8238841728bc52185e5043d07b610581ec80cf108403382c8847708f446d823a855f333c1678cd08543309461b83fd0e32313213bc6430c821adc3a9427387e20fea130c6130c2a056a0e8c3010469038643386a881770bbc15786bc81332cb43408b2e807706cc01d81b4804f009c45688b707ae16841ea88670d66131c35180bb09f620bc27a84f706ba126c18c85f50132039c130812d0baa052439a85910a620d5438e80e10b7a18f2094c6b30a1213140af40998752026205dc027115a1a8c35988b707ae04a42fa80bb07520c2434a8943105e19bc228849b0b42219c35986a30d061b2c363816d0cfe1c7427483190b7e1bac139411d84f60a82073c1531246015205dc027115a1acc43384c7023a18fc01388ad0b420ea40e8830f01761fcc1d4882f04e602642e58518817722b443384c70a1202ec07341d1804e22b435185f5061e0d6208ec027115a1a8c09485f510ce16841d783a9076207443f9811d0b2e22da08ec027115a1a8c3128323025217d436a8319098e16841d4882f04e6026428c82770d2a164417d811d0a65074645680bb03a2039a191c3b1075e0ea429a88b6861f219c2638027115a1a8c2d083a90fee02ec0e8809901ce146424285f4861b165409b859085db216c42842cb97e213fc5f942c78912151422842778a32122c2e2852d0a5617b2073c4c7013218ec281815f01ce1a5204cc2770602026411a427588060d820f4c57f03d1096645685a1103210ca0e4c36906ca1074393418f81221c92094c0750b3d04062b98682817722b42fb8489065100be371841a804f0ebc1d483b1105e009c01782870ea21d3c0ec82e705d600d42cb88b6806b1f040cd849b0d8e0a8c1a484cd06321672017c3b1004e185c01a88b510c6329c1d783a902520b1c5a181c902022f745818593078e131c1ff8473156a06840428741161e11d40e7802f004e1c94094402f9a1e21442bc85af18b222dc65e8c2f07ae0f2c1e98437062a183c1918ac7055e09440a28c1902920c343718bc9074a09d417f8697034a28bc15c82df040a310c36083210e7e2c2c38b8b4f040e179c5f4847f055a129423784b3031e1adc15a81b7162e19d45a581ef01760fb41f583db057a2b6c56e80a106ba015c0b7802f01460b2c1cf418f831e1054325865109260962163c8970e4a118a094c3b1004e185c01a88b510c60ebc1d4882f02020f1c2638129098e05b445a8457116e0f5c363849b028a0a2418c84cd0b2217542ce41298c0e21442bc8895112621e445b83d70d8e126c38e85e90cc61944144835b031e1edc05f86b70d62230c305812884eb0c3c17c82ee84a301541578532841b131c0c940a9898e21c405441af823e1642089c52904ea0ad436486b708ae126c089832682a70c2417641458b5a15fc349410f8f820c541b940b58932067202ac30905dd009e05a82e90c2e13ec01a88b507520ec443182870122043c1e3828308c615e402a87f3090e22dc20f8165093605140d1802702521b1c2d3820d02a61c720a2c49b02ca13ec1d783b10d8e083412c81450bbd054e0ad84eb014505162c080bf087d043e1d783a90762165c45b40c58d6e02e205acb0308e600d445a8617078e2ad40d080850e822c3c23a8871098e13ec65383af07520ec441785e5083222dc65e83d517ba126c0448091012602545178a430c06085c360873f16161c5c23d810f035e068c5a18b4f040e088405a867302e902d658b86750d8e0ffc26f85070b4e0f6c5a583eb185e07bc1f684d10d4a17e45e981eb02ca009c5f483b51a1e02d4317812908fe1ce462c809b0dca128c2ec80f1018a12942f4871d08de18140b3860b000a12cc05d8c1904a205142638871075e0ea42a481530cfe1944375833882a7063c35a827f0672214417d8801090e17d20a2c51b0e2a0512087c4fb0c2e106404a80930122022445b83d5093600d445a8871098e0ebc1d8882f021e1b1c35280b50dca03142f48581087e02fc08b87f7029505163e082c6818b20143fc841b02a6051205ac49b0b4e0ea41d8882f064a0dcc0af853f0f82134c17a8309016a1a3405f80c4828b0514398410f90e2131c2b8811306b61adc3558569021d10661d783a90762165c45b44058ac605741cbcc4305b631121b9c5990b450dae04d85a281772f745e983b517ca1ce43238c2701750d9e6218c450ac6194c078426b897a0a82122c6e3060d045e05f88b510c61b941b98723028a1cd2062c7f903ca)) (q (ReplayFast.packedGroup 6 0x1864263816d085200741e883e10b8e04f409a82d5036e14040e180490616144446088b5074621c43418193024e056c1e2802e80930a0c17b80670d2d0076141817d094205fc27a84d103d6162c24e802d02c2039c21486c70586028445a83c305ca08e400e804f02ba009403683150091018e02f8ab503420214238874116062c3c23a8b43039e0ffc58b8b2516762d3c10382211792179c45688b7006e2f745f4847f050632f42148c2f105e338c2068c590836290c30186c10e7e2c2c33a8b21169618440f7873917a2128c5f280d107a223f41f080eb038e07ec517852b0a320f6c3a28c29187612ac2308639047e018c1098377199e12cc08380eb0506106c30b8867098e0dcc27d8093012a126400f80b10e6a02fc08b80b9116a0d6c35b86b50b2619f428781bb064a0dfc24887430d9214e43df854c820f06e417583bb027e0c2c0e1840f1182329c2088c190551034614188ad116e00dc02f841b10ce131c0b6882f020e084c1c2812f09361b1c30b84c706e613ec24c80f3016210fc2d38735017e045c088835b01a2193c2f5412f85d61f0401a870d0b21041e45688b7006e126c3638ac717ba2f245a18b03050610a402f841b0c061b0439f8b0b0cea2d2c0f78bd117ca2ad40d0808508e21d045878475039e0ffc58b8b2516762d3c10382210bce2fa423f8b210c221ce42518c5910ce10342638cbd185e20bc67182c3052a30646138c3b0956041c24d86c70586185c26384fb0932169c04e80d109b20afc25b810f022213f2083c1b905d601bc185827b0b6a0e2402c81b5007614ac65481c305720f6c23784b305510286263816d10e20282031c0eb038e10a4141840d05aa018c08380eb08520a0c30b8867098e0dcc27d8093012a1264059801f016202fc08b80b9116a0d6c35b85930a1e06ec00186c9021e014a083c2eb07760c2c35340d18d8e069c0e8409d828e1e9c39a812f07ed017e45b88ad006e32f419688b510e20d0c1a2858f06fa0a0c21488ad098e05b402f817f03d61a1c0b080e70b161274050405f8bca131c19688b510e20d0c1a2858f194e0db4667837d156a068404284710e822c0c58784751686073c1ff8b17164a2cec5a7820704422f242f38bdd17d211fc1418429185e22b467181b900de04fc02f8a430c060164360832107a2056407583bb038e1cfc15e81fb0d6e070c585833907b20f6c5178b4b0c22079c0f7873917a6141c1f284a30e8a30a461d84ab08c2086c259861708023164175819705520c2c3408c19013a2302050c6c703220b0c371855f060d027604e825a80bf0c5405082be80b3126c45681b900de1b240b6882f05d61f041518035099a1c3427584b709ce16d40da803b0d6e077408381df02be087406883e90bd6016402f864f0cb609da161c45305920b0c3e08288806f131c18884290506084401285b7006e0c441cd403789a200dc36384c7050610a41088311057e136401285b710e219c417582f506e60c0c35e817d01e602cc0a482db0f5a05740d38648806f22d418783c305ca08f4121815d006e08ec16d841d0d790236207808c85bb2f245e88be508fa11bc6678cd10aca0e9c16e4467958e04fc2ad40c582ee0acc0e583730376031421f4369817e10e2187c46705f612fc0f5408d811a22d216ecc2f06ce0b746288bfb0c721d143358c23061e1d1a1b1c125024e14a2046c36911ee0d8a014c08d0051032e07480ca8abf24943b840e1912e0382298c5770d6e190a296c6b70d9d0c6e142828105d205d434381b4849f04442f541798622093c31a86c505d608f406b82c9004a1c2427d86bd02f20c6a295ca2f156a22b452185e5042d05e62a28178848f03cc07b82470d0d06b63a281ad02f504ce1118cc680670224019855b026615d2131c5230b0e1d145f88bf30a0e1cf413183ed02e210841f545298d6e1a0a1afc365125a0d7a293c55905b9146655a88ad0a0e0fb41f583db0bca085a284cbf117e61b843a44247848e07b2283cbc90be50706248851a818722b40e080c288bb1d1422e864683f702240fd423398b208ca281cbe5090901ee2bf807a85b3310c62282d905be2302061c8ad0066030a27ec57d0bd504fe09f8ac687370d141a1858f05550dd61bb83750736014a191c8ad07860c8a27ac0f701e60754268868689c331446118639186e08fc31b824084f7126c3e086c704f60a8c26684e6898b2d3c103443d819e163a1f7c65d0cd221421cfc31501220754175436197922ad40d0808508e211dc0e781a517a22fac23f8c5906da333c65e839f04be092c1b0427b8e1a1c3c24d827b069209ac18c4373812a075425042bb81ee03cc24441d186e60c9415d405d80660742025cae50e7d01264178095049200b421e8239003a012402e804b07de0fa225ec2eb095b0c4401a44a189a2163a24cc70d0e1e134413d858f04d6059418c448b81e6033a244c1d50c390b8603582e10581121e04a82488517001456e4073851601ca242cbfb0e890e6612583988847310c622840505be0b640b442a997ba2f2461783eb07da191c3a28c2308c230dc31c866b198e336c1ee829b052e157c1548423077e335c6628cb102f6313410582a088fb2fa423f82ad179230bc5e884a117ca310c62285870f5a2fc45f4847f055a2f246178bd109422f942b186f70b0d0ca661782dd06ce) (ReplayFast.packedGroup 6 0x30bc6718ca700be1204156806710ce185c024826d0b2622b4263882f049608ec0a28303060214cc0a486e300da0f1402b8075023901b631a870900b1019e5ee8be917fe1ce46138c3b09560b740f78b4b0cea2c2c39f86c10c0608140488a2f06020bba032c8b519520a741e1805d05ca28bc10286c10e7e2c2c33a8b4b03de2f4403283c304da3064617823d080a08ca032cbdd18b211f2031cc5117ca18e45fd823f035a090202ec8ad0786017202cc32506ba147a02bc19b0632202a024c4c7160622dc5a1801d07fe2ad40d080850e822c3c58b8b2516762d3c1038bc908e211d40e7822110ce185c428887d10f232f437e8d0f115a338c02484c7160622dc5a1801d00560ffc55a81a1010a1d045878b17164a2cec5a782071792179c2388475039e0884433861710a221f443c86fd1a1e30bc4568ce308f2164c4498c590836180c360873f161619d45a581ef17a20ed45f5873908fe128c0318ca700b20f0c188867107ea035c175830301260dcc27d84f5016e015a02ccbdd00be2f945fd8745185230ec25584610c7208fc02c4063956a068404284710e822c0c58784751686073c1ff8b17164a2cec5a7820704422f242f3841b0c061b0439f8b0b0cea2d2c0f78bd117d611fc1da8739094609ac62c84c7197a30bc671805f009e2f745f2835917f6333c6688745074e30a41b38c3b094e1184237863900b1012645a8ca9053a0f0c62c841b0c061b0439f8b0b02f22f741ac8bf117e61b8402f873d00910166120817b05420fec1f883ed07d60f6c29b852a809f20bc10883e3062219c415f803705d61364363831909f61ca40e840498d6a105201ac4d3006900ee3018205010628ba015c01d0c2e219c427889310a221f443c8cbd1a1e22dc671804904da3064140828512462d0c1ff8ab5034202143a08b03161e2c5c5928b3b169e081c5e485e70c2e31641b68ccf08e211d40e7822110ce30bc45684c7009e0a0445682850d0e09b460c8b4307fe2ad40d080850e822c0c5878b17164a2cec5a782071792179c1b68ccf08e211d40e78221079e0f7c0318ca70496094c11d82e906021af42c58a2f03aa081401586c100761cfc34b8b0b05be19d46218432809f2f7402f8be9093e2ffc1568739184e30ec255804f098e22b43438bc90c2e316455a81a1010a11c43a08b03161e11d40e783ff164a2cec5a7820704420cc41e184e50b1e01740168251145e0814360873f16160d64654834d0faa0192027c8b5194e164c16e832903de005c00c8b4b0aae19d4585873f0d822b94301820515a202442338a2e80932d0c1ff8ab5034202143a08b03161e2c5c5928b3b169e081c5e485e7003a185c433884f18b2224c45b836d199e11c423a81cf0442214443e8879197a343c61788ad105e338c20d86030d821cfc5858675169607bc5e883b517d61ce423f84a300922f745f28059009e03ac02f86030d821cfc5858bc9156a068404284710e822c3c23a81cf164a2cec5a78207044232f4617835917f6329c6548745069a30a40618c3b0a5612ac23083db0c720fac11f83d50481013e0158bdd17ca2ad40d0808508e21d045818b0f08ea073c1ff8b2516762d3c10382211792179c5f5847f0946106c3018c59115a338c563832104c6329c654832f0b1e013c175405997922d0c581801d0836180c360873f161619d45a581ef17a2338c45b8d0f162e0ffc55a81a1010a1d045878b2516762d3c10385e700922f742388475039e08845f5847f076a1ce42518a4318b20db46678cbd185e22b402c815901d607ec51785e50a321d1461485231876329c2558461065e0cc431c858f047e09040dc817b027e089c150405997922d0c581801d10ce106c30186c10e7e2c2c33a8b4b03de2f4467188b71a1e2c5c1ff8ab5034202143a08b0f164a2cec5a782070bce01245ee8be508e211d40e7822117d611fc1da8739094631641b68ccf197a30bc4568ac70642098c6538ca9065e0cc42c784c700b10196296812280c71a1c19883c309ca163c124405f898e2fc45f986e109fe1cf43588414809f126c3638037098e09ac1518319006a133433184b709d6093a024c41b07c60c4456382eb07ea024c04a84e5194e0d8200ec01d116e017c45684c7009223f407580c50c2d0126456801d02ee1c14141805f116e219c2638049105e126c027821300ca22b43828093094213d431980cf0932045c363806280cb06e417586c90f820a242c8872d0e1e1c3437480e70daa051c06e83550b6a16b41ae8112809f20bc45688b708520a0c00e817700be10ac43384c700921c1424d84c702da00dc363831905860a5404e806305d61f0402782a280c7185c26384fb0126128427a8633019e02fc45a835b0b26195c0e84049850610ac0bb842904220f3c1ef83110b6e0094039806509a2091c3aa80490d2e02cc121823a80bf00740bb88ad116e0d141a1858f0372072c38281c500de1b2419688b510e20a0c214882f098e012417587c10546013e24d816d006e133432e86570cca19a418c84e70b6a14c2024c58f079e0c442db828d01ce102c17b40378d8e01ea017c6c70545007602f88ad116e00dc141882f098e05b4031817d02fe128427a84d108ae07ac2c5849d003a084c395870d08360bac01a8140803b22dc141817d094205fc45684f509a207ac2c5802d02c2)))) (q (q (q (ReplayFast.packedGroup 6 0xbac185840f081a07ac016858b026a058a0f3c0950b1e07ac05841c783be068c45b829100ae070e1f083d1115a03ac0e385c705d60c2c0e141df834606420eec6b70829070e45a83c3065a103c01e82ff0386111a0e3c8ad116a0f0c19688fd01d6071c25041cf87fe1c2a0d1c1a30e9e1d440cd41a38d36185c4338579003905be10f83ff0e1500ce45680eb0065059e1e6804a82c713cc0938550824713ec0e84057916e059c02b87510e9e13b44178027112e00dc19b40f18d3217d202bc05702ce009c41780370ea21d3c423819b05a1015e0b3882f0246015c4978bc919c6329c3a582871a1e2d0c55a81a1158e2b4458b808502c6106c044852b145e1c0c0688b110dba2c34592825d07f213142f383ff06c1015e5e48123194e22d40b3874b185e31643a782870ea2343c5a1882f156a06845638ad1162e021400588ad0836290c36380ab064203445888b2508ea170c08884c50bce009c0cd80f119c6022427d84a10a56059465e86dd0bea097424a8bd10212169c1da8beb08fe03b40b7819b0632015c36883c50c6905be5ee83190a122f940ce858709061762091c1670e9e0a1c3a8882f02460cbc198858f01e1048e09181670e961d3c1438751105e22b41e1841b095a0bac04984a109ea02dc1b2837906ea02c40d1862e8247059c4178123065e0cc42c781628247059c3a782870ea220bc0cd88ad017a0f041e1841b00a21b1c1ae84950ade160425682eb0126128434380b70162068c09183190d75058e3a8874f050e03c620d84bc800b2f942428c2f07fe2c5c55a81a1010a2c0c5878b25167613142f38be917fe037461d8461001611dc088849f01da12a431c823f048205ec04d83fb07e2051415e80050aba3064078816282cf059c0b7804902d905be34d8167804e00720a2cb170289001613688ad057a14ac56d8add062a0b4c0b3816f000a1b1c10484370a15071e45a80b704ea1b620e2c681018506ee30485ea8323009c0c84073810e01ca0d6c0f90d7d06ae2fc8be880570f640154107820e08020d3c67504b906962fe85ff118502a630d86ab01510666055832083272ffc06b4191803a06440b6413d89a207ac0b0858b02b604f42aa820c8323024439241439966331466e83dd0536041c0a18200827f1c3418c8721027d05e607585dc82c72fa45ff80ed094a058a0b6c49b0d8e11620b1cbe501ae121461d84e0828b2c0c1ff83a882870ff41df8cd719b20a74653845e807b00f445a414185162b6a09fc57f0add04be667865519a101fe56d80a315b9007e18882aa802305f4008801e80ef01fc3158076825311ec110411d839e0882089c47b034904460e781a4820f0a5c10a40ed8e72128a06ec7391851035e39c8c26810b02143a040d195ce1cfa062c1490251030e0cc827680f301d403c407d80fa1132060c32b01de0ee42cb407b8d6a01ea05ec6130289028625d816c813b09bc0fa409b85421782014c0f7005102361af88b4810703b4397407b8f6209a2039c09b018101be13c81d680db133c2224067857a0f62032c1770e09018e360873e80bf2ff43a2401d803a225c00e882f0b62201c387870d0a420e3a024c283083500f6288808c80570ffc59b401d916e0074015803d116a014426388670092242c0b981750b1e14040314049916e22b4015803d116a014441780490e0a017c03285b501e603dc2c781d505d609ea032c8ad005622dc00e803d116a01442638867019e163c15a86b700c7185c42886590c85017e075843d011d013e13682fb05e501261888211086a0f0c02882bb019e121c244403d803a22b445b802b098e219c41783ef0c2e181c428859310f2198432c835b032e15ac35b803d086a084412580490476024404a84fb0636058c027403d80be024427d81d102c61b9418c84eb02b6125c29f86eb0a261cec01e405f856a03cc07b81d5073e00bc175405d82861cd2024c311056a12c415d402b960622dc5a1801d00560ffc55a81a1010a1d045878b17164a2cec5a782071792179c2388475039e088465e8d0f115a338c024826d1832019445688b716062d0c00e802b00920a1427a826d1832131c1ff8ab5034202143a08b0f162e2c9459d8b4f040e2f242f3847108ea073c11088670c2e214443e88790dfa343c617882f19c611e42c9889318b2019c02f8481055a017445683c30c2e219c2c9826d098e092c1cc863504761c240a283030a660524371805880bb2f745f48bff0e72309c61d84ab00da024402e8a2f040a01bc36081d30e7e155458581970cea1a045a580c703de0d9c5e8806280df2ad40d0808508e21d045878475039e0ffc58b8b2516762d3c10382211792179c24082ad17d22ffc39c8c27187612ac10286c10e7e2c2c33a8b4b03de2f445f28bfb0e8a308c2308c370c7208fc120817b189a310c18b80f10b1a0a9c0d584930d8e17aa036cab5034202142388741161e11d40e783ff162e2c9459d8b4f040e08842f38481055a2fa45ff8739184e30ec25588ad0c061b0439f8b0b0cea2d2c0f78bd117ca2fec3a28c2308c230dc31c823f048205ec62682a118860c5c1b382a705aa02f456380c30415019e00e8c5908f2224c45b8b03168601241368c1912460ffc55a81a1010a1d045878b17164a2cec5a782071792179c2388475039e0884433861710a221f443c8cbd1a1e) (ReplayFast.packedGroup 6 0x4c09240798d0e033a036c26103d101962cd80a480c709c410d401981d2006202dc7510485014e23a8235023900ce3878032807702ac0de4033892e01e2018cb1707fe034a015c67d00d90016423884b000a1d3c3a881b10d8613e2002c74b031e016c671824d00ca03ac002816504a2212c617896b050e131c45b84290056025c04980950b1e132c028820f06e6153c45a81ff0ad608342d5822708961adc1e283a70fd600c40298325059e1f040e0402b956a0684042803b00c62c440c787110a562c3438b800b08ea2d0c2628129005609742fc8221197a22dc26380eb18b20acc2e3801f05d60894037814517ba0c2c18982ff18322f4c15c82ad043a0ed406e8c23187630dc25584610c7208fc2598033046208ac1178bc917e20d8c1f8815108460fec626845b02f602c2019c8b7098e03ac0b2808d0d6e01d42aa817f081200cc016858b026204ec1b184f3025602b41e48368816308a41118142811b083431f88b5017e0f0c288808c80b7093400280651096016c1de81e7116d016e0b283470b1e016a032c0050ea21d3c24d819b10560d2202dc0f90666102445a8075041900163a78847000a1d4418c8684803303340584005803217d4128824d1086212c423896b0ea21d3c14388b701f21b1c0f9818f092e0cf407c835d0b4e01941dc80c107660c642ce84c70a0a20bc002819b00b61f040ce81ff02ae045c184815f03221bfa032c35d092e0cf407c88b5077a0ecc0f383190b3a20bc2b787bf0f6e06740cd805b0de2090417c82ff024e204c40b860502d6230c0c68232803317d412688431096211c4b587510e9e0a1c12d80f90032113c45b806507720392032c177085a091c19e8497035a0d7407c8065116a0ef40fa83b310560c640cd805b0c521bc401381571026205c0ff8299098e16ac12b83030a2a0bd40ce823703f612dc06d874884b7211c3a8874f06321a1212bc4c706a60644192815f0a3a1ac4213419186ae0642072c177085a091c19e80f901ca104c1d983d307961cda093c335024e1adc129c4c70c99094635187510e9e17d40b08370849f0f1c45a424d849a1a8c456424d8ea21d3c2fa816106e222b20e7c2b7039d08765ee8be50491076e0ed831f0439092e1a7830905e9082e141820a8493117424241e982b6159c0f44247867a103202fc48500be1c6c1f841f787be07da06cc0d9057d090e316826a833b1f0417a41578906067202bc5810d42015a067c175019e055a109c5470d62084a120c57f12aa1492053c6d712aa1a42052c57f04ad01ae03582d7014a0b040538425118108f6459802703fe0c1a11dc31505020baa11cc87905d9038e563842f01c508d609e84c48237046c1a8423387960f4c4604031806222b2113c3051169088623f84810e362fa210fc205064107c624d86c709de139a071cad10095036e06d80e30549050e663814282ab17b432f85ee81a72c9459d40a181a60282043c82b0d390206040808706d504960f88032806300c40aa812480db130c036421d87ce07da10dc4170415085e1db8534842b0edc01383b280db150c3ca806c8427131c25741f3867a07d206cc211116d032606c85390192057a0f4c50d03d107b60f981ec841710a41264209878e1d3c3a886d50c4205841b8420783d61032100c8710cfe1e943f38448809f0c5402741fb90ce131c32141f5877a14d20f7c271109d030e3a780c2833b12340ce41e781de165a0efc5d7042e22b20e3c30305e906d635e81ff046901d635b86ab0369016e03a805a80670754019413f8e3e04fa0dcc61f0371046608c88b4800b20bc002401982ee1d5200bc019002e04d20e1c5a106f506e644b838e8353041419f8596834721942c9414b916a15cc432814a823315cc4328438822b046408a81a8832f313c0bd4191829a1cc20b3c8b507721bd445a413d96162c9c2e141018d66040209cc4fb05d500961888211004904d62ab88ad085d045e17d853c81eb07340ba81b881e30ef42dc40d581ea0ef41d940c390c6213a05cc293109d02be08283b2815b0e8c1d088c080b322dc65e829d0b09015e45b842901a900ae5818b0b005500ce2688156803b19f41c04009840a059a002c00500ae007414888b707ae002430b80590e1e070c0784005803a31645a18ab5160622b402b815900760f340258b0b0cea097445b83e317ba0f5c67180091a1e1a6c30b8867050e106c0198bc917a21c4451787030b2603c424d86c7000a13dc2d385088067015c1eb869b083630bc43386171a1e31645a183ff162e2ad40d0808516062c3c5928b3b098a22b40ac803b079a012c585867504ba17e4005847702520f8c5ee8be908fe338c07588b519520a741e18139006614ac263814501862f4c33e867b076a2f9428480ed197a161a00ec8b700ae0f5c00e869b03210166423880680232ffc0764009915a068c0ef8057026a22dc148841b0a5e22d41f183d710961d443a78843108e002445a88710b26131c04a809309f6132c250816500220c640ad80bf0172045c40780ad015e0d6c358832500b219fc28d87af0f7e188a004c2eb0f82002420480eb0279002626381b907761b2435b8009041a065c18c815b06ba19fc33c880f015e146c2a48622826b071c45b81a303be015c2148871065a0a441f083d111fa22b407583c300a2212c26381e70b8e)) (q (ReplayFast.packedGroup 6 0x185c05086c501fe20ac24d826d05f6225444986c7033e1bbc047819d006a00bc428851b09d621e433185490036046207fc70d006a067a065c80110061bbc0ce81f0814322cc432861702061374033808e802f17945218a2f162e069c5e880ff17ca05bc24280170a4d023e36282fb033e067401a8121035d019e5a185e5148622cc1588c1b185e32f445b8a2f012e010c0428067116a32a414e8c5900962c0c6718b0b027a014c262818b02c60ab425281450a8203bc0d3808f115a2acc08e4067916e22cc0d680a1115a045467182b1185e306c5a18a2f012e17945218043010a2ad40348717098a002c0948163055a12940ca82fb18b22f7465e83ff00ce03bc0bd8015058a03fc385812d194e0144581819901962c5a096cc2f18b222cc1588c1b168628bc04b85e51486010c04280a1115a2ad40348717098a002c0948163055a129445b811519c632f40ca806701de05ec3638145199e33442b287eb0231032e065858f0449046613682fb033e1bbc08740679686019a08ac18f02590286415849b0d8e22cc45b85a100ee206413682fb014209b417d83d7070604b402584fb01260cfc0ce81190296035408a832681430dec18c819d014106b636288b2835304b41c1858e831f0ef40d4408d97ba02320c5c8b30562306c45b829d168630bc65e8c590096014417d826d02c6338c15684a5028a05ec077869f034d020e041839e82ef0bd41758895112630bc65e88b705f20bfc18482b9042605dc0c0415183ca046c1ae82c6818f05440e280c6822f012c127406780ce045a0c4c595027104ce260860c802b18e411f8015031e04ca0c3c6c7099a027c151813880d328bc052870300d105ee61782b10a8103660c3818501b1050e5178a430bca02b2099c639047e04cc0a14159862216ea04eca2f0bca0262047c48b01d6023c04e858e81c706240c582be80cf0564033409981c610bc04c8ab502f5019e5818066831f063c65341a18b7e17c20b2cbd301fe0592022c0eb008a02542c5419f85f60eba0c8c2c702bd02be19580af02160c4427882eb03da163a0bbc1770a8103b651780ec829f107c0a7416582ca049a09dc093012a067a035c421070e01aa093cc2f01ba04c40a24015996204ec0c88127020e176c00a419f80a201e202cc8b519520a7402c406b945e01aa040c26d0101066621083870159065e3e084d4806b20ac01a802e832332f425a410d84da04320c7c29d116d063631b81970ac60ec422d418198b205120bfc4930375011e04b804681632f240bf408d8356023202cccb119b6016405883f3002a041a0bfcbd10a0605f65e880db01ba05120bdc0ab0df505de16c8181067505ae67183dc82cb1a3c01f408d8d1e0042021c08d0ba6010a0a1c4b50285058e5e480c0829f15040a2c46f0c7212cc07e8143824e336c08383dd002904ee1118cc8826330ec254412b9876314a005c00b08e9049e68784b88163343c23640159a1e11aa009c015002502be1958216815702c405280aa80970cac1eb80ae8087010c025412582de0ec2065c1730662032a00cc17d003102be1db80ae823b10bc08e40dd985e118401f8c3a81b730bc25484a518760ac460c80d6807f036c01f80dc823b0654071410d862a0bc2082c283050e118a081c27d03dd03fe5e98be5049103ee328857a81df2f2406b404d809a05ea072c0ef00c1038e033811680bf017c61140e18b1e089206bcbd1008103461f2805e819b1ebc3664041819e0102040c2fb099101f60a483a502bd00ee563803b075a00e2031c4d903a1000600081fd1166001414181fd1166219c30b81ff098e078c20d809b02a601f427d86c7033a1bb426a80810a26099a00dc1a50bd5000645b801b116609e400081d70b1e05f4031401b916e0cf4066841704f2000410a81d704f2006c19e8429040d033600283b7116e0cf4000821501f60344066810d021603e42c7828f115a20ac0a9853301ae107410540d78dbe029c30b84c70d661052068c215000205fc08640cd820a165a04dc30905f60c1a045c417040d01ae2f280ac80d3290c22a803880c30ef41d9404d985e026a008c011007e0392023c0a501c62ad201dcac7007501060c980d7007f1c6c5f2403988a20e1c0554023916e0a141408047063a08441f1809101fe008c06681d504aa08941168040804703440e98281050a03fc13688b3011622d4143886301c218641c683e30422011c0a78023007210ea011c3e305020a1406880ff008e074c0a7826d11660a0c04588b510c602441438851036e00fc0ed83e30422011c18e8255044a008c0308069009a0574035887e81c30a0414280ff0122074c0d9408b81c2022c0cf40e185020a1406880ff0122074c13688b3050e06cc30c88670719022e1f18211008e0c74045825481a309b44598283050e0382045c0cd0502022c0ea8103045a0892052c0a500960344369821e822f1bec1ff4101915a0f0c0b140ed948617941d640e9898e21c4080408d811a012c06886d3033100ee01d8ad101a2038c55a8198801322b4559842f0011014e2398052808700ec02140d79802035a06ecc0101b9039660080ec81b72ffc06e40d38bf20882067c5f917d503062f38220810b0214588400b810a002a058c1df07b102b60ef83da8157077c58640a5840a0f3204bc2050379023605583cc8027) (ReplayFast.packedGroup 6 0x131c10486b30ae6070c12c843106de1c3402780e706961b540f040158036005c00a8863112e138c387870d01721c3c05485f4802b001c00b8091007e0e4c18a838b1792006c0118bdd05d60a0414286870c2e08e44318851183222544498b4301d22ad40218a2f014a2c0c58581a300ce025c042800b02220ffc00d84c7002e31644318ce3185e32f445b8b17006213140608701055a064c0d3813117a22f942428c2301ba30dc00a804d0c6e01146218c450ac60e5c1b3870b0f5a1e9c0b8812f0842051410f8ca700b22b1a021c1cd0cb203d428081fa804702441c98863062a0bac30b88510716008c07385330dc6131c415849b0d8e016c09f856f0336202c32887cf06b500fe00b801b08f21d443a7819b017a0cda003c1b9000d009e0218046803b20ac2d0807706320dea003c01b002e016c3638b431486218c6718cbd116e28bc04b84c70c2e02f40038bdd10560c640e188ad156a02940348703010a1c5c00584c50252058c00e8893112a00fc58184df013a023403582870e9e20fc2fa802706ba066c0ab8ca7013e202c09d815f10260bac10086eb032d009e0d580bd00b60c6462c86c70e9e17d41ae819b02ae027c013406b817a016c18c861710c621443348659005e07ec35b808f00f500fe00b801b00b6185c00380bd0632007444a8893145e025c41581c3156a029404280690e2e002c5a184c50252058c3818bdd07fe131c62c86c71486218c6718c2f197a2c5c0d381ab011a2c0c26f806b0e162f4c10e80dd007e04c400a804d008a08e443c874f0bea142c100835d033601c2047c6b7086a072c2aa8179012602540b981850c6101ee24d882b00b61b1c4318851047219a43338289010e15bc2f587b70b6a13ac0d28123056901c60ab815e808b218c30b84c709be019c5e48272804f14242ec80b0803b030c34240078c2e006c2638863116e1b1407488ad00f6001c653813b01ce0b9c29988510faa19643204007968628bc04b801b0d8e03a455a80a5010a22b40348717098a290c381807b1606027430b8bc90d8a3064005811301820ab406d80d710c6131c26f8045116e10d400d801704220c4401380bd18b21b1c6718c2f197a0a1c2fa813905ea0afc071849505f20bfc26c818303ee14fc0bb85450a9601c40df800702d20072022c8510cd2199c32c81fb06b61adc05f8099062201140bc808f01b10266415849b010e16d435b82b50d1213ec0bf853b0a2601f2047c28102e9020609d805100760ad203dc01b002e1b1460c8617116e2f24517809701d22ad40528085001622b4034871702262d0c26280c1055a1c0c12f83ff098e31642f28a4310c6338c6178cbd162e069c5e880db019e2c0c26f806b0e160f942428c2301ba30dc00a8637009a310c622856306ce1eb40a0812f043205f45638ca701d601661e180c680771a1c07b80f301260562013c0bd0c2e016c363886308c60414373839d018617d409c82bf0336125426c86b90a7e1524203880d00f6208c13f401d855e053a00bc0170102006c45b809101ce076418a84c710ce078c0a4844105d613c401d83150122076417584f1050a08ec433861710a221f42bc84c7105611e43f98893004e0cac1a083ab0d5a016430b801c80b322b4041802d09360d8c0aa80a30c1618142134027804e185c06a8215003a22b201dc8b50656085200ec1170c2e219c3598573014e007408d857a802f023c45a88b70036012c41580cb011e22d445b832b003603e410a81f9019231640408c19145e025c0258047010a1794521803b0e2e002c0dc8b43098a04a40b182ad076e20ac5ee8ac710ce185c36380371792005c363861710ce168401985f50142214200bcab5002e016402d83190d8e126c143874f0bea061c1ae819b02ae026202cc8510af2199c04340178e0222dc04788b5053a32a42f28a430102306400d8c2f197a28bc58b81a717a2036c23784b3002e308c06e8c370c7203f402c8637009a310c62285630f5a04d409240cb915a126c2d080df0066219c30b86c7006e099427485f5109e2144331889305121edc13f40c9815e22da047c08f0036020445b80e9115a02f402d83190d8e185c415849b10ce131c06580f9077a02f402d83190d8e185c415849b098e0a1c3a785f5030e066c1ae815701320cfc07382eb0f8212dc0d1859106ae0322065c8510af2028419f80e70a661b8c1e0835d02ae068c03e40a181f20ef430b859707661a7401386630ca2078c07384fb0a76144c0fd409990ce131c2cb83b3006a042401382f502be07fc18483570496053439a408f8102006c45b805b0c2e219c05e80af01320d0419f80e705ce023c0ac409981e222b435985731032078400e8150811f14cc0b086e30781020604088b7011e22d419581fd003606a40858214811f006c363805b0c2e02f436282fb04da075c17a819d030e126c415831909f6165417e872b026e1d340af401b9166006c17d810c80cf142416586b10265006e0dc801b0c2e22cc1588c2f183628bc04b8067008e021452185e500761c5c0058b43098a04a40478163055a129445b88b5053a32a456380ed197a026441580370d8e22cc13682fb093622d40fe832b0196067414484d3099a0c6427385910b3a168408f88ad09b6059c0d4409999c606042a080ef16060262047c6c51165006e03388b310ca))) (q (q (ReplayFast.packedGroup 5 0x13ec1ae80e7005100fe00384fb003d00e637287a707ed00ce66d816a8063338c20c402f99c611a2009c2ad0261003e0078012805b13140298162805322cc43882448047131c3d880cc80432c0c5178ab5014a2c2c04e401b81f2018200bc049000d00562e585168023185c33d856c801701440704009836a110a003c009000e1a6a004c0090122013c459400982da001e0dc8015000e02440048017072622b400d8867098e185c032823910a22254449882b0b42126c363805b0632202c1c886eb001617c432886ca80170a7c3d782e28013005c00a88ad0046006a003c017002a2d0c51780970012021400588ad1792044452185e515661c0c01c8717098a0304019849b003620ac2d0842f000e219c65488b519c6185c1ff86c700b601b403283190e9e202c42880110cb2199c0d0857a802331645a188b7053a32f458b81a717a2033c008817d01a21c2c5818420802b06e400a8091062a001c30b88b7116a014400d8867098e20ac1c9838b0836214414286870062008405f80b706b60e7c041867b0c96194401680e7069605fc0804021968628bc04b801b002e001c45a88b700a2005430b886701220e4c4288031156a0294042841b050a1a1c581813d098a2c2c0298315071630641c68c5907fe0f0c263829d1952338c6178cbd005e2c5c0d380d3055a00fc45a805108360a143438091062a0e2c1c986170786219c26382110052039c05d84e503c6052417082cd004100fe5ee80ef035604c40b281810e1615042b18397026a108410f8ac7018e1194202403181220c541c583930c2e219c26386b30b4220ac36586830c9619442e085f101ce124c062402f8cb201e40fd86b706450086172800382ba008400181dc80471684433860700ca1d4419b4015802e3164517809714861794013808500161b1c5a1800707fe185c00d8867116e22d414e8ca919c632f400a8bdd00622ad40348717098a04a40b18b0301561bec04681ab02ca1c2c0568b17027600bc2da85b30b5a0ad42fa8022805f00fc30b82870e9e0bac01780350cae072c2aa81fa807f214433386590cd2021c0fd802f011d00c624d882b00b61b1c30b88670b4200cc03285f50632214440585c90b9e03ec2f84015802e2d0c0038617116e22d400d8867002a00c409d808105ce008a018c0170d8a30645178097148617940138085156a01a438b84c5001604a400383ff160602ac37d80d3055a22dc12f8c59116a0a746548ce3197a2c5c0a1870b17a6033c0208127090a2f241f240238d6e214432c81fa802b20ac02d861710ce131c2d08065063217444054007802e005445685a1000e006c43180911056) (ReplayFast.packedGroup 4 0x73c2ae855900fe051c0c486c700fa01040e3401b80be30dc095863901fa00cc01781070062335c0c68560802b20ac263861700b61acc2d086cb0d46094c19b86790cfe0c6444a88930722202c2d480230029006645b88b500a2001c0dc80eb0032163c2e38007050622dc45a80510b1e0bac1858313078622cc263832d000a002c07382ff03c600f428883950392100c03a4009802e05b40048007116e0cf44598863000a005c2148283003a1b1c00d80f10b6e084402b803f062222b401c82bf0936154c031401b9166002400e84c70c2e005c3638007050622dc19e886300b6001405e8187063200a427d80e90e9a22b4020801b05ea0c2411e40299166131c0a984570052167200ec007116e0cf41eb80e501d222b2004c0170d8e22cc4318007000a185c26380bd0012135c43f82030056007402140099166185c0038009002e1b1c4318005116e10a4108803f05060c443a685b7057e00e426c81d08087143c0af857d0ced00e601c88b2803b123c039858909f60d743e08055005100463598011032100264598017000e001402d8863003a22b414186170e9a0022020c5950b4a043a004c0bd1166131c0c38041017a0c6445984c710561b1c00486e309d6026c08782f48013066c1e0880b016a1b4424183c90012057c0a3805c8083)) (q (ReplayFast.packedGroup 3 0x20ac01a819b006e04e417a810902b60c64184807d090602d2008c8b5009622da001c0171166000c015887f09ae004c3638007098e219c30b8005050600fc188807305ea010c3c886bc8007004c00380091166131c4338617116e22d4196800508520a0c01f831100a200942db801f05ea02542c783090d7a07ac0f1814905b61eb400888ad078600ec05980b70005004e65e88b7001222d414e801711663164654816d185e306451785e51486009c04b8085000e2c0c09e81b9168600b42628015156a065401080ef002611bc2598bdd0c2e22b400c8bc90b06016c415803706322b1c141849b098e219c00281870036) (q (ReplayFast.packedGroup 2 0x600086c5000e000445b8003068a0d0c2c7806e800722dc0038429000209e417d800f000a185c05e81a30005001645a808b001a002a001c0170d8e126c003800104f20bec0ce806f05ea0a2427d810f09a60c6418640018012001c45b88b50006004400b86c71166131c433805b000a0a0c05780010936) (ReplayFast.packedGroup 0 0x418080890449))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808440400900000a08000a000000004000000088024000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808440400900000a08000a000000004000000088024000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808440400900000a08000a000000004000000088024000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 74, 77, 87, 91, 122, 157, 159, 175, 181, 183, 204, 207, 218, 226, 230, 235, 243] 0x808440400900000a08000a000000004000000088024000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
