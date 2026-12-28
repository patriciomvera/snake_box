import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc214426811) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d432845) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822f45689d)) (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744888d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235462855)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b45582b) (leaf 0x17aeee5da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1aa1d42a815) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x620bc1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842f85d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c437869) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2bc5588f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xba1642a845) (leaf 0x120810))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0xee19c31827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0xc21742a84d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b859)) (.fork (leaf 0x10a16d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1da2b45282d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1ae15c29847) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x2023c4768e9)) (.fork (leaf 0x112a23) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c460881)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8d6a236)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e62dc59833)) (.fork (leaf 0xe615c29813) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21642b819) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1da1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xb215c29817) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da394668ad)) (.fork (leaf 0x20220438841) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c234466851)) (.fork (leaf 0xe21a432849) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1aa1642a815) (leaf 0x121892))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa334628c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16626c49883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1111d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1b434865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbdd742e6)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762dc59893)) (.fork (leaf 0x1a615c2a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d42a835) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744d895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc21642b819) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744680d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def45e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433829) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1622b41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232463889)) (.fork (leaf 0x10218428821) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c434831) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xb215422815) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x10ca17) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee15c23817) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15226444809) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722a453889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x87)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbbd702de)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1aa1742a853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc33857) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b42682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1111b9)) (.fork (leaf 0x1ae1642b817) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1da3345686d)) (.fork (leaf 0x18622c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b452825) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431823) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023fc78881)) (.fork (leaf 0x117197) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x11c631460))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6d66234)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1aa1d42e855) (leaf 0xced96242))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d85d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x15a29416825)) (.fork (leaf 0x16629451883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2644a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d89b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x179eec2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3446684d)) (.fork (leaf 0xd219422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbfd782ee)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e62d459893)) (.fork (leaf 0xe615c2a853) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ea1d432855) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e89b) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea35462855)) (.fork (leaf 0xe21b435865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x1762b45588b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1722dc5a839)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234467891)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xda1ac1682b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842e821) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c436851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb1d5c2b6)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1aa1742c855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b839) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c14b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3184b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee19c2b847)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x85)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e62ec59893)) (.fork (leaf 0xea1742a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be3446784f)) (.fork (leaf 0xee1bc34867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2744681d) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc4c897)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3945686d)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e234466851)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3045e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb5d64234)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1aa1742a845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0d416825)) (.fork (leaf 0x1121a1) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19a31461845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0xd618c2582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1b23542c855)) (.fork (leaf 0x1d22c454889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x72064)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1cc2a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e62dc598a3)) (.fork (leaf 0xe615429813) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12222408809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf21642b849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2444788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17e6f55e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233464851)) (.fork (leaf 0x1d21a433849) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b232462889)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x11a804)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee2dc53837)) (.fork (leaf 0xea1642a815) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742681d) (leaf 0x128820))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625449883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1da394668c5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1922a444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5602c)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbcd722e2)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea2d452835)) (.fork (leaf 0x1aa1d42a853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c6588f)) (.fork (leaf 0xd219c23827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3d479875)) (.fork (leaf 0x16224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0xda1942682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ae17c2b853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0x106605408))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xe61ac33863) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f478881)) (.fork (leaf 0x1422644b889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb7d68236)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1aa1d42a845) (leaf 0x122814))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43a86d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c66891)) (.fork (leaf 0xd219c32829) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2744a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc568ab) (leaf 0x17a6ed5d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21d42a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e62d4598a3)) (.fork (leaf 0xae15429843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1942a835) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d432825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2d45689d)) (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d877) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021c436869) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb155b2b4)) (leaf 0x1de2fc578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xea1742c855) (leaf 0x120890))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b875) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xce18c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1541a815)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a631461883)) (.fork (leaf 0xc21742a81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17a2b44682d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee15c29817) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4768d1)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x109145) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1c61ac33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb956b236)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62ec598a3)) (.fork (leaf 0xba15429845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239471865)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1be3446788f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x19222424809)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xee17c2c857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x20220430841) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e234466891)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a452825) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1742a845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61cc3583b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xc217c2781f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1622bc558a7) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69853)) (.fork (leaf 0xf61ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722c454889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da344668c5)) (.fork (leaf 0xda1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc32835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d80a)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe615429843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e639471863)) (.fork (leaf 0xf21dc39867) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4681d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21842c857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e45b839)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc2f83f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c428831) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1aa1642a845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e42c839) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13625449883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ae15c23817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc35863) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x1766e52a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19a32c6284d)) (.fork (leaf 0xe61ac31823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x4e01c)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbc5712e0)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea2d452895)) (.fork (leaf 0x1aa15429845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c678cb)) (.fork (leaf 0xee1a433827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0xf21642a849) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17a2c45688d) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xbe15c29847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23bc678af)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1c61ac32863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc60881)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11b806)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xea15422815) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219c32849) (leaf 0x130830))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1941a825)) (.fork (leaf 0x1c629451883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c698cb)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133836))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1181df)) (.fork (leaf 0xf21d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc05792f0)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762dc598a3)) (.fork (leaf 0xae15429813) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432835) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d81d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21642b849) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744680d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1021842c851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee2e45b837)) (.fork (leaf 0xea1642a845) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a859) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xee19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631c61883)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ae15c29817) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0xf61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe619c31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba56d236)) (leaf 0x1822c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x16a2cc52835)) (.fork (leaf 0xba15429815) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c628a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x1ae1642b847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd619431843) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xea1742a815) (leaf 0xce595242))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d875) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19416825)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x79072)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6785f)) (.fork (leaf 0x1ea1d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 42 [46, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62dc59893)) (.fork (leaf 0xe615c29843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744a81d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b21642b849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac3282d) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1722dc54839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2022043f861) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a433829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb4561234)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1aa1d42c855) (leaf 0x121812))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13625c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1be35c678c7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x5702e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbd5732e4)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1aa15429815) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239462865)) (.fork (leaf 0xee19c2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xee1bc33863) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c64859)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17a2c45682d) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xae14c23817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1de33c5786f)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e478881)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8569236)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1aa15422815) (leaf 0x122894))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x1c62ac51883) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x10aa13) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744888d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa34c62855)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2b45588b) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc157b2f4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22e447d442395da1e9c5d087a4882f2314495440f8a1a2d7c287440d94b2102c5be8578881729641de4401973a1d2c0ff88d9116623f21f5c97b101e1bcc35a43e98a5e2d9429843e795e625bc4f889ce87cb25e40ff43df95e20f545b183da87ab0f7c57843cf90162bda1e1c26b0c590efe18e82ea877b13342be43bb95e2089c1c488c312650ee62848511010e14ec112438187320e021dbcaed0d061f7c3d743b3956a20c21d7caa515090eae11a82ea874f120c23f822487370804577439595822a6c52b8ad2872321fc4428b02871b2bdc5458bbd150d0e2e05082f701f50e2649e8937044d0e1e341893d12010e1626785ea8707265c4cc822687030e5c0fd437f825204ac112437d8bbe0dee208840f03f50da64988af086cb129c04b80f686c7103420581fa86c30f941f5822486933ec47e042c1858237e21a3c2c11bed0d161608df486870b046f94341858237c2137c26f1a010cfe1378cfe867b09bc67e433b84de33ea19cc26f19f109ce1398cf2866b09cc677433384e633b2198c27319d50cbe1398ce884f309e4667432d84f23332195c27919950c7e13c8cc8863709e46634313801632fa187c29d18d50c3614e8c68860b0a7463342f9853a3192178c18118890a5614a8c3485df0a5461942998532309a14fc299184909ee60b829f04f6302216ec29f180901a6573806885b7277457942d795e6271c5da89ca85ab12dc08d42d195e625bc4f889c4859b2bbc3ec8b910fad0b2657885af06ee0f5a163c7db0e9e1eb203bc07703f50b066f680011bdd0afe41e883f1082210c113894f12a62c0a14dc1fd15dd0a1608d802b02410a0e0318af084ff025c04740a3987a028c61f4279998608e4662427399ca339c0c5c76303162bba138ccd11672334a0dfcd031a0a06ce0d981bf15da1e04577426f99ea094c67b410f995e32b45998c868017002c64d8caa80170afc087829d18da0a0462f829b18960a5461d827304e209e413f828304de002c7df8fbd1795002e0058bd884df09bc5f3428385062fc213fc27f17fd09e613c8c0e84e309c460f4273850a30b2087c29d0502060414a82991902320c6378c7118d6316c62e8c4d188e30d4613810f04f609cc6038c0918062fdc0c18bf4821f305c0878c10857f0a741408181192e326464382bd18fa31ac62e8c45187a2c8461f42bd990e31bc5978c70853f0a7c5f9822b17e90a7e1398bf6853b318411d8c628503060414d8c4883030a7414f828104f609cc60c8c1b1826301c6048c0317ee06045fa429f853230a214ec295186d0a6e14d8299050a30aa14dc29518710a66610800318450a56617822f18610a161388281183909c613c8271181909e613f827917f909fe141827f17dd0a0e14182851f7a3eec5e4428580162f5a141c26f17c90a06138827b181509c613c827117f509e613f827917d909fe13f82811f763ee45e3428180162f5213fc26f17c509ee138827317f109c613c827117d509e613c827b1f723edc5e2427b80162f4a13cc26f17c109ce1388be904e609e47da8fb3178109e60058bce84e709bc5ee427184e209cc7db8fb5178509ce0058bd084e32f7c137cae717b5002e5718bcc801300245c4800a84db00245c3800a84d700245c2800a84c300245c1800a84bb00245bb800a800f00245ac800a800b0014589800684a700145888006847700145878006800700145868006800300045858002847300045848002845f00045838002845700045828002844f2ba45728afe844b2b9c5718afc83ff2b945748afa83f72b8c5738af883f3002c570800883eb002c56f800883e7002c56e800883df002c56d800883bf002c56c800883bb298c00541d791a6001a0e9c8cd000d07464658006839f232400341cd8ee6001a0cfc76d000d06763b4800683371bac00341998dbe001a0cbc6b300050656357800283271aac00141918d4a001a0c7c69f000d063634d8006830719c400141818cde000a0bec0070cda00120bcc0070cd600120bbc0070cd200120b9c0070cca00120adc0070cc600120acc0030cbe00020abc0030cba00020aac0030cb600020a9c0030cb200020a8c0030cae00020a7c0030caa00020a6c6490011052e3218008828318dc004413f8c4a002209ec5cb001104ee2e28008827317040044135898a0022099c4c3001104661c68004822f0e2c002411387120012079c3870009038e1c2800481930e0c00240c787020012062c37d0009030e1bd800481830d1c00040bf868a000205ec341000102ee19d800081730ce400040b7866a0022056c32d0011024e1958008811b067c002408b833a0012044c19b0009021e0cc8004810b065c0024083832a001203fc193000901f60c8800480f7063c0024079831a001203bc159000101d60ab800080e703240024071818e0012037c0c5000901b6061800480a70304002404f817e0012026c0bd0009011e05d8004808302dc002403b80fe001201cc07d000900de03d8004806301dc002402f80ea0012016c073000900ae0378004805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x802239c479164e11ca2f1caf70bd22d542f1443d887a2bc2065c23b01951c0e3e98aee8df71f6457745e78bce2bda2efc5df15ed1bbe2f48af68ddb001c44f46eb8faa2bba374c7d715dd1b9e3d78aec8dcb000445646e384c2299a370c92b15e119061368640869700041a546a780061a9a12ec25d14091b7e49a8af08dbb24cc57846db925e2bc236cc9cf15e51b5e4e38af28dab272457946cd84720572265c25d09951b2e12987788d8b08bc0474033845600ca101c20315dd1b0e4e68af2871f00141c741a184a606822e6c2610b9907ae0f58aec83cb07945764081800602020f0c1e115d9079e0f38aec83d307a457646b984721d0a19bc007066d1ade4e28af287b30f6457846b38f562bb2358c7a515d91abe3d68aec8d5b1e9c57646ab84da2b4a1f0c3e115e10f5e1eb8af08d532a1c57b46a595162bda351ca8315ed1a865468af68d172a2457b464d950a2bda2f0c5e115ed151e11786b48a830024326432b8a82151c580430597662402025c04b0d162bb214cc32b060a32dc0878cb91936327c645829918de0374638430599360c1234fc2350d3b0c6417641e383c62bb234dcaf313b61be416b4699873a0e7c0fd469795e627145d985be8cb32bcc2bf857d159e1962192c32500ba046a34acd3b0fc634f2349c4d903f51a3600486310c9919d611588dd0d2219d2343c9a513522c0a328c65118290c161828ca2887f10fc7bf467f887e3dea051c0a3188118de31b8c508cef1f445774673851a2cec14843ed9cda0fb473746719b1e21146c8466f8b1e16cc266857e8cdb3aec4cd8ebc8cd7363c4258d908cd32bcc4f0854b138e23840ff4667920a240c5288aed009519961d089c68cc71fa41188227000a0892330cdcb0646372232fcd9d1b1e2d5c6c8465d9cda24fc737465b81ee2cac07a46598742271232bc3770a65195627085b107b918761c4861d044d08161028aee8ca70c8c4488aef0b76018c14d448b830a224457743dd8afe2da42bb431386ba180c284430d81fe2c5c07d42f18cfa23f215ec2fb05c50a76128824f03f50a062458af684f306c4171427387ba2bc2138c22b0ce909be4b2896103fd060608f8b270249040e240847d1601037e73683fd1cdd002e138865304de09cc14a8ce304f20c34178800b03020a0414e8cbf19820af40818c6f195a30f406f4103988a31741898c6f195a040c626431398d6315c6348c7f1926326c65342f185e231e4189810f191d0c36189810f061a324c654800b1981194e0df8d0e84e3349469186531a2209c46894653852a337c19a833f065b06fc6864295865a194c1828ca9052a0c3464a4653997a0c1464d8ca2860b0a546488c8f057a0a6613d8c74852b09ec1788c7a84f70c143298655052a0a64328827a8cab028c62146538c6e314a328cc1100ca304a327cddb000e3772325ce27000a38a2324caf31c6a0e8471b46479dd612ec77446459e9616447a646439f4209b47d1430f9f5200247d5430d85e231fc18786370502316a178c30d0c86028c17846438c6e315a31fce1306f2384231ec4cd077118ee57785b10c720e9c0bf820b040918e6577820f00ae0e6a15dcd8f0576364231bcc4d016a313a100c099011d07f657781fd00f60802316c6850c57278421d462989ae0d54289462793c21a1446f88fc8c4b0dc41ce834a8c4719fc3d7461d9172241230dc841107e0e2230ac6c3103d154e79785531e61182657b8a83176e2a2a2f2c5e515ed17de57681b10b2e07922f7c7a915d9177602f83d68bb3259c57945d596460a3a2e9c2a102d60a42152c37f044a011408040678bfa0a94146406580ce019457745d18b1e135c28445cb8a7614f411245c981a603540fd45c78b12165458045c5929a255c11343a191ce0e8457845c380fa023429745c18be213542f545bf93962bca151c2a3044916f605080f68b572bcc4e68b9b139d16861458b1d051d167e0b6840e8b330e842be45878f9e2bba2bac57f16d615e22b8c53d02da143a2b7c36f0a7615ae2998b3d0a5911ae202846a8acb27bc4fa8b0280cf019c3498af08abf1fbc3f98b028ab32bbc578849f0b6e117c1eb81fd018a01ec11243e592f60f922abc8df03fd152e579897911be271a2a2caf30de625ec4e345218b5e1482293c5af0af914964288b0287b70f6c57845239a82355a153cd8f054e3642290c37707c5147e26e85af0aed124e267849289432bcc4f084a08a3b1564580420795de081c59e839a8a370c7409245198f061d2c3a145178aee2dec2bd447b8b5e11ea27ccf5f04c23d8226dcb5305c5132646d89cc890b3aec2428ebc898f225408f44c5955e2acc21544c39d2a3a9a260cef504ba3bda24dcf87093512fe18e811e897b13742ef44b596e2179a250c6f91596236c4e4449f95e216dc1ed426b84d63e5224dc26b1f25126646d8af0892f2b1456b44938be217a2245c5e916a2177a243c2e5169e0b8223dc4cd0aed067e57687a9033e1e9a235c5f10bc511a62248b5f0895117e57785b70735116e3ee87e116051146130845088a73cbc29f8f3088a3161429b85a30b9910fe7ba86051eed10f649a8b91126510ee47e8bb111f509ae7c7826b1f2110e649d8a4b11fd10de407880d03fd10ce57988db07cd081e1038aee885f20ec5d38832885b1f3c5d087d0885724e449d8b02884b) (ReplayFast.packedGroup 6 0x1f82438cd3b0fca34f240acf2108a61d9c7938f37102921a66fd835f1bf9216676e84ab1dbd204e29c881285e70bf41798b0090871b44113483d907a210a42bc2270c3a22e4428cb8f1205213635c81fe8b730dd42b545418b721502425c2270706230c4ca4847863a046a421c843160520be7598ec48123024436248299d8a3b52413c31d037a0b8240dcaf10712089c46186de902f22ec48048158eda191c1358727065a126c19f48138a6e2c02408c841044d201643f81310dd9200e3bd877f03fd1ffe6b78d828fc323fc5d589008fbb16c43df47d991e210f22d4c5370b5214c23ebc8410da220da3eac001053917be35e854683231a0c47f81910bdd1f4e3af883f1071063e45f88fd031e24123e8c1b10f9f163c2ba47cd95ee09042fa85e08f971a1452888fc8f8b16942c147bf837a15da3dec1bd0b6e15da3dcc8790f591ede43987b58f4e21b23d9c1ff0f0e09c23d8c0b5085d1ebe43987ad8efa21b20f5caed03ca2cdc0f547ab86b611fc2264779871221343bc47898cf609c23c3c7890f0e07fa3d4c1ad03f51e9e3c2878303fd1e9633e82708f43134c26881fa8c0b22cc372421b8c0a17c43454215842a086c1d3469389ae1a4a2dec3030b790d461a8834a8f3b0dd41a5449389262bda3ccc16d03d11e5e1aa834a89cf082c10783a689cb139c27281fa83c32bb42ce817103c22d040f147958416083c1124793814211123c8c5f10bd51e3e576830302ca078a3c6c03f038200ca3c5cb8d0096278c05080f68f03281c50481fe8ef310ac42383888eef281c46286e4872b14e4306853284db277c136888507291dd607f8b1f01f11dce2c683930af91dc630f81870a511dbe04e80fa86873c1477083428e5b3afc767463f8c7e3ac2394ce9b1d611c9674d8eac8e4739cc744471f85de397238ece471cb9193e7238e628c93193c324471b9b2a36a238ccd951b5d1c5e1978d7e8e2735ac6bf46639ad6361218dc31b1aad06fe0df8d328cc3345c6994651837e34b2325cd171a5918fe31f87251d3918fe1a087231d150d0619886611ce90cc6177864b1cbd0bbe31f82ef06620d04701463f8c7e3922177c64505de1c7c6e0464586c61c746d5436386721c6c6cb4339865e1c646c0432f865e1c5c6b6432f86361c4c6ac431b84fe0ce46a1427f837e0cbc697422f845e004c1b1827e837f0c6c0df8d18811f08bc06980970496023a321c7e50452198a28cc2391412204c28c4329910a09b44f28a5715522b4a035c32900d509ee13d872c853f09ec64f829f0c8a32d218dc27b0636190c650443f8ca210fa27cc4f90e511db632887288ed73cac79e47699e5a3cea3b3cf2b1e751d967858f1e8ec73c2c78e475b9db20d1a3acceb71d951d5675c8ec88ea73adc76447459d2a3aa23a1ce691cfd1d067358e7e8e7f39a4740473d9cd63a0239dc33d1ca50b066da82c08e7336dc16047379b1a368239acd8b1b411cce6c68da28e63358c6bb400b8016353a397c00b1a991cb664f831a84f71cb413d8c768e5b31cc646430f9f320c3a19fcf97061d0cd67cc8f9c865b3e5c7ce4295852a34da16ec2951a69002e14a800b1a710a6616e8d1a852b1cb4196833f066a0a6414a8ce08e5b0b74690472b85ba3472187cf9b061d09ae7c5826a887f3dcc21f47299ee210fa33fcf6f0cfd1c9e7b6867e89f33d2427c46519e8e13e2323cf430ca118de7a08636868f3b9c1a343459dca0d12260cee30982191c77744c189823bea392ce870e4739c4330ce5b0c9718fc722433d9c1a0cf219dce0906750cce70283328c933804198463f868219243258dff0c7e3852325c64b1c5519263248e388583371c160431f9b8a0c7a17ccdc305f1193e6df82ee86831c7c1a0864f1b7a19846e6464f8c9e377a38fcda70e3b364c38dcd7d0e3335a438bcd550e2734fc19ccd2b065f06fc68a431b99660a7a0dfc645037e0ce41978cd519620c6a0dfc1bf1a0d191664e864398e63222051cc0301450d2660080a2861f0d2418786431f4d0c3e1878fae86930d2432286431f4919161878fac89f313e47ae86451ea513e627c8f668ca319447ad86451ea1194627c8f648c6f18dc7ac86451e9d18de27c8f62868f0d1c3238ef2868f130477f4345868a191c778434589823bf21a1c3430c8e3bb21a1c4c11df10cf619e83430c7e388a1a1c64b1c650cf63248e4086770cec19e863f1c3d0cf63258e308677192471f433386660cec31f8e1a8677192c71743338c9238f2198c331066618fc70b43338c9638b2198c6491c750b0616083310cc2375a198c64f1bd10c7e1a3831f0cc2374a18fc64f1bc90be61a282f90cc2374217cc64f1bc50bbe1a182ef0cc2373a177c64f1bc10b7616e833d0532336c19942dd837e342a14fc29f06760cc418f8cd6853f06fc68440a385f218dc05182ef053e0b7432847119eaa16cc7ab46bb94121d3440186b886fb2bdc308837c80ef2b342bd8581038a01da35ac1b10579189611786bb0d69188e1178095011d17a6000862482bb08e4269816702b9175657687df0c45174e150816b0baa174a235caf7080a17c42358b550bd1167e29e859e8e1f08bc04b8407011d125e11c81b7030a05721f5c22f07d500260048496858f0b1c57643ab85ee0eaa384caf71542281c542470588ea2d9423b420181b208bc0578407047e))) (q (q (ReplayFast.packedGroup 6 0x296630180a10525293e5278af294ab2bcc1688b9907cd294e021820f03d9293e36c8b990d6d21f61bf887c85470a84151497181a20e2a298c5f50bd5031e29480c70a612156369880f0765194e4b6897103fd151e4b886d30a8d122e24586528cd7363c6c8866b10aa2c0a524c1c5001a0e6401f8a3c948f180c1ad863c948b04b4097832b06fd23062c588c08cbf367c32f8d7b1b05185e57989d712c625342a581fe8b83101430b85c080cf08d40334a4395e209cc5b083da947f0dc42018796928b2bcc4b189448f3b137c3ce4a3d83f6172401946798d221dfc33c8270947722d444a82268ceb1dfc33a4a3795e6258c4ed86d68aa70364362451d9e5e3cc42a9851c83cb2bb417d81e48d8b02bc3624a35819a033c0fd4a33894a2c02518c9a31e3128be1bb8472945b16dc14d4a2b8142286a3b9c5b70ee528a62d88528944b16c42984a238dfe1bf40ff4a2186b6284250ec11b1656047250dc9e313ae112250bcab5151d28462268b1f088d283e1ad8224893f018c24f4a0d93c61b5a46fcaef11be282e5788aef00b616dc1ed803b08bd28162c78508940706142944a01808a25024fcc16905111c0637c8701025627e2302ca070c09080e5778203163208124fdc9fb15e527fe0b289fd86060a224fdc6f913c21b5a46fc0630ab1181646f860493f3011425380fc87f30fe458049f7808a0892222c9e313ae11124f9c6ff0dfa155a4f6c8df0dc927ae1918838866f04b419b49e982f606b436649df82da14f428949dd8dfe0f924eccaf10cba39da3e2c12901560482118c5850f8908a669d8d3d045208c411249cf896e02cc23749cd83c6020c0f249cb8216041438249c995e6236c4f086d4938f0a24042828c8a5b062c29649c5825a04bc580416182c2270e0bd86cc86a3100c1ba8350937f046411249bd8c6a18cc32649bb8b1a0c4a4d9c06f009e0a1a0d7c1af03c525de2558af311b616aa497c92f088524c605089770c0624be5b7844490b317d4222481593c612ec36c465184a6089a18dc7810c09028e4978d270146321c3288aef0a46247c18d47118e22205221fc711087d1d6e42c875a868724c442c83428c6f1c4431b44c190b21302395c92f0e551926434864885df24bc43480a305de398a199c86906650d8e49780a306c636ba19dc86906751cee434873a85bb24bc16e4299925e0a620dfc0a3125e06fa14ac92f05290cc6497886901460cc238fc0a3125e21a438f4717925e028c38b4339925e028c19c4341814624bc43483411d1126c6051892f0ca1191649780a30c8926be051892f06c636a24d6c92f01460c6a13fc92f014609fa087c92f0146043a197c92f01460cbc6c2473180161cc231fc92f10d2028c31f476d8e221db227cc71109f1191e38886468ecb24c43b2476392621d8a1a2c85906890d1e42c8edb068d26964988f06934724c478449a18256010c07f4187830e1b321d5c3190755267611285cb06b6142a4cdc1e3006207a20dbc1b7037607ea4cbc1c3038a07ea4c6c57d168e16024c3caed05f606c40f1496b81fa2c5407d496992d225ac0ff41e195da012418181e092fb00fc07b44919b1e0ae46c844898912124458049778142180c221496795ee202c55a86a292cb220c356496186320344173495f814624bc13f852306361a54694495b8b2e06c44abc57916fa15ea4a9c2fb03620baa4a7c9f113a12536470894593ae1b5a4a0c0f9163a03f249ac049094e16f244cc603113124b61f68e611c86392a3f7cd3b04261fbc576492b84d61c9c24d892c8e5f27c4579400b925e1cbc49a8d27126624ac005493585ba002a499c2131a2124c678084e31e0524be668817519a524b67cf830e92570a6414a49238b5e160a490c0d505f600f407b491f8d2a344a48ec377123716bc294441f95da00f42c7817103c5106620f841901ed015602a80350065124e57b8611092524665238a45044d243e25184a916011e66105879891f322ac3d5822491eb0dbc23f847291e732bc0988cac91e314f429d85cb06fe00d43ba41938326060c0ff40d781ae1b5a477c05f11db00f401948eb956a188423c48e792062414344859103c523760de831d090d235e5768a510eae108a0e8c8ff03a223f233bc373069510b62168aee833b067433b48d58b960fa2053c0a70121234e17d81b105c923460d8858f0af1233e30683c2919b2bbc3ed875f0df5205e1c48817044d232e045822491932bbc3ed875f0599215e1c48856918f0e2411388bb1209214642889048db716cc36d4877927a21da1f9c3f304490b1e57687db0e9e0b1c5c786e69183161458048bd8fb6089a44cc0a11131088669d82211a7922de0bf853d07d122d66c7884f1b2122be34a8d290c950a7e2ff864084f73abc760410f84f6043c14f434980961a1407b40a38692012c05148ad9c9639823f6cd3b0fda34f2017c0fb005e03da455c09d090611a2109cd3b042634f224acebb092a3af2454caed044a1e5402181ea914f14b45b18530914b3c5479248a38136172a450cd3b0fd234f244fcd671add2276577875f0dd2073441d489b95de1d7c41c81cd0dd122660b88288912f0c7417248959b1e214c6c8488982e2143a443c837033a20c2442c3110642204a440c249049607ea43fc23d047e07ea43ec0a901950da657886db175e0da243bc68314b2) (ReplayFast.packedGroup 6 0x127e6c4865e842f127c5784215842a085c0814b9585720ad4112473784821cda59dcd510486354a286c511167614325c9c03704492e365188f268f53238c47281fe836b06d43d44b8b8e361922047c0b1080e023a33cc6f711ca19e2594c477165211e25c4c31903620bec068863305d9269e25389a6970f2e0464d88f304fd2e162c8857a9707236c1d087bd15e12de65bc8b8198de037463849ed941639924b6c96d13d922262c78888960f05c45834b799936043a501c4e506ee280a4d3c35d126106be576803d035d194624789a70ca10fae05a83ea8f131a443c44b77844a0d6c1dc4b7382562d023c4c6f70f11283e50783a716e608924e7c3770c3e273a5bac48301561c125b9c5cb071d2dc6059846e96df0be46cc8dac96db100c0fd4b67880a2d82237c46f16de11c25b1c90300952d861d388f508ea2d6e055822496b300e45644b5782ce142217cc86905f119264348648863f21a418f473990d21ce2160c86905810cc643483308e3f21a438f434190d20d02283c60302e2141c5bc850896ab17c4267851096a70ddc21e4b51844a0e9c1ab844a969f07ec0b38b4e8d43181c35046518ca208925a7c7a10b96103a36dc5af0db52d36068813102410d2e20183670695160e349858d0b052d2e03d807903d12d0e12082f705d12d060218774967b1d8435d4b39899a2cce2c7857c8a6b062429a404d88f201342374b318c2218843524b2f977a1b0a596c40905ad0ebe57b8963075d02660b882f510fe02641444b2b95ee2b2c4b786a28c472bb402489868823091c20880af0c452c9e0b7853d0a1d2c963368eaa913f367432f8671113d2c8e031818093d70b9426d89ea958f2bdc4058ac715661a2a590c3890c3a1a0c3f04b1f8c060a222a7c60715420a222a6c54d0a9e0892375caef0d1e1baa4a3c597036215e244ec89d172e226a3f8cd3b0fe234f237dce6d128e39ba1f9caf313ae236c2d540df9cda39bc06f83f28dd31bec37480650b660f5a373c32310a91abe3738b8f0d5d2c7657989d709912c6e437887b16052c6634787df0e052c5e002822680df01bc542491b923616bc3bdc07f0a651d2e0a881550ef61d2c3b085ce9453062451444c995e627c42644b1381522a22139caf107c22c6c139474f9cda171473746cb8e9e20fc3ed86ca96232bc42dd806307ad2c3e17b8b0d82522a12519c4ad14652c2e20486a290d336ec1848db8852b21a414a8b091a610a5614a8d48961334ec69e8d291696349a426ce8508123a0a2e7c781109908de30385cf0d49061e11b84e1030d2c1e050830305122c165a6828695ff24043c5890491df06d44774afd894e012432d4211842208345804afb844a0a8c04f8a8780de01b454380ca95f3344c3308aed1a8a351c1098d270c95136e26d82e495eb0bd443f82e295d73b04761866d1d561c92574c2f70b920b8a573c0a105112b964b18af294db0a3c5918290843f258c5364217842e087c1d34ae39b1e0ad46c8444d88962c8c2264ae18c021902174c2e316620ba2536ca9f13451cde57b85f314d91cce39b87331b1e36446c38b571af52b7e17b878a95bb275c4b189d095b70bdc12082ec93472bdc3268ba70d41255631a8acb05c51d960b484968ec739b44aa8e6e8eb71d6c3b24347868e1d92199c3470ec50be617c833285bb0b746a44869852a352a3b2c9a30ec90cf64d18f1a86770cec434833d1ca92b6619d8e5094170cec72743459dae0d122acca0b0ab1299e27884f514cd21f6010887c8637055c18d4a3f85ee21fc17349e98d3207ec3498a3e8f27180c3c9497582be27a23ccc79915d90446088802502121dd2477c0cf11dd25364a68af28eef25d43bb478d87321e32268c4d106ea1e5a117c00d045d19de1ce8676834f01740d34351872e137c1a8460592f2181233ac67d0ce92b5e26b840306aa17a256ac0c5022e14aa3fec7fd0e921e0c35c47ef8fde34f2330c72b0cc11afe35f86d307d52b4e094838a95a318d43454ac982462cc408e4abf959627ea55ecaa50d152aee55a868a9573137c27081fa956f20043264ab191222ab63c3886c95570d2c0fd4aa98d02240a553ca9f15ed2a8e45f8aab13112a763c086a88f731be4448880b0f712a6e57983a113ae1b0a54bc58d0af119de26f8676952b3b541a241bb83760184019474d8ec21d3435c46eb8fbe1baa548c05f0245285e285851102ea164435640fd8ff6285a07ac0fd165a03d228dc05d0a35036606c80db03f52a360908b1902452a063ad8762834f033c0d388ec94fb29f45408b00951709fc4d685230426349a544c12116360492543c041008e0a32542c09b0619269676084c1934a3b44260466593ae19922afcd3b0abe34f2111cd3b044634f2541c063097d22f62338eaa80db01b4039828c80df013c037828c90131f7c45e48079012201c0ff4137995e04dc65648299d6620a41a24a819cda1cb47374a7d9cde39b41fb8a7b8cba2bc253ace6d16da39ba1fdc3f707f62c02396c93f07f62bc21a1c72d068529ce22e8eaa94e312dc03181228aaf23842ab4a6d95ee17845b985e6945b2bbc0de8a2c94d71b444298547906e2e7c41a41498de61af43fc8546828b204c0a281490b95044e089822494cf172c532c28900a60a3a531cd7b0ce229866c18d9892cb2bb4342896494bf16c42978b651449)) (q (ReplayFast.packedGroup 6 0x305a60ec6f70f01145628a8aed0ac2141c2d78af10a2a2bcc46d863513ae15845fc88bf043e305e5768a1502e22f5c4c34af595da0bec0d8841f15e91456576858f15da305c0d880d105f6145457682fb0362107a28acaf508060dd428a49df90fe2ba2086c10d0e0914565be8aed0c0630540b889df0a2a266c1d3847298370bd460cc87f05d1305e5fc85af15e2305c57b8af31596087c5048a0717b5305e576858f0a0d30562c781710c06144a609c781134530465c58c0f9476000c5c0430f815e1c12135c26b061d30360558122981722443fa87d2981319c438c4c078fae0da2028c05110710d167608344980b2b6473247d38ebe20fc3e943b5876a0ec432d436995e20e2440d868f06d12fe63198b7d0c2217d420282410bd506b65ca828682cb06b40b24bc18b8a23ea5cbc0cd17f10cfe06e8b0c865b0cb419f437d8c222f041be483b92d612ac5eb430186021dd23e9c83b172e1f4a5bfc7110e32392a2f0cb7f0bc1300e087864a980339945ffce7b17912ff60c583b28e23399473d82ff0ea61c425fdc5f501420a322f3c60b0bcd1c467308bc917ba3acc388441197f62bca1bdc41106f52cf637e8a230f0e2cf25fdc9f107e52fe6057812297cf359c6b7866317cd2fde75a8ec49557069c5554bdf81662a32116cd3b045a34f25dace590e3919266b3833917162f0c3244a499b1e364415d8bb494072f7c69d41879a76061c69e47658026003c5014099802a003404c474b82b220343a5474589a608f43b247398022003c524433b8e720cea160c2c106751cee39c873a866b0b0439d426b84d60cd2196c26b06590bfe17f874497eb0bfc7524bc985fe3a8a16ec2dd17910a5614a8bc8863f36cc18f4bc79a8e2f1a374c2cd0dd1285e2888a168ea31d44576420d841a2bb25c4c24d171101c60388af68f1323843c4421f843e2bda43ec01f10f9291e010801d148d0c6e0a9831a87470e841d14411819a10421a5c34d069525d6270897489a3100c268403780e600da040c0430256083c02b8080862b271418a8b00935f02541444649935e19222adc55b1e5d0d8e6cc871885f30d8c17c4bf38de61bdc0ff4bf18a46198a13dc27b06892c565b983a683cf07a458a81e695f32be45e34bcb9cf22f2a5f7c37f15192fb6518884c975f2bb417d81ab175d2cde3388d988a23144459b850a93a72bcc4e989ef0db12fae34786a6917322e449b89028e371c6c32446c5812e1b1253ac33d1e4d1c6e3b1871a857b172415e49d9979629d44ec4be99cc22f725f3ca63054e36625d5caed00922eaa39bc73715ed051e0a381448e233b1474f8a951d5e0d1c4d2871097cb36c418f454d9e5e153479841138076044a5f1cd45178d2f864508a3a967721fc59d4bdf8c8634f25eece771795079602481e48c4b1b3c3124bdb95e6275c51182d6966b366459a4bd98c96148a5ebc04b009223f21d0c3a115e50eae06883aa966b39846d682f91c95156e2ad8f3085170a2c59a828c92a3148c6b847638a461c4a33fce6d1cde1d8c4a88b028ca33aec75e84950ca1126e33f849a97ab39347304651935619425e9c71317152f4673b8bcb1d3d2f3e5c0800514752ede69d8d3d045208ec0c34a639ae235ec5318d83176d26fe75789a48c8b36b417c4293808e0a4a23cc5231ae2360a026c479009a26fa192c0b30649157632286488ab7156c2ae82248d031a0447f48a39282010c451896a8ea31f6c3a886b296332c64577425f84be0994284478d81562a32238c05d019e1e3218ac315023d0dee1bd81fa807312ec4f8812106fe00e406284708ff300fc019469f81a20bdc34f471f8e3e0cc439185ed87da390a2f3c5ed0bcd1fde38e872285c31fdc3fc81fe81270b8404982e2979b203435cc7610d712e664e2818081cf349c0738aee93a3090c40582f505c5039e4d881e281cb039c07247e9892a0894247cebb091e3af20f1c523123e257a072c0e503c51f962b289d0830f1f943f4822682cb05940c34b819b1e2e546c84b3b82ca1b320e6c23b044d06760b88a8a80a307340ce4035806a01422f4c71f0e450dee1bd85e88e4f1c9c24d4a8b8c0e2a7c284406980ca01a2388cb99067a1c424afcb3b17022a2a051cb811676028a434cb3b1702257a426cb990e211c8e426872285df2cec5c0886905dd0d8e5c08b3b06c51d1642687448987213426141bf970206fa38fcb8116761c7a38bcb8116761c5a19ccb8116760ce24d8cb81136119165c08b3b0c8926be5c08b3b135d26b65c08b3b135909fe5c0827e821f2e0408745239676148a197cb3b17020cba398cb3b0e61002e59d800b1ac635e231fc84d16762e04434863e84d72e64135449b9732126a5e5c84d1d192f2659d8d5e978f2cec6ad42ff909a3a42106c2ff041a07a2028c0510065204641f8810978b059c366434182e217cc2844331967621345c083310e462e6c1a0492b973213e44954bc3854e35ea5e0caf7050209141bd4bb79b36359c389454f8142153a38ac71511f928a630f8a28976b0ac45804bb18d3211ea38cc71905f12ebe5768049175d2ade57b8aa1156d2ebe5768167175716740f14ba982d22c7a038c68b177e2c2a01bc119011a0892015c02b006e081a01cc0710072044a0afc17b02be1b325d0caf712c62af25cec171163d2e6e72b8a751cb12e667c186211f09) (ReplayFast.packedGroup 6 0x236c4f88433118a1f64372441793e2105a624c9e305ad311e01783a6988b129c01f865a9887258c1ad87be988328d40fd805d030130fe05089ff07f118e657781a90b6223d431c8c3d95de1e54112817f0405303657989630d352c8604e896a87f31a641fc479983521e62052c0a501212a3e2c78b5690fb2a843c08a8e8d8b04a46064301819e00f458089c506010136105820f0f2a0dbc02641a7946a069c36281fa855727bc36a41c18b6e0702154c87d05520aac58045d182e2174244fc8db15b91396202861109ca057c5b0429f89520a7a396c8db16410afe57b861109ca178a150c2a112920afa23ac72b15de34a4698872c888f35bc6c4889e80e7007c00c80ab074e11d2029c07300a6111a617c40306ea11ca609c483015604a406547998b1e1e62604c63315a11d1e0a887468bf717ec617404d809a15aa59bcb790e5634c45f18d71065e2cdc17c42298c8e08a25e1caf71596258c3264b6b95da1df4163441188222bca554c93d15512cbe19c8c0894c70c7c34f8a628f1b04a43c641e783ce2bb24e4c4e309aa1aa24b0cc9b11e626c2495c4cd0b962222424caf315962f6a205c5b108151586424877887b313342d8857e87ab390c2b0422989f224ac393873f0659088657883d916d60f5210ccd3b1a7a08a4576869515de088410c494b90161a8a3dfc40908fe28422cdc3a71421107e5768303083d0a7e2cd829e84fb09f413182e88ecb2bcc59789c88a470bdc11a896086fb02841818afc86f7321c64d88f30c910be65bc872b1a622f8c325852317ce359c19c82f917861c62150c83d12960afa02dc2a107421efc02d894515ee1374150839f0f7e0e8402d894515ee16dc319837c862b294460f405b899a0a84579876512c60ff425d80630dfe1bf406e839313ae0e7c1d087bf00b616dc405837b06ee085c1ca831501ba2e5c057812b025204b4097811b0b960c9c60943158d3208e40b481851446247445886210c3221443458a8b0b16245418a4c3b815e1a6218ac31507b11d96150805b073e2bdc1bdc5b70eca0dea2aac5cb06db0db429942a180c62bcc150855515ee1efc4a288db096e0b2261cc16f0a7a142a150c4cd05412cce25b82c8842f2bdc54f82168543037425b87bd059e18bc54187c50256018c2db84cd06ee172c45b83950a660f8c1bf861907e22712123c2a1048d27f60b889fc87df29241f782ba842f1e04326411f823e085c1bf455589aa2cca2a8c5510aaa271261bc37f044a02945444c1391821432208c9590821085e609821680ff022c03f8208986b05bc15a828687b70f6c609c0c507ad2d6e0678032966718cc3de40318062082255dc4c30ea529c60d4879504110fe647781fa8577363c6c882bb17020ac41fa83f88d5721ec35547bf95e62b2c57b84dd0f7d279e41e881e8f7f2bcc565873f0b6e1efc1cf837c8f7f1cfc2db87be86fb2bdc3b2837c87930bc40ff43c7878e0f2432d43fd95e60e844eb85aa80b716dc1af894315ee016c1d0839315e62b2c4b189d7128a16ac42880dd0976245403188a706ee133445b83d906fe0ff45ad8a7080b7016c266458395ee200456583ae848f0a8c12382248193279c342843a81732bdc54f8c1280b716dc25b806301920d7c1bb8af3116e02e41bf8b9703722ccc238805b0b0602ac16f8a7093cb2bdc4058aba8433086411240c381e6030a355c9e50d55030e061852a957b2bdc4008abc958706a459c46ab95862a6435542f191c20bc2619c087050d30c605a8323151130be159828686c3000c5ca40b986be02e41a98b3280b708941b0805b07c52cce4eb88ae838306a459941b9838206e25dac5910af922be1eb83e311b624fc42843c587820f144a042b3856e0acc11245e789ba179a396c8af12662f8a18ac0630e5a0fdc18a44cb825e132a5d2cf3f0c8d28960bf8a24906720cc5d28834950f026c07f4723976a1c8a123c09b150d091612282470d312c4e6b78a6194c21912457c66117c622bc5e349438c6603444a147658c221d92064c0c301920f8a567c1291625229e06180c907b116860bf853d114d0a8615085a0837306e40fd45a182de16824a1c1bd063a2b6a39fcacf15e51bee72b8af10e861cfc7368e6f0df639944a18a0b147630b66cc831e9803213c58b8b948e2b279c38a4615908218523aeca0b18011d1e3ae87470b9d1ece02587b298571b441c44c2995ee2b2c5d04c27990e2e1a612c01b003200744544c239cf60bfa610cb8b0ce21922566c6490e2e19c45c5467f95da163c57682f5159907960f28aec800f19fc0038a7c95cb18cc5728af6983f22fc47e4c17917e241a603c4d50f9d2fe650a88fc91a70344469456195e2395c32e87f6849f1ad412782510ac12b360b881e8937322542488a02928f037c11d874e8bb32bb42c78171130d0f9e4a3863316fa251c1f38af30c22258c2ec8280928f0f9c57b896315e515861c0894687db2bc472c83ed17d114564f88acc87cf145457689b917f218cc57b8ab515e616bc5be856115e2275c1f388e511c610dc568819c97f3305c5fc89b915da301c28a4c1797f22bda603cab516fa06c406889d10d16163c0ce49b993722bb42c78506959b1f4c60349b995e614545768bf915ee2ad45668a9f0b5e2df40d880d113a21aa42c78aed15e62b3457881b10af22c744dc83a1117e)))) (q (q (ReplayFast.packedGroup 6 0xb6479f874116fd0246476803d0eea042c1bf81050121078e43f879303f502461b7846e80d701a457986f905f6226c06e858f099a13442cf8091080e110c0a383a5082a1aec5ab812900d607ea048c0dd00d2163c05e82fb10be219c0d881e3059e0b64630809106b6141a048c58f099a167c268837f0eea060401e806501222f120f1c069099a2342048c18b18f501ae01e877480d3226c06e886b15e61bfc37c82fb0b1e078c266859f074e01a43198611080a23ac3c88493185e2c84128871880d3078c266858f017a2bcc37c86ff11360374435806b15e61be417d81e30b1e133444d80dd017a0b3c2e880690a0d01ae14f806b0176141a035caf70b3e0bec57980910b3e0bec1d08407088601ac2038409028e0e9425184150a2222141d140918a0e2d7c1ad80690d762c8438c82cb0156024238cc3a106fe08943ba8b75004e2054388c1fb04720f92221c35b083b104c59043a5924225ac0948b4e8747167c1d386bb088620543e2406b883210740138b5703f501a62cf8b5f06b60d7435d837f01561dd40c08a89004e01a41d1806b0749078e0d88af30df20bec2c7871103c61c643198b368e332bcc37c82fb017a2bbc2c78c510e22078c38c82d9041621ac5384719836215fc266471181422bf20f1cf3f0b5e395c578856d15e61bfc37e886b017a2bbc64d810f1a4e1cac69884751d9a1be464388f312c2078c628889b10c6390c32e87110ada2df43088405048214c2388ca7118fa3a647b481b11a4e0b746ba8d711b12197c5318a0b00161ccc19d8741090a3aac6b38be70d3e35ec3898c890e32392c3884c8989222b8c60a4c5195ee18cc26e8611080a0a025a0c0a118a129c637f86fd0f022cf44bc8ab691d7184420288f489cb1bfc37e878110c621ac100887f03f61e4c11c89dd102a1394326489b81ba226c17d8b410255226e37c8af291331e0455080cc9037226c3eb881a8d77167c60045e78c0e17c44f240bd817a163c0d883d886eb13342d888b70ade28941bf819780ae060205ec0bd15e618cc57b82d9059e13342c7859f032e2774204823918c20dd429d835b0a19065e26680bd0b1e0b0c06e8af30df218cc57b886310d6179c1d0859f16e62c5435d88150f1a2ddc1128415032d1aee59080210ade069c5bb437586fe174462041a78c42086a0cbc21b06de23aa05ecaf30dfe1bf43198af705b20b0c435878111322adc0cb886301ba219c43582c30c660b3c16c8af315ee1bfc37c896f13ba10243c08c61017a2cc42a78170817b08e42d888f5034e08e405e818b0d76082a0d3c1a709be0dd4617877b162902f62d880bd03f6310402e812914e1321625c868c96ff1c4c5bf4c8391fe32065d6890298ff163c1ec45b5825231022d3c5a70b6a2c02623cc4708912f160fd8693178931f657b8963042d31ee2c385b316712c4657884b706ee2c4263cc9d7183d2d4e1bc8b5291ab133446a4c7785ee03ea2edc2430bb531c617b887f05d5209e06886b5104e2bb43bf8aee98db13043d2c4851d81176e2ed86a28f0b090c400820a8bcb1e143d243ab8a462d1c1d545e195ee17842f24c138d6e293c36c80dd13c62c82600c2250b9631b25ddcaf709aa18cc39b4b5d87ce15fa5a4caed0f4e1ab259bc4dd0afd2cce02d8aec965f163c2cf4b2186fe2c84112495f87ca2bda105c303113105b6576816d0416079a3b8c3770ee1039e5bc80e690d321a44af8aec95872c9c5ae8c388237019418c811a85bb0b7469d82950532344c6888b491a79295e59782f891cf214447349ad82a231c23dfc9ad166d15864b187be8323064457641ef83de1582477caf315962512352cb3315e1179e2d88ac28bbf179c57b433f8df20cfa25acaf7096a177a066caf70d4a2eec32640a5819a0292185c09d18250a7e185829e8f331e6457646ab94ae1aaa429c853180113a61cf88ee88eb13a423a478f803a006410c45ef8046007c10c444d80921e3a1abc35708fe1132294c97b0bdd02f605e80c10a512fb67888bec98eb187c2b747938c0e2a8405089fe87c3143c3c981e8805b0f8401683d698e705c42ce8312968b15dc5a2858098e310dc35c4bd98b1a26324a5c94b15ed039e0738bd898df2efc35145d18c060d542e84b3f8a662cfc2974ae18b2a2b82636c35b0a21305626682250b960d6c60a4c6b83522bb2465c80115421a923c9c99b11950df61ae8792828f02742e5850c828b0df46884143828a051c0a185ca87672034191831d06320ecc3b08aee83972bb43a489648393072c0e480f690271334409840e98d304a43b74c6786aa142a632c09f0906112262ecc5d15ed318e57b8b2b12de2efc4f24c61812e154a57cc0dd0df224d20f2caed0b2e079223ac47515f10b46168828298bf2bdc565896f18bb27945df896698b71e0457b4c5995421aa25e1ca9f178530365798acb1819082625b811c836f07ec0db80610411315e30385f50d49174e11a82f50ba531562c8857889d712ec36a44e997c61a5457c42bd89d213ac2ed82bc97b3349c5778aed1a221a545ec477b8ef614a2629c5a30b5a2712573c2f70bea09045734c51848217d44e34121825e12c4090436d86fe29141b645558aaa0892627c37712353136112835907710116022812b01f1312e2488218944b08942e58a248fb3016c1f98af08067159c01946e595e6) (q (ReplayFast.packedGroup 6 0x197e3088b668c97278437c8acb0a96151455645e5869a1792292cb790c9503c6078818083df24ec49c81ef0a4a1de2329c8b5112a17e2320c37f082e0dbc2b54613825202ac09345f987121a0446345e5804600742cd43a5874a199a2f1c6c50449177e6988be28baf09bc1f945d3820628422e7c0b50da612dc23745cd81420a345fd86a08b7b22443d640718c4210242eb80708b3f16cc2d88aef0efa1c0a119c2330fc62bb22cac26d0855162642f88610d6d11ae57b8611099e11aa2bdcd871b39153e57b8611080a178a2a4c75f0d95150e0738bd28a632bc472b865d17d1124e57b84050925149e57b824d08f914465798acb146d139669d8d3d0fce1fac58144bd8812101403840a58fe20292257c4af160112d630885308493092457b449995ee184425a41e98d2a2bb2042c085011207a2240caf313c21322210c42115d906360c686de85372bbc0318aef030a16ec14d447d95ee184c25a447580ca062c3e38a2c88a32bc472c80df0e85113636a8bb90dad110e0b8899a846f188411b442995da05c45d5442795da1e9c528875712c909462f8825082c7058c4e141cb95da1e0c0e544218d0a1ab220bca450a8615244e2441596622d821dec5f111f10e965d688fe8747200c35c438596ea08921b6c67117150d2e2c683bc85fb2e8c35842e589c6149a15fc4a915c10a7e2cf86bb052f0084590428b81ba1ada128c6110709092e2268aec8493184425e419990720664418422f836219ba10bc17502e2108a0edc3a10afa16bc24c8af2839b06141f441ad8cfa0c520a3caed0d0a235a096c14f0aae1792085c6990f79033646f8af08117022c5c940c78da226644ca40c58d3215da052c7ed039a0862051c41715e1024617e864080d70c8c44882e480d316442d9857e80cf019c37f8af280cf2bcc034806b15ee019c55a889b10c6037442f886b03621be44b78b2b18c6279427182fb0c0e2cbc2c78c01004204a4590877513c600f42198af10b5e1f442be82cf05b20e7461b8a89178a02d45fe406780d62bdc034889b017a2bbc43180dd10ce21ac0d8809115e22bcc37e86f912de27c44bb82fb014a187c05187810ba60334050869f046a0e2c2de8b210a9e019c31786310dca314c52281750392076c4e285cf0b9a062c56a40a58362163c266859f164200841ad853b0d76051c20785ff0bf225ac0e48c530afe2cfc31880c508a22712051c89915ed0246266806900d62bdc17d84e901222bcc4b786fd05b218c431780dd06322b3c2d7889b10c621ac0518781156e187c06685d30c0e028457d836d0516031c14b8a88814716bc597861f0aa902462d780dd03621a74124824b11021a6426f8b4480d72e2403586ff15e501ae03586fd15e501ae03586f915e501ae048806b00d202f4577886310ce042c096886710c602f4577806b0122042c3198af30362137404880a510d60374431806909d20bec5118557000222cc43f82ed0146025c117810710761dd2051c0a307f104b60ff8af1118a22cc4b68af282171ae43a6817515cd02962c885748147029411c865309ba028c43e8611096902962fa8c3e8147188455a84b481231374319889b01ba06c4597858f0be21aec01080910df22bca048c2fb053e0244491839d073e0a7459082ed09460c84188888510262d540b38413014a0fe2048c63300d202f4431885f10ce06c4337889d01222bca035cb8900d6137431981b10f9d01ae3198069017a218c42f88670362028c57884dd0c6606c403585b30afe09042ca858905f618cc03480dd03620bb419086330bea042c37a86f1080a1e042f0410b95e6028426e863301ba1bf437f89f10f021f342ef8973138a25dc63b40a38cde2274579809189ba17c444d858f0d7608ec0d88633017a2bbc578866f00d227c446d836880d72bc417d84dd0c6601a405e886310be219c579872f0dfa1bfc46d878104822274577836902b612d4310881b14d62fea034c89b017a2bbc43180dd10be219c435806915e61be417d806b0122042c00a80010022137c1a5879d01461bfc37e81ff0c42184430f8af70f02028453889ad0ec208dc0ba81ad1071028e617847d074e12042108427085225ac15f812d167a2d0417d80bd15de21ac53889c705b20b2c051410b812201a457986f905f6226c06e81b102160e9c10b88ed007a272c3ba42179136042c1d3809100d62bcc37c86ff01ba085c47a8b61145e2c8425d8af112ee0944579889b02160e9c048806b042e28bc57886f901ba23d45908b61097625dc4e081b10c66137414e84e50969094657b82010e21042e128809100d601a457986f905f61bfc37e80bd15de037443581b111da00f40888775025a04bc08581050e0a12041d186210c22186457b85c70f0227344a5874b07c90e8e0d8846f06f2028c31886330b8e2bdc4e6860503c5094610081fb10fe25d210bc6ff0dfa21ac310861115ee1e0410087111295078e3a581fe814706c40f18b7d0b5a028a0f1c1b10af632142e340a38b8e15e2048c0bd1a4e0b740348af31936043c3958d3108ea35d437c88f3014635c46c4865f00161ccc03582fb0dfe1bf42428eab10c6037443581b108121014201840700e2085c7668af71ed2188474c8781156e19346b38be70c0e028457c831f1c860cec50581e309d202445788e570ba6271c571865d1af6) (ReplayFast.packedGroup 6 0x19419180d103021be44f084eb09aa06f420287c9064623744fd8a7f14de16c401588b7082903ae35e83eb14390136364804115da21d434280ea8083019402083a111b61a92020c8610082276c37c804d08121b5a026c1a50082276c37c87c906460194275849b15ee30a42c18add0c42263c27180f1009a081a24dc4d509361be402089db15ca1b5a24dc0410df2144439b40f1864602ac50e40418082101457b8acb08121be44f089fb165a0e8458840e989aa0702020c04100ca0c8c07480f0841329444e1411d9212244c36a404190c2180c4f086f9008204743ca87aa823b1f241918065034a081a027c49b1e7e18da020c48308920c8c0328041009e082408e88cb95e2236c275472195ee232c345897b0f0103ae4f086f906460194390813101a20602070c32300ca03840758180824b070457840a9815204a409248d993c61b623bbc8d90eed253e4b7894e836b2bb40fd81b5083d04662e58118925b2ffc4968974854f0a9c5b747a59ace28ba260c7a50981183e4f889768c17183c3058b0095cf0d741e54ae189760fca543c129150d2b663368eab1d5d2b565938b7690b3028442c416d95da163c0b64acf8b62235255ec68b0c420dd255bc30d01fe22d40258c1e8bbb2bc42d785dc955b248c6b384469507034454148699c9621a2544c30302e2163c0d48a5285fb2bb440482270d060bf253dc66515e529c618e8b228a9f181c550854e94d70d7c50b4a6395da21cc5b54a618b220f624a7c9e1129d193e726864e9037360c10c89508683163c1a047a590361e924ecc40716d902360468c32912f034444b499b85d62d1c17345358b6214d23bbc8b30eed2666576858f1335037e06f8a7a93070e8c3728d128f430ddc30f84b716e10c4e0fd87a102d20c4a3e6c69518061d8a3b8cd2713311ac6052876288872ffc4ba8b9b1cc10c664c18e9886132bb417a844281b30c2443982e281630ddc2d784cd13b21f342e580b1096e016405986b080ab071402a40b1899a0ddc3e685af13b2172c3b8839d0d3202c406c428597ca27b206cc4b706320364142451f873e147a2e0c24d0b81295e26685af07262f62522c4bb0db128de301840306aa284461c83a6832f04ac0cb4119899a143208bc119022d0e8e1d18be3178e2c242924a2f97e22dbc3228a2d854e272a0fecaef00c60c740fe4a2997c624cc0874a0b8ec624cc21549d98b5e2cfa4e7caf10d322c42378caef063a1bc22eec377096e177208bc32b022e132a2eecaf10d3217740fd452795ee18cc29341479106051a482c4bb13e2197a16ac06305a9085645f89d71209081610a8205073605fc02b83a68f5b2bc44f887ac939735ec3b149c38d0a278447f469789761a5a4e0cd83185926b64a88a60821f043c5f18bc71612300a4ccc9651a622f1c3728d1318051e4e1eb89511a261a543c98d108dbf1cc436f497d98262bca325c64b15e506fe4b281be92eb39f45e449739cfa2fd217fce7d05fd199e56c8666911b2b64733486f9416199a434ca0b1ccd0c7e6cd831e8c8b366c32242dd85ba35ca395c2dd1ae9002e16e800a852b0a546b94713852a35d2331c295001519864348662885721a438943d790d235c21d1cb790cc107e65bc872a821f043c33041f396520f5a0efc1f303be07e421588db10a10b8617083a28baf175c57947bf8f7e295a3a3c80d0e8d1ee656587b88dd71df4446886f10d913663758aee88bf117c577416389b2070c0b1428f851e2bca4b6cbc315ed232e4658af684a3101412843078642321215fc307057d04b60a8812c8347101c630415d8346057206dc0db0732071401a46898d122bba226c44d15e5176e27185da865f326c479832e929f236c4a746df8e661b7a239c2fb08e5108e40e84228dbf1b7c1604965821e1caa491cd7b0ce215ea490c129013a040217ec2fd15d923ae02d8c6a82bb06140ae43398672308246fcf110eaa2a044148bec91bb2bcc4f086f908991abe3578aec916b12ac07d489d89762a32079c0f30a1d226e0b6837e91330e2464085f8910311fc51042b5850e0ad441c486b95da174420f81fa9077240447f835f08890f863f183e090371ca457547e381e614223e6c0d106322b3a2cdc4050b3511f623e8af68f8f16442c689048f7b05bc1518a588f4b3a6439487a48dc3034446e418d831a1b823d6caf111b60da23cec4e307b91e4e1098aee87db0fb44ec8bdc8b8318cc2e047918c421844354478381422c7a3bccaef042206a410143a383fe1d241d145eb8bea18cc26e85ea8e3b2f745e58b9b0e391d365c587418f1e1fc45e7437d894e0df228fc1c50a3d0bf617e86b286f30de4514473d8142129c17b897c8e5f137431984b488bf018c22f46898352008c00f801b0b6230f2315c6890c5512d612084b48e332ae448e46eb96322e7c375471195da054c0a78a510cfa2d22381c32d0c6a09aa37ac6f3183912d620284b48de32bbc0318a2c89b72bdc4ae8abc88fb137423e41278256016409344738362136a1ebc47708e602d4310883086e32bc425b806306e216dc1ce83d68dcb2bbc69386950bbd1b7e2238be48d97168c2d68b00851f27842a2408595da05ac042828e81cf039c38946b980e211ba358cb5907c51a864b78409139d1a7625d8af3102a293c4b54681880a07ec14e8c608ccf1cf43a08b9b1cc9))) (q (q (ReplayFast.packedGroup 6 0xcf479445a994621da22d0ca311e51167675a8ec68ac33acc3ac454f9d663b1a2a5c6630e69002e00587348a53198c399450380161cca27ec7310e6513ee7b4876c89f33da427c44f79ed21c9a278cacb15ed136e00d87bc8943003c59d44978b5a152a235c1a918fd02de05b8af683eb1bcc29441df83ea077a0acc1590e8d0246317809080ab0e7c02a441587ae19821ecc1b30f3904b637f812c81e303c426943d787460f5a053c0a703f504d62dd8134877b2dcc14f41bf837e2f8a1c7c4c30ea90b562ce8ae68553390c4c7429d95ee2ad426d42299c9614c474f41cd84b60c2a0e5c9e10bf10706579802b18be18cc06881bd063a2b6a0c8cd7b0ce22702015c02b0999057604383e8824316442bf4041900221d414e402b95e60104576887302421d5c388846b01422b2c0158b830b6222dc2a787f501a206f418e819707b213dc27e84ff039a297c0c5851907ca05742028403080e16d455e415d874e28442278add102a2d82020c02b037a31fa015c6350c660b0c16786310c5e0644015804100560644319863515e60b6416782c30fea236c05e858f024216c40ae88b715ee2a8406881970cca2c540d185cb044a0dd455e835b06de15841c78621166201c4281893f0e42285450c8aab07022404025867d130d01060908aed0eae21cc2d888b715ee2a8457987f501a2236c52887110e42188402088670d5a012c320877480832bcc068866506e900ae0c881210c6618d42d888b715ee2a8416787f501a206f443a804115e61be44f084a111b60a7459684bb005501065768af30df22944020419182420b642d8815d059e0344325415d839a13ec24b402b95e627842a2802b082a2dd431d8b610f02285450c82250b962d9433d890706b624fc1c74121824206440ae40918b1617fc2548090832306f434f412182ba0c5c068819701660484318862f18ea187c0c48a250b52027424182a882bb2bcc0e082d50322326c4b286f9190e23cc0df8a290e26248c6bd86710cc61cd45dd880102ba21cc56580bd1a222bac2d08d83185a0cec06881c1063a065c76684531e42121474c8f111d561634721886f09861d4c540876703961d747598ec5152a28c47938f3704520ef420489dd09e2062c3fe8a7f1ed23cfc42644f18b620fa456784f309e2014c18543bd88a63c8406885b1116e0c740cb8ecd1e2212143a98a810ece3acc7628a9514623c9c79b822903962bc479f88df1ed21014482897707790b560de83d901a20c740cb82d903461d1416a464b95e2192c4e742d5946e180c2da8ad4845318cc7b48f3f0451072e18e81970b622b5c25b82d50c26152c057868c834f2ddc0d38554832306f40c883d905862eec3198191037a03440ae8873159620042de831d039607042d888b700560e9c13681db0cbe10244bd89790f6a1edc4f188930daa13ac4f7878d16c21c1446a82250c4202d40c580051066204441e8683094e10e232fc9fb0cca2ddc3038abc832306f4068815d10e62eec56588010b7a0c742d888b7038200ac1d3858d0b22163c2c5858503220c7406882c305b218c42b381a31622134446d868d0f1a19944f084ea83232e0c32f840912f625e43d387b513c613ac0c8878d16c21c1446a82250c4202d40c58005102220ca32fc31d0b621a5c506878d0a96197c1ba8abd0c1a181c4e288f908c62a323dac409074e028423441cb95e22c4414d8c3b05a901060e580408d1b16142c585b111aa0dd40c2860d138a31022a5c6190d1903ae1af850a80832bcc020854b0aae2bc425b80ea8a972bcc37c88db008321cc40089e10a961ed4020812c82bb2bb40ae81bd18fd184e25b80630c2505760de8aed05b205740d1886a8ccb1e3442e8c688c9702bc16a429d9122192a128c29d04a107065798bbb10020344565896312862e8431081c1063a0dd43c684bb0fb107065dd8acb12c62bb405e81c113ae0b5a0e0caed017a2eec565896315e219940e04af98b1a16443964aeb9936309c60186f90b7a34a229ac4cd0c3e0dbc29d8534905320a43aece4315e2395c32e875c95bb18843088c2894df0c2c1124283874e30ba075c31d051e03ac46d82828e5b275c3964a17990e2582358c6b11715263e725853092eb2c54617471b9af61c6a4a7cc87159921764f184ea88ef02bc23b47cf8fda1fc43e7420780ae081a269ce5715e2301442e41cd89a60732015c057005606021f6ce4d1cc20fb22f4c65d0bd124b66c8884f1b1d2426011802101bd056e0ad81730e9d05f60bc817d0e9d218600c801b01bd217632e8bfe8f9f2c5c10c47c986a207ea3dacaf315960f9436b47ab9cc2110a2c1cb33180e1f3c27185828e6f1b3c0ff454b95e62784565828f0a961ed2377cbf1054d1b2638e8e9e8c6f34c451445a187ae24cc4a845118ce230b224dc84110ad124e26d8e9909863da426d88df1d322ffa221cbdd12e5109e37c8acb129d04d62d0855481e33014496404d9c960132070c95117e102de30884cf0ddd01060208af2809b2234221404180820e8446d8b10808303c457b8041009a06f4032887506461be4576868513c22b2c27580eb01c21f2426685b1040e22dc4fd840912f225bc42e80d1084e2dd40c0802b016e0e9c1128b610b9611a41b7835b071e183430c8a17026a04f42ff8b0081e3218407843eb8b22270a078c6330926) (ReplayFast.packedGroup 6 0x5661978c9b11e60f5a0aac15502b1150e0df879289231b7c2da41a5834a2bba09bcd67026e12442a14587924e161a124c633049116262c48b8a8cb32bdc3fd8c58841f2bdc55287fb041d02160428aec8c932bcc3d48a5488d72bdc55a87fb0ba906fe0df829287270e4c2cb81b112b60b944de43dd803e006c0bf8ace83eb2a843fd888307ba1d5c35e81f512f6207c41285d487bb2bdc3fd828b03c50a7e2d8858d099a0a7c4c6434195e6276c57b896306810b1e2d881bd099a0f7214fc745053d08be72587aa840b081457741d98b1e06c42bf85b30f5a11ac57740a395e627842194069899a2bc446d80690fa6152429f81d9058e200c3e187c1014507660d8858f00d60764207406995e227c446d8369071208bc4e182c7036601a21c6caf715421e041c641cb91b6072a104c8db0411189e05585548227189c1108483022519061cf86410d31191e7558485105d190603a87188c4f0c3c2ee460b8f4a084c13f45d595ee175435145ff95ee25bc55a863518de09121a2c485068917ce55c87dc8bd7278446d89c3122a1d922f4ca511166189a2eacbbf0d15125626687d08777242424a402d86ee00b2163caed11060b1c57889f111b60e243d6843d172223141dd81ff0e9217522e7c9910a8d16b61eb8d828b4b07d434586210b9d16663d88ac8861f101c18745899936039a103c6d11082151a0d2c1a5040d09ee755848504f5160e2988a948afb16942c2898c828f051c576454f9476252433545418e5231b2298c48517ed115e24884568a2f34445768e430e3e1fdc2f787ed128d133e6078330893b359c6888d7b08562bb43a686488773200c37383b8892b21841598a7c892705a411e86cc813f027c15b849d019511b62c6811884ff359c68883a31ade2bb420a827f16de12446b38a2f16de115e44a87ce87db16dc0de83ec88ab359c0878d6f04fe10545178b6f04462922225c5af167110d65798151029e1bdc33443fd932e0fb634c8516879b08044f443b98efa06cc24343b79716193a1bcc0e706c509be1378624863f30b4516831e831310d4283411b83123a7a059c0b3023620b4415842c86830b5c37a821e819322fc52880c8862f3c5c2d6430988b60b32042c1b105ea180c2c7808503620bd40b8830914ca305217ec95b03620e641cb8c1a8553182c2f54297852e0aa4377891f08290b4672b85e915e1078e33c81e2858728645fc427985ea09e2154c2a7052d0a7e1008380853b07bc4f542979af6360c5b789b9145d0a4e0fc8982833f067c112428b95ee25e4384424595ee25bc55a8ad0841f2bdc55a895d0d15081e107831d040d07061ad8930834f13dc381419f86de283a0c8cc9b11e610520c4c3ed055104d63af89ea81eb250454289f681d3040c487844a815303441df409d88ae0e8a040c9f111b100c625c854080572bcc0158031010200c404e8af100b62bb40e0858f15e623ac2c1873f02da018c2db802b12b213540748a7b07fa037425d85f306822a241818171048a229c112889b01360a4c546409d80621044015408195ee2b2c14e4031899a00c457680a9013a0204107812b0352163c0f3816700c616ec2be83cd172e1a6204ec0a900622bb40e085bb013a2004579802b12de2b2c0d4858f165e16640d38021025225f425d8a82816f007c14b40a9813a00c45768af115122bcc565802b12de27c42d8803115da06a40e0858f015225dc05b86f90cb102de2c7802b0bce0a7a054c0dd0cb1027657b803115da18cc235405789c6133c4b340318062034418e8613063a03440cb802b0062018c18e84cd08da04d2018c1bd016e2bcc565887303220c5c0158af113e225bc46d828b084e25dc26680310032007c010823b013a04a43b780a9164203d4161806505a2012c5308867033e0e241bc86dc806306440c485b1037a02dc5798acb062e00ac57889f112de236c145842712ee015c1618031031216c446a4057832206f434f40318256015c01880f88323326c4b288f3016e2bcc0158af1084e321c0df87130a5227c44b78acb11b60a2c4bb81c1100213344398e991e2235ec4918671156a179c22a89e50bfe06f476686b70b12219c05e87d71e423cfc68884530b620f5c32081911b060cec2da84c305fa0b0c63487cf076e0d8c269854f1d3e14c47258e430b1a0d741dc42fd92ca06fc38989230a5234441eb8191067616d42d88f3f15e2197472b802b07ba2984721875d13da0bf424a8492877301141dc4495892a1f3a320c8bd14e611942b788b717dd17fe18e8af3016e2b2c015896f0bce2bc44f888db051625dc26685b10bfd0ede6888d7b00561c5c694881d18160da41db86af0f760eea17ece5715e219744b281bf0e26248c294873b0e86130c68883d7032227b46bd8d8308a63c843388f110056153c2498e9f1d763af4298899f1c960d8c38b8d29103a302c17e463b94d624022ffc8b7032e23e222ac40515e602dc5788acb005610cc4b785e713e2236c145897711561154515456b87a60f44265446d896e11b450e445997ca1d7222bc9330bbd02de57b840515ee17c431980b688ab133c308845708b211542b58a8d0256172a0dfc10f126606fa2fcc4530b51168678a85a08b6b395c578865d0e8508a672182288a9f15847578a810a9e1d9c54a84fb171a09ac79b864709ed0cf619e87688b5b)) (q (ReplayFast.packedGroup 6 0x108e41f82f713d50a7e579829f08462b2c2e08af688470eac14f43e39d5612144df429f977618d414f84d509690f466938aef15da344434a85250ec5070e0e281c30d01094656b851f04a10a7e721802b1a4e19c46bd800b15e62b2c6d283350ff618d474c8f111d9a2bbc242829f15e2395c32e88db0e863c84229807f05f606c43378c9b01a21dc4379806b155a2f943ae838f034e2a543238ab50a2901fe578865d1c86349c6bd800b066a395c3a181f91d323b345778aed1a221a5437285250e262ab423c8be516de01fa193c7711a4e2bbc5768d110d2a300c23c429f95e62b2c31a829f038a070c1e6429f95ae11ec1cf82f718310a6e6938d1115de2bb434a8d7b159a321c342888308450a1654a81a79502069a131c2f7037a16c41a58399072e034443f83be848b0344538420597ee2b642ce41fd95e6275c4b180d1063a1d320e6caad050903a605085d30bfa03a20d2caf712de11aa0b6ceab1576013438c412795f23962089ce990e6500ae0158af280ff1d740b6402b92862bdc3fd8113156a25bc068831d005601fc57889f111b60f7426681a50c6a17fc051821b11b2049a0d2c0d1063a06f40158486824f0bdc5698753133503362d0845309f101fe01581bd00fe12dc18e80d10c26049c066839f15ae31c2093c07f01a20c7430985b7037a07f44a18af70ff6044c015829b099a049c2ff82f7048a266a093c4b708f62ec41e880af024e067a089c02b0756044a09ece5715e2140c16e8ecd090a3aac721865d03f20cd43a185df1576111c5408be5034e1d74193411380fe034418e802b07ba044c4a981a50399044e14f8d1102262bc44a18af70ff6034418e82630c6a081403f8d290ce235ec005802b1b4a390c19a81131cae2bc432e87431d56121414c894315ee0e8c3898aad17ca27b434f85251d9a133479087fb01a20c743ae87330c8e22b454a8b6f05ee180c09e847913362a8412d830b043215bc621862115a1098e01580d1063a06f424341cd839a3052102ce9912c62e844eb86210e9904f67668f111d56121472b807f1a5219c46bd800b0056369472183350e862aec54080d1063a250c266845305ee16a44cd84fb0e0613dc35785a1134a3abc5e888ad16de11e43c785ef0c06096c131830b1339044e2db81bd00fe07f4068831d08be1bc425b80630056024456b847715da0a6c1bb8a57092e1334102830f02260e5434c8a3d11b60f8c5da804b127e04f44e188ff138a278c1c54477896e184c4a984e909ce1e5403a836b13d2276423b407f80fe2bca32ccbf3051e19a20a4c8090d061a9a09dcaf7156a196203fc4cd037a0c740a4806300fe00ac17b88970c5e03444cd84b7092e16c4134825b047a08fc34c8521131a04ec0cb8a7117320e9c20b88ce80ff16c40bf807f14bd09161318269047a0f3402a899c82db22b44f687408293250c57b87fb02da2ad457888db13e225bc2d880d1063a06f401582f7112e266c31a85ff048a176c46c8a4f0c0e31a445b875280d319e40a480688ea70284131802f133905b63a9802b15da034418e895305f606f412d830b15da30940b68c148ea700ac1d584cd01a20c740de802b0ea611c41a88c708ea700ac068831d0ea60bdc4cd89430b623c8474c81bd1b4a22dc22987550b1e098c12d8a53061630523aaceab090a2bc432e8e571c8619c46bd81f90a960cd43a18abb1d9a1a5468883a30e262ab45f2875d13da191c3998a95115a0d1c5b781a708f23c440a38c268ea7034418e81bd0056121c4a18af70ff62a944b18c0912862bdc55289630c6a268c271862f0c6216c406886210ea60ddc299841714e11d4e4eb8af112862bdc4b186350c42034418e874c8dcf22b4373474d91b60ca636c837509761f120c9c75705ae236c19488bf13a60c540ef81930722279a3a4c9d708651d1e6d28b6e8e830ce45408bd10b06069a39fc2f503620ba20d3cb8d0b52069a399c4851d56110c3238a95068e2f4439946b19cae301436e417d921205f437786b08e6b2f443778b8a8e4f2a545e887268e332a043b3864709f62a5438c87028e673abc4d287210c6a1c7a27cc33d034f1abc27c81a68e6321d4558471f94ea1dac27d871f04d51c9e75787268e5326943904727934a0d1c390ca750ed613ec196871f89ee1c7635784528e331c1427b471196de1d04153426f900e09bc0ff4709952a1c165c686ae8a070b7428146f78e56140a37ac09d0e551bce31b872a854f038415389cb0c891bbe4848861170119b64ae80c710950d1639485310689128641785310cda1282373c443064d1b76578865d0d3d1b5672b8af117aa1af224fc64f0d910bfe24f8b2505fd046e72b811a8d9b396445646bd8cba110a35bc65d0cc1128674c8bd08673121424f429781c20c7a13fcd67052e09fa193c64715290bbe3df83391c9a0bba018c3270c3200c20d5c0170356128204ec1f9013a0a4a31bc77112ca18da27ccf3709f11abe79b8ba48d5b393444644fb9e7e13ea21fcf3f087d1586611856085ff0bfc2b044c38986158234fcc230ea51a5e17f87528d1b308c3aa449f85fe1d521ebc3d7093d19ee4a8849e8ccb1c744b946638e3a3a82330cbdd1d4103ae3038a2701d5150e38f82d083b31f440ec42978a860a5a305c5430c15136e01184da8cbf2afc57940b7803202da197ca0b01cd) (ReplayFast.packedGroup 6 0x1b1c4c489ab03361a1c0f587e70dda1c543ba8419020e043212dce571c8627b457883a30cba36943388d7b1d9a3a6439988ad1836096c1348b6f08061794185881a8243048462a81cb81760f9a0d9caf30e5e2bdc5658bbd036618d40698aed036201a42d7813b09c615dc1cf839d183506ce57980690e5e0ddc57b87fb15422ef40698aed0366138c27084df0f2212dc1fc80af08dd06ce31a80d315da06c4579872f0b5e15dc1ce839f15ee2b2c60d4177915a0f4a0b9c02b15de1d7c0688422828f35ec6938aef1a22051c4a740d98c9e127c19c829e81a7034c57980d915960eaa06cc0d30c6a0362069c0d300d2294431a8af300562bbc41f875f03962b2c3fd82f702e62ad43e9883506461b4c46980d113d60b9c0d981c50ea219f43c082e10faa0e320b9c0d315e6072c5658da500d22b145de872f090a3aac721802b1a4e24b46bd800b066a2a843fd82f715de1f6c790817302ee152448c8a41107e294434a8ecd15e6133450f8a130f22326c068824d0ee21bcc5788e57155a197446d862d0e862f9464389ed12c21a7c23c8b6f115a1ccc74c8c79042a012c2ca8775111e2012126c5af0cad073e12086b483971cbc57b41138b5e0312069caf302262b2c06986350a45044e069863501b32bdc126847c81a700ac57782c50ff6034c06c8ab5040d03660348aa115e62ef42428eab1c8600ac69386711af6002c5658da5066a1d5c3fd81cf190e1bd41498aad17ca21bc42082f7158a294457786951d9a036431a84d5096903662668f2119362584068847916de21a406c804b0cfa1dd409581130476172c42085af06ee2354299818b0c4220d4367838c82272bc472b86dd0cba236c45687331d32275c45f82150d8e2a8c0ef893905410366721886915e601a479084851d5600ac693867100162b2c6d2833510de294476680d91c8600ac693867100162bcc5658da5066a21bc06880691e4213342428eab11e6294457786950c6a3b343e88ad71a22051c1938c8716de1c5c56688690c9e099c19c8647152a0d1c39089a51d5e1b2474c89d7117e10ec23540d995e2395c36e865d11b622b463c811281a72bcc162806901a603640e542a1903e26a41c841cf910618520e5c02b15de1f7c3418ab50ff62a845628ac1177a29443ab863513920764359877f0396294401583f515dd072e09d838d14321b4c2a382a1060a23ea06cc069044e22ec1628af314a22ef4550802b15de1d2c0698ab50e9e390c69386711af6002c5658da5066a1fec3ab86950c6a3b344e481d91a22051c14c8c870dca1bd42928aad08f22f945b7886f10d2036452881ce81b304ec7908a07193623cc0688acd0c9e110c19c80d91d32127c2988a95068e1c842a087f71cb2236c1b6881681b3275c1c184770791034e0158aef01a61f7c3418af300d20b1479084851d561d3c7218d270ce235ec0058acb1b4a0cd452886950c6a3b341fa8c9b01a21dc437980d9155a2f9443781cb0b5e2b5c0eb41cb95e2395c39681cb13da3a64643869f0e66258424b42738b5e0ddc1394497935a22b21fac4cd0d06000c31a86110be2094457888db0e5a0e241c3868f11fe0d7c4da859b16a61b6c3bd40d395e601a41628f21090a3aac3a78e430056349c3388d7b00162b2c6d28335154229443ab8aef0d2a3b340e7849700562bbc57980690eae29441628aa1039e133479084851d561d3c7218d270ce235ec0058acb1b4a0cd434a86350fa22b5c68882990dca1bd42928aad08f22f945b7886f10d21a7c069872d01a211aa069cad7044e22ec3a78e431d9a2bcc74c8733115a396446d8389118e278c17b893115fe13fc06983f4892f2bc472b81f90e5a072c3a186e51d32321c3958aad15762f944f68733115a2dbc4b0847888ef275c360898887eb265c2ba41d7847e08f41fe41cf844e22ec31a8a7904a228e457881d7039e236c46389b50879036652887570d6a235c35981b301b10db656f88c6858b1cbc57b406995e601a45658bba80d30eac034429f8b06069a133c36d0cc907b672b88ac81170fd426540698c6a2bcc14f80690362163c5dd8acb01a213344ab857f08ee18d403481b10b1e2bcc14f8bbb12ae13341628af105f6275c46d80d112aa034417d802b15de05c411f823d04d2099c284850f06be02ec29d853f10a207ec2a4803d071207b411d808b08bd11de1f380bb15e9117e0c4810087a73aac2218561034e191c54a42c5899a1f42034cbbb0c6a0b142298f211c8600ac69386711af6002c688829915de2bb434a85df0e262ab439d8af3159636945f2886f1e223b3424280691d560f4c06885af15ae2bcc266863505ee08044cb845f01890f4e5788e570cba14944f684790d3e2dbc37381a6858b137425a4069890a114c7908e430056349c3388d7b0016344414c8aef15da1a542ef8713155a1cec5798acb1b4a2f9443787fb0c6a3c447668ab5040e326c47980d1064e01a414f8aed15e62ef406884cd159618d456b84770b5e2b5c55a802b15de1fec10382c50fa61d7c2118323038a28fa162c9f111b62b5c4eb8aef15f21cb442b83890aea16045c7868f0fbe21440d9899707a61a9c4c084d9124a265405a870f058a2d32034cb6f15e2395c43488ad0cba110c34681a7152a2fdc33083d5159a01a4643447795e611ae17b8201132e177422fc23d12a9))))) (q (q (q (ReplayFast.packedGroup 6 0xc17d84851d563b345778da517ca27b434f81271d321ccc4568b6f19361dc40a18c8713c215140f18d130a4a11e43c785ef10e2176460a804b047622620a1cc9b0ee2349c57789610125049e2428eab15e2197472b8e431a4e19c46bd800b0dea248c39d874317ca27b434f87fb15e60a2c55088f311b63b3457789d7117e258c5d083af06821b644e9862115662abc5048c9b190e2dcc25d81930ee226c40498d1316de22b42218647152a0d1c38f89a51d5e19841ea8acd0bde13945b08a4d17ae106203ac01915e2197472b8e430056349c3388d7b0016001c37a89230e761d0c4798af311b61cbc79087fb0006121475580691d9a2bbc03a8da51122019c47780410f5e3a646438d13157601c454a86470eba30b464d85ac80eb0064578865d1cae390c0158d270ce235ec00586f512461cec3a1872f1e4212147558ecd00ea00645788003099a2cbc2c780d115e6236c39780070ff60bec03489d712c62e8436c8621097602840c48a470a0e0dfc20d810100862d8203acbe51d321d7455d8647152a01c67888453034d006639780070ff6000c17d806915e600ac577837701a20064033807515420a2c038873112f61692038c06715de1fec44887af03622dcc1bb84b7024e16bc2c788d501a6062c5a58071028501d60d8802b15de163c26681db008201d20a1cb1503e5049e05586b916e9024e2d6891f08f1006604984b7000613a406880070ff606c417d8069099a2b5c00c8171079a31c443f849314b2049c191818b108a04ac02c8598803312dc00c8b7500e2034a093cad7099a06c41e6887f02be3052069c4cd096e0ddc2d7891b0c4e11ba049c4b7000613a406883770b5e06c417d8af30122163c266849515ae0e540ed863100ea278430181711112141c6388537110a0d7c188890f0206239c1fb84ca80eb13345978ad70b1e024425b84e901a20bec5b98b15061e27a45a7816718d21f1420784a31109001e3978af6800700ac69386711af6002c0348e4315e62bbc5768d110d2a0a642ef872b155a1cec06987fb00ea18cc318862f00060b3c16f88730f7216f46438c9b02b223cc288871710de0d8c0bb8092800701d4317863101a618cc01580691b4a000c6938d1105322bbc57686950bbe1cac5568be51c8619c46bd852508f22dbc4348af31e421fec145874b1542002c39d886f04da12147558ecd099a326c47981470c9e199434b8647152a0d1c38f89a51d5e127c3318e9907aa275c4b18ba10b5e0ddc5598aaf072a064c00387228007390c0158d270ce235ec0058d1105322bbc57686950bbe1cac556873b1b4a2f9443780750c5e18c406986330ff62bcc136848500d23b347888f2108a6133464d80d1064e2dbc434816d02763a6425b85af06ee275c5d083950c422acc557824d123a11bc003853f0286062c05a80ab07a615242e588ad0006016472c84c711b6126c21740939c8621a4790848500d23b345798f1108a613340b6813b1d3212dc2d7837717421f141ca8621049a14dc2e58059173101d606987fb15da01a4579802b15de024c43985bd0e5e05dc397802b15de2bcc0348aed01a6024c7908d271a220a6434a85df0e562ab43fd87b9190e05642888e430ce235ec64d88f30e2e0d8c434800b0e7621bc531889104da12147668f110122114c266816d02763a6456b84b70b5e0ddc552896317420e545638621155e01d448e846f060e068c0c580b5000e265c21783d30aea210409388ac82ef0a2c59e40938e5e00ac6938d1105322bbc57686950bbe1cac5568da517ca390c3388d7b0126149423c8b6f10d23c84005873b10de034c3fd84851d5601a47668af3193623cc06881470c9e199434b8647152a0d1c38f89a51d5e127c3318e9907aa2e8456b807505ee08040b9c99705c5024e7908e430056349c3388d7b0016344414c8aef15da1a542ef872b155a1cec6d28be510de034c3fd8af304da12140348ecd1e22024422984cd0e5e024c6938d1105322bbc57686950bbe149423c409396de21a40b68e99174203443108ab3155e04ec56b85af06ee093403a8395060e14dc0d18007132e0f4c174809308f622b41798103121e15ac72c413b9c862bc472b865d02ed01d631084cd15ae12dc2d78377123a11bc03a80af07f9034e3978af680d3034c57680690c6a2bcc09d8acb01a211ca09dcb8915ed043657b85f504821782083c6350486219435a406981a62bb40d8802b00d218d45798aef0e5e2bdc5658bbd0ff6041c55a8207027605cc27181d8820f06cc72b8e4315e61cbc57b8acb1b4a00ac69380d31a262bc41d1872b155a2f944f6865d0ce235ec00583350e8614947908aed036218d47668aef1d56121434f810710e211e45b788ad0e663a642c784cd11a203442bf83e701762bd2083c1b315e200ac579872f15ee2b2c069806915da06c417d863515de0344469810d020e16440d784df033506be034802b15de2bcc0698aed05f606c43978af703662bc406886351596234c08681070b2204840cdcaed05f609f40d78c1a821b18d40698aed05f62bcc3978af7159606c417481b315e21974721802b1a4e19c46bd800b1b4a0cd472b87431d56344c1d1872b155a2f944f684850d3e1494790825b001a003c00881b4820f18d403588db15422b145608bbd15da275c45f818f042a2f5c30e861b1276) (q (ReplayFast.packedGroup 6 0x56637f8674828f236c4ea82aa820b0cb431a826a81fb0b6c16b40db86220cda05bcbd5012f127c2f68bd080eb24fc0cf404195e219747218e570e7630b43a1875d098603f201dc8ad15e2197455d875d105e1c9a01cca51118d00ae74c8bd10689000e0018a57005601d45788003016e036c60680d1126900ae5788003016e2bcc03a8acb01b6012417d802b15de200444880670f5e17dc0d88597139a129c068892106a22ebc048809712b60d2c16a863105b20b3c2d1803b11b6068c112804103f628f41ff877506020194082860d0072051a07ec82f152a036206dc72f00ea02dc5798acb01fa258c0158aef15da21cc40080030b7a1bfc37e80b901b503f64d3800280ff01fc5b740758006295c068872f000601d457680fd01b6000c266835102b218d454b8201132d05665798003016e00ac57784cd0b1a0d741a88af1094e07d417b860304021cf4569804503f6172c0b4851281b713342c68351137603e4523827502de036c53741478b1a0d74253803f0796236c49f86da81fb000c1cc839701fa18d417b887f0287068c0b941279cae3b345b78c050d6201c454a882f0daa0f445c540fd80ea2bb407e8127028e000c05b802b15de2bc457981f50285049e09380fd000602dc0158aef00ea2bb45788af303ea050a0a3c003072e070a0a1c2f701420ed2093c633168503f6001839707322da407cc201062501d603a800306ba129c49840978732129c4908381012e040409589d916a101d600180b715e603f45788127016e000c0688075028e056431a862f0c62000c05b80d100ea049c5798963154a012417d84a70ada15cc3fd8341041e302420c80f906ca188447a84170702050c1bf41598c5e18c431a80d1016e2bcc4b18aa50006165c02482fb094e1fec1a08c09099a2bf407c8621131a1104218841718a609dc1e1414785fa000a0a1c17b07d1049e00184cd18e503f64b18aa50ff60e4a06ccf2100e101d631981b1057a01d205bcaf709ba18cc20286110501022e5768d110f9901fe6bd847880eb18cc12740698316235202bc9290b0d013e19184c70f8a01642aa402f98060a9a005c58f02e20f844444003805e0bec39780030116002c0688af312de01a403384cd0362163c0ed88dd141a2dcc05b81a50bce2cbc600402f8006022c005802f01a22bcc4b7804f005e02c2027caf113e21044213897712620d6c17b82350716136c1bf402f9c8600ac69380030116002c64d87710dee344460186f315de2bb434a867b0e76298c790872f11e620040348ecd15e635ec3388891156a069410787b9064e1f5c7888e99190e30b43a784530e2e21bc1b18869009a1d044568e5901420bdc0158aef15e6000c045800b14c6200455a88910fae01a457688730b7a1bfc37e896f10fa015c2f387b90efa034446d89f1086625dc1c4878b15a600bc2e58ad50b2218ea005c3ab0056000c579808b12de013c2c780690ff613340d881db05260bec2298ab50436369472188f301a201fc0d280d3001627c405188d90779002e64d8aef15e23964005883f0fa630c42a3400b9a4e1cac5568be513da083c74c8af3034a3c4434586711af6002c19a886f15de081c7908ecd0e9e2ffc3a088ad16de01d464388190b9e293a069c12b02521aea03fc633039d013e7218da50056349c3388d7b00160cd4688829915de2bb434a85df0e562ab45f2886f08a62bcc001808b12de01a43fd84cd156a3c847668c9b11e60c9c5b7886900fe36940158d271a220a645778aed0d2a177c3958aad17ca390c3388d7b19360c9c5b7886911e6002c19a886f08a601a4579800301163c84766863301a63c4406c874901463a64643804d159a193c24f83390a622a0454a8767171a1abc21f826b009e3ccc452854104a20f5206cc63304a22bc203fc1a5041e1a2c7888e9900fe01342d780d9159a0a6c6438591131a20641d085471322293a069c63300562bbc576808b0ff6000c55a820715e625bc0348aa114a203f450c8a130a92034c46d89f107120e1c11388c304a210f2069c63304a22bc2049cad70bb9022e57b863309ba090424c40758526349c57789b10125006657989f111b6275c4ac86d880072bcc0458af111b6000c03a80690032034c033880101a20bec015861f011e2bbc44880410f5e08d40b281b509b625d2069c3ab000500660158aef15da3b3472180030116395c578865d0e5e1a5403a81f90dca349c68885250dea19ec294873b0e8601a479080d307561df4579826d11b6121475580191122010464381590a2227b434f8071152a191c3ae8e99154a258c4e98ba1158e20b4557830881a7000c03a802b15da2bbc034872f15e6006414583ab11222cf43d7408b8f42000a03acaf709ba149a00cc2430ff62bdc2028248800f13341bb85af072a024425b80d101a60934183812b00b214dc0c08311110a040c487808a800700ac69386711af6002c2428eab00d2390c7668af315de000c17d80070ff63c84397801915e2395c32e88db11e6034437a89230e761d0c03a81271122019c47780410f5e3a646438b731a262aec64d8143185a27b439988ad06c61c5c2f788710142176460a8021047604a45db8389116a22ec5b14127800e1fec397806915e601d4145801915e2197472b8e430056349c3388d7b00161bd4491873b0e86034447988db1e42) (ReplayFast.packedGroup 6 0x1d1a059c0411c8607e40018d67052a14a402786e5088e1cec57989d711b6035c528818f00ae2bbc34a80c9190e349c4b080e1185a21bc55a82f712c603440508ab70256194409888f31936085449c874b035a0c5445f865d1d9a1cbc7558f2115662abc434869f022e2ad4755804101ae294457988db13ae063c00182f70192258c06880a1156e04ac3288e4303f2359c14a8529009e1b94223873b00ae2bbc34a8c871a4e25840708c2d10de1974434869f11e6326c3a582151d9a1cbc79084bb122a242c4888e57063602cc45688491af6110c6d280e7105e2e2c54a83d5068e1adc0a28eaf0c6a1ca208bc5d70db236941d58635158235ec22d817703de039c44786ed17161e8c32786bd1a2220bc1988a950d6e0d1c0cd40d78082013c64d81f90006359c3728aef0d2a349c57988db13ae035c0378da507560a9c6bd8c030ffe34445b7858f1b1e364402b8a4706c1035e3108ab50e5e010402784cd08a63c4472181f90006359c14a85290dca111c39d8aef0d2a349c57988db12c63b347908ab3155e035c6d28acb181a22444e98c87034a25840c580e1034e247437d88690275035e2298e431e422f944378869000e04ea037c8f319362bbc34a81f90dca349c57988db12c6000c6b38ab3155e2b2c606889113a6321c0d28961105a208c070806e80af24b444a8856809f06f4579896311b6275c06882f70c420c740278af313ae258c5658328809f225c31a83288083013c02b80410b6206f417b872f0c42034444b83bf08e20c1c31a862f10fe13341a085b9082e02841864041808218d406b81c50732255c2c640d7808218d402b80d105ee0d4443f81428083013c17b872f0682035c06e8041025602841864041894e010402780571b4a349c57786950006359c16e872f0682321c149844717ca035c06e8c9b11e6258415383ab1af61b7c33380e7033a013c397834115e6035c06e800315de2e9c5878c871936359c4798057075635ec0738da51a4e0b7414986df088e2f9434a8961054e199c4b184cd00823b3455a8eab1e4218840ad8117044a2e046278b8b1cae1ab409386d50ac205142a189351a2106763978341190e2bcc4b18ecd0006359c55a8eab1e422e9c5e7865117161ab409386bd0d2e051452b82d1126a34420a2c6b7040a2a541a383e30e3d045e0ad804f0e5e0d046438aef15e62e9c64d80031ace23cc02b83ab1af6039c6d28d2705ba0a4c36f844717ca1a544b082a70cce258c26680410c9a3b3455a8eab1e42123c0a2836f15de1a3c3ef86211b1e3644158882310420b3421685b307b20c1c299862f022e12c4195414597161ab434f8127088620bc52b8a951cae0d1c38f89a51d5e19840a28542824f2f541778e570726344206bcaf312c6275c16b405795e6258c565804f0e5e2e9c4b68a09140e2f6a027c04f0c422bcc4b18acb181a015c577889101a2163426682f715662abc58788db0d56035c1d683b1008a11b206bc9d308b626340d2859f0ec201944248739000203e2037cd7b1b220de202bc0d1058e0b3c5878374809f098c1498da50006359c1318d2705ba295c223849117ca13343978ab51d563c8406883ab1af61ffc03740418006359c579896300822a7c02b82631a4e0b7453484cd009e36943978ab51d563c840fc89d711b61b9406b844707562f942488d7b0ffe01be2c6848504020d4463980f9148e265c0938399006a2e0202bc04f1cae01046d28a9f08a63c44579896314d22a6476680031ace1cbc55a8f211566188472181f913ae236c0fe829513a60a4c22383ab17ca12446bd89ed0ffe04ec5b7898503be19aa027caf312c629a426686210b5e313c48e824d031614ec4eb88db03fa035c52286d915de249c494837f009e10b2020caf312c61334310804100b62474577818b11221df402b83f28083303464381f90006359c14a8529155e2acc579896314d22a642668a9f035e114c78886071d9a0bdc3978ab51e422e9c3108e5700820c6405082d700ce216c6888c9b15d60e8c0c888f3088e069c19d85b500de2b0c2c68701067e3132037ce4303fa27b469387bf027501066068c8703f2181c0018d670c4201040378aef0d2a349c372819d12c203820cecc0d190e1884303804100de349c4b086210c0e3034020806f15de1a540018d6703f20a5404e8447063e06720d7caf30abe236c4e941a79ace30b422b831e80df034400182f7058e0b3c16c806f06e906760018d67181a321c0fc8295013a111c294833b0b6a2a7c020858d15e6258c53484cd0c0e2b0c55a80d11d9a0bdc3978eab1e42121455d8071152a20bc26989d711e60b5c64d833f0f7e3134688804507820672020cc0d190e07e40018d67052a14a454f8af312c629a454c8ecd0e5e2ad47558ab3155e18844eb88db03fa0b5c4e98c9b1a4e0a4c42f855f034a23cc4d88447090a208c0708d910081069657786ab0efa0c220d1cd6712ca0a543b884471a4e2bbc5768d110d2a300c14b403b9cae00ea0cdc3e30e41064e1d187ff0006359a0c0c54b0a5219c46b382948077390c3a1803a80ff114c7888f211c8621bc55d8a810ece13ec08284f70d5e2e3454a882f0eba0134058807e82f723cc5c38c9b000609fa0bbc4c514a22bfa0b9c3231122266a0b6caed0ba206d20b2c9e301ae0efa0afc4530d5d022e693808b15dd))) (q (q (ReplayFast.packedGroup 6 0x2a617b81bd1a7634f41098aed0fe61fbc54c8a930aca2bc402d80a880c31fbc69d8d3d04262bb43f98963048600dc3458a991526176c07b823f047a1a642db898d037a275c0b280c50c6218bc0d7806103e221fc1b9867709e614ba0d7c6990b6e34f469d821d04460ddc1648395095d05962b288db0db103de1098aed0fde34ec69e87f30486258c01b868b15262a64578856511b6275c36c409d8486258c01b868b15262a6402d8af10aca0fca042c607013a090c1208af712c6021204ec0f7013a250c57b40f7837a01da04ec94312c6181c047c80b010b00dc345407785ee02a2020c4370d1500e60018bbb0f1e02842f782f7009e180c1d380411422100c20381b50d2a2bbc57984090b3601c401c40418f1e000c05085ef15e62eec4d382f7009e180c69e8d3b06be0d541ad85c9043208ec020800d038a107c01b869515de088c10e80770fda000c17b80a1009e0d541ad8219008208ec2e4835f0f1e17bc57989a70c060e9c46d838915fe21444f189e1145622d407b8409080a26cc013803909da18d462a407795e205941cf85b716f613b403b8287035e0acc20488f9121e18c41f6403995ee00dc00189a705ee02840278af300720d7c1aa835b0b92086411d8041038a107c34a87ed15de06bc0b288db0712214457f89e313c203dc013840a80732bdc01c80851af63c4400189a71c860bdc050804f0122180c3c785ef074e2c246b382dd0a0634f469d8e991d9a2bcc4978a110946101c0b687f10d2a1fb45e78aef0af6084c10e873b1a22023c46d8af11cb2251c1f687430c62147404e85250ffe069c4f68bff1e42051a0d7c4ed0bb61e0a0b2c1c5083e1fb434a8aef15e216dc1cf80611486171417b8165176a2ecc57f416595e2071420f86950fda2bbc2db806103762ed4521804b178101062e489d90081023e201800305ee028402785c913b2205402e878d063a211c2318374810b000c17b80a1009e180c3c785ef074e2bcc0478235016205b41238af10d2a2884621835b11b62bbc20189d9125e20542e483248073000c4d382f70142013c301878f0bde0e9c5798af7010a10246218039099a16bc00182f70142013c56b85c90c061e3c2f783a7035d00e65158a1104322bc41aa823b11b6172402081c5083e1fc43f68038810b2bdc01b80030c06028417b85d504862034407880b010a2c7c2ab86950a0a2bbc49781bd02c906be2048c431422086427f8041073e26320ceca510e5904d60f781348337303c5b7418f8c6a061e26b88d082ef171c0f34015801a00544ef41759af62f3c58940498096012463c416b8ebe213c41c40e181c2069a0a6c5b30aed02b6056813f029a2c020aecaf7006e252a005ca650015056e001823d05ee05a43c141479d56191c2428abb0509042e57b8a9f12d22a72044caf7101600dc4b18acb0ba9021e5768597049501e6579808709c6022400182f70b5e0ddc2e18a6d00f20572044c2d305b2021c27185af0aee0e7c1ce887e810f2b2c01b880b18ae021c57788910142000c17b8b41138e252c16c8235047a0b4c11f897912f61e1c04483e504562ae40894089806e1d840448bcc80fb01f403c8286811305d415a408795e6000c17b80a102fe16ec1bb808909c6170c1f48087052208fc11e82d9021502261bb880b00062b2c17b8147014205fc2dd8237011a14bc27084df028e2b2c40582370b76000c050817f138e020c165823f036d020e0418088828f0ddc001817f0b761dec295814715962bca0a3c4e30142202c01b8c5705ee02320a2c87f13f207ea0a1c3ef07e20aea087c0d1028500be0878aef1a4e1a54017413d93c222d209dc7c5044900de3108ab5006e2bc40034127852a111c2bd8c4b0bbd045e44a8186814f141c001820b06aa21fa020c87f014d00de0208ab50c4200da06bcaed02d606c4301867f0113022414340b3825e128c08040378006028457681b105ee021430185d9083e163c0b8887f050e010c61780370c5101fe31782be8083010455a8621099a15bc1ee874501a20c74100837f1882065c14140718c6a2b2c370406f899a15ba033c92d112a2f3c1c486830fbe2faa020cab50c42001c0598621156a1cbc766804115de1a5464d877101ae321c0018d671a4e0b74223896101c20c7c0378a511d323aac2428e430a061cec4378abb0cba01fc06888f315e60bdc7908ab3155e2e9c72b89ed0e6622b415387bf1b4a344456588910efa019c43681470dd621ec3cf8b1b02ee131452d86e3143d01be74c8eab090a390c0018d671a4e0b7422385030e7621bc55d8f2100e201bc41440d781662bbc34a8d2700823a6457980031ace1cbc7908ab50c421ee46d280d70006359c64d877115e62bbc3dc83ab1af61ffc69382dd088e36945f280b313c219e42818e430e76197403f8ab50082121474c8ecd0e5e3aac790874b14a217a432983e517e62dbc32c85eb0c6a00ea06bcf1108a6001c09e40b38082269a03fc8db15e501be00182f70142013c2668d671a4e0b7422385031c861cec2428e991d5616bc1268ad70a761724037823f03ae21fc320899705b201542258da5170234445f2852500fd01be00182f70142013c3c184f5131a080434c404f847a2ea2020c00300822bcc4eb88db01ae29440c780570192321c0278aef0d2a07e43728d271ace258407080b300de) (ReplayFast.packedGroup 6 0x163c069896a81c3359c07042359a2200ba119cd2715de26c413f4105820a1cbc27b407980f22bda047c08f15ed01060208af6806f00dc57b41a5834a2bda116c66d15ed028e0518af68447192457b421d87722bda10dc42715ed08663bb8af684271ee457b42118f0a2bda107c28f15ed081e3508af6840b176c57b41fd98862bda0fbc89f15ed07d63558af682ab055457b41f38e962bda0f8c6bf15ed07ae4a28af683d3185c57b41e78c0a2bda0f1c85515ed076e28c8af683b310cc57b400980122bda0ebc43715ed073e4bc8af68397281c57b41c795262bda0e1c97b15ed06ee54c8af6836f29dc57b41b3901a2bda0cbc80f15ed061e4b18af682ef282457b4175958a2bda0b9cac115ed0596094812b1899038e52880e2827f161456a405195de1d7c028410d93c623644f985be81ef012c342877481c71a0c21d4045961a011206acaed10f21082065c0dd17e603160958a0081872bb457786951a4e34440608da50df2326c64388f30f7d03065768d11193600ba022c045158603da016caf10b5e00b2056c58f02e21f8c44440a985ee1404282835310fe26bc0fd4087993623cc0df408581a2065a038caed042205da00ac323112231c2009caf10cba395c7218eab13da121434f400b95e6002c0098acb0e5e2bda009c015010a01c4577869515da06c400980a9036902160388aef0d2a2bb400580c1031d005600a8e431612000c6b385031b4a0cd40438af10cba395c3a1800b010a1cbc0388aef0d2a3a646898aed11420b7431a878f1e423b341d1844717ca27b43ae80ad115a03442398174815b01c4577869515da21c400586350bde1e3c19c873303b208ec60a40a980e22bbc34a8aed0362002c31a800f1835021e0388aef0d2a2bb400581b10c6a004c089800f002e306a042c07115de1a54576800b0362004c31a841f0b1e1a4c2bc857f01a2072c57a407180e2250c57b4071801601c45658af280e3002c31a86e0802b02140058635002a021c34a865515dd0056042800b15e61cbc57b8acb002618d41c0801500e217ca00ac00b0c6a2bbc34a895b15d9004e005863500260052042c1b1037a07a45774071801618d469d80d50ff207dc243403992aa2bda018c07115ed002e397803115de1a54036800b15e600e45728af701522bc454f808511c623940204085807200c4577869515e6087c57685d9142a0122005caf700622bbc34a8aed0362002c06889d0801702b4042803115de1a5457681b100060bd406180d105c62bb40b88af703620bd40ae808f09c6181c00540c3815a2bdc01b85d4815b2bdc01c896315e502160548af100622bbc34a80391a7a34ec3f387eb04822bdc042824115ee00dc1218ae515a22bcc54c8a930aca06ba042c08512c62bca042c24115ee00dc04284e3047e08f41218aed0d1605c42c781b5151602ec0c340a980622bbc34a8aed036202a411e823f0d32112a054c03115de1a54576800305ea02845ce409d9e22033204dc03715ed026612080c515ed01b6050800315da0bd42e88603009e02640da4039807200c457780a100061a5457682f500da2e74027823f02d901b604d806d00622bbc34a8aed00061cbc062820a80db01b42028af680db02b4050800300622bbc34a8aed05ea08b469e8d3b0466027412085f500fe0aa4251806c813b02a404d8c5d07560272056caf70c660432036c8590892038c0368218813b026c05480c500622bbc34a8aed05ea08b469e8d3b046600dc62e85d5101e02b430386010bfa268c3c081b101960272056c0a901363174062803115de1a545768d3d1a7602b4050803115de1a5457682f500060a34054809b18ba08b469e8d3b046601b415b8449121e18c40688278815b086432186d100622bbc34a8aed1a760bd400180a10512071c450878f051a214c4ff8d3d046617bc03f83a700060a342248a11094612ac1a684330b922bc417581730b5e02b4217818b018502760188aef0d2a34f469d823315da06c417a843512e2027417440cb921e18c417440c5848600dc2ea40a98142000c0188aef0d2a2bb417a8b9d009e08fc0b6409b88122bcc4b78af70c660432042caf7048600dc304406192de2bda018c061010a128c254800301420bdc0de8d3d1a7608741118943063a034457b809b006202a411e894315ee0184100831d010a12ac0de887f188201740768a3d073e2bc42198038815301dc1768631160217f41468037101604fc4408b0b09c615ba018c403069a03a43188030813734f469d821d044617bc3c7821906fe1e3425c809a813b18c44e2408580c20214050878f0bde0e9c23480390382100c22e82190b921e32042c00301420bdc027406195e60214318862f1a76084c576806112862bdc20482f7037a34f43f986950fde0c74068809d077e090c11e823f006e302454c8a93015200840628565035d031657880630d3212dc2ac40a99a7634f410e82230bde1e3c10c837f0137026c3c68489015612c406582b31601027603089430812027404282d912862bdc0548164813b023c57b40859a76084c576894315ee0bdc0de8d3d0fe61fbc18e80d10dc202741764061810a03144a18060818b2bdc31982410bc10186062806102c906be4eb88db0db105964b181bd04262bb43ec807681ef163462640c580c2258c0de80a9011e01da020c0370081)) (q (ReplayFast.packedGroup 6 0x94413683dd06fe25c206ac0d101420f7403082bd05ee0c74027864b0822086c0ec860f116a07041bf40af81aa2bc4588839d059a00dc15e82e9040e12dc0318071063a287405a80af03721a6411c848b059e20c423a812c81ab016c03882cd006e0af417481c3039e1e9c07182e101aa321c688814b1a5214940018d6705320a541d184471d9a19740448e991c86049415e8071059a00dc17481c3039e1e9c001805b01c60b8406a8c871ace344414c829509fa390c1d184470e76052c69485251d9a19744798089090a3aac74c812d193606440d3886f1576055448b8e5713da04744568f2105d9055602d8071059a00dc15e82e90142294446d867d081220ec3014125859e359c6888299052a13f439d8d2911e612147558c9b032204740d3886910de1a7c0b2411d9a220a4206aca51057a1be44f0868501aa0824200811d0259038e03882cd006e0af417482e10812038c37c821313c20c740398689010a2dd460a40e385c204940d483030b6201c41668037057a0ba40e181cf0f4e0b84044840900b6294405088db0296038c02d88db03520c0c52880a1057a1bfc096867d063a01941cd81d50cb6278c0b440e385aa0b3c62b81db02aa062c10181d509ce196c0a08a111436128c1af80e3118e08ec18e86390c3218343bc4125824a061427081aa824b2bc4588839d146a04920b4c11d11fd05960ed8f2103160bb437881ec82970b3401b82bd05d207cc0ac82ce80e32bb405e8070824b0c0c57889cf00f22c5425b830e80e32bb41668037057a01c40c382d113ae07ac27182d707420492038c2cd006e0af403682e905c210240384073896e232a038c00301422bb40d483030f3230942c781710c0623e444083a7041a12a425188a90bf6284403885a709de12e42bf814b00e5031615e80ad03fa081202dc2bd134e00dc16682d109c616342d8898d07ba269c01b82cd057a061c15d860705a2138c044858d0742059402d89e307520a2c28480af02d1016e15e89a7030e078402d8af10d360be406880c485f30af44d3818701120f74166803705a2138c15d86070b1a05941d082f5044a02ac4eb828a8563129c15842f5804200741ac846c856310240c3835680573a6405b8bd50a62130401582b08507110c141428d8e5e0a3204dc72f013501e6397807881131cbc044408f8e5e023a0a3c72f028d0276397809c82171cbc08540418e5e010201bc72f006d069639781a480771cbc01d40318e5e00c206cc72f01b1033639780cc85e71cbc38f42ef8e5e0f4a176c72f0e65092e397824a845b1cbc11640a38e5e028a111c72f04450ba639785d4843b1cbc10e42e78e5e197c57b421b8e5e086a10cc72f0431084e397821284231cbc108420f8e5e083a103c72f040d0816397820485c31cbc62f42df8e5e31f20aec72f02b90b6e39783b315ed07f639781fc83ef1cbc0fb41f58e5e07d205cc72f01710556397815483e71cbc0f941f18e5e07c210fc72f043d00e6397803883d71cbc0f541e98e5e07a20f3c72f03cd078e39781e285ab1cbc62d42d18e5e18220edc72f03b50b3e397895e83b31cbc0ec40098e5e00220ebc72f03ad073e39781ce83971cbc0e541c78e5e071a030c72f00c1070e39781c283771cbc0dd41b78e5e06da0d9c72f03650b3639783ce832f1cbc0cb41878e5e061a0bbc72f02ed0b263978aa6858f1cbc35442c58e5e1a8a0bac72f02e905ce3978172857f1cbc5de8af6857b1cbc27842bb8e5e1a2a15bca1108920d7c4f182f0856b02ec5ae428385fe0a0a158c347026d05e60438b12826f29d43b5871d0209045e09b8179022d04de6438c9b1a4e0dec09b8a0284ef359c3ff8277054e363c6c8878f1142214a120ce5715e2390c32e88ad048109ce18b86ae819f033c548426984e62bc2133ceab15e2197472b8e43115a09a41448266814b359c05284ce849f35ec24e8e431ace1fdc377824e82fb359c221817d0cc9099e54a815e848f000c6b3826682cf359c1978247115a1cd405b40f38b1e2a3c0b380f2846b08d457642ab9af6349c5778aad0af62f842ef42a980be28720afcf110b4217e40af81048547012c3428a8685433aac3f4882e853f01341c7429b88860bfa14bc17106062c144fe41179a4e2bbc1bd811717150a4600582f8851f02842538100851b25fc4c2868a85171b5c2d580dd11390a2657883d50d6e0f8a117ce57180a3b345788e430cba00641174285952a1d6c131424188860902134ce570daa2f5412042639e223c842298268845f08bc13142839d3212141c742818ffe09da133cd1115da0e8c292826684ff0c74042427d9ace2e04151871a84f30bdc027405380a60a1a04dc20b0486026c2ea427786c6002c3b1427588120df2137c07d011a0fa20a0c0a1057e0504254844884db28340e0416982d20e02135caed036210a2131c0130c8e2a0413142698ece09a2131c76704c509a6382810484cf1ffc38842638e12041212dcbff0e5e1d02087c2f7021d04865288120820b041439784fa84a33124579424f8a2e0f52116c03704590936001845484972bcc32c8af68153000c05441458006051206bc00301ad0926511826e835f06bc57942478c1608ca06dc2f701b5013e001804e848312843234163847a058a08dc23f0aa5025e04b811a816f02dc08d42378006359c0fc829481a7) (ReplayFast.packedGroup 6 0x36940018d671936259414a8789190e021c2238be51e2208ac17b8ecd0142018c3ae8f21028d00b61158d7b000e000c6b382f7001636942048061030e3aac74c8485014200b4788806d04f209d47218c9b11e6046c031896503f62bc472b82950302174433a86790cba0cd46888ecd190e1d0c5c3817b03260f5c55d831f008a03c43238a8104f60f8c0af402d805a2bc4050822b05ee018a022c15302a22fcc6438087000e369400580031ace0a9c3b188f31936061c74c8167016e390c5c584a70562032c5c0402d800e000c0c380a100c2121474c8eab081208ac0a981511af6359c6d288e50d2200b4025867d0bb100b61388c9b01ba2fcc4db88f3023625947668c87037e0a5422386df17ca00b47668409037a0c746388e991d5612146d280031ace326c4b28295190e23cc0df86df088e2f941a88e4310de2aec32e86e10c5e18c418e827f1af61ffc17b8f21008a04a413f80a102362ae420b8a5f02fe08942f28602808b2c8c3ba8e57008a0e92016c23301ce199c55d802d1d32369443f83511c8619744348c83127a24dc51d8b8b0c9e3c84176402d95723c8402d80a10812046c17b84a705620d44586802d054a265c0b0405b8cba390c6418869127a24dc1768a3b076d01164f6893d05da2f3c59a402d988a1f22003c2cd00de061c15e8007005a275c16b86fd0dfe1a6c16f80450c0e00dc15d404581ba13342c78571015a22241bf8189114500b626680070b1e01bc0448187059a0af401b82bb0c0e15c40568889005a29ec06e86f906fe0624451402d899a001c2c78af10b5e2632003c00300de061c02d8aef057a2bb43be8007099a0214166889105ee16f4016806f00b62bbc576877d000e0af40c3808f038e06ec30380d1059a1bac10982f71122133403c88c900ca03f4022406593ae056446d81f70fca27d44f78a4b03be069439688b10ec20922016caf114f616bc52b84b706ee00b413486a5131a01942c889d7119a01a42e2809714ce0fa40c586e90f361094404409785a60b6423d4069806e08ec0348198810b01bc4eb8007030e0af416b80b115e101e6044806e800f01bc044800680e3025c2608725067a0d0c1398104800f01c42298f211e22016c69380031ace140c16e8d1105322bbc57686950bbe111c29280e10676030c333806f057a218c00382f70df2037403c4007845e0bdc050804f040201bc4eb82bd00c61a642d78377096e001c02f8621051a22ba038c06f082201c45784079899a180c03c407195ae01c203cc4a7008901be0378af115ae01c2039c2e9050901c60ad82010bb901be02d8aef00e2084c03889a70cba390c242805b15de1a546938c9b0c6e1bdc37988f31d32321c50b867b0e76000c0a580e110de01bc08e804d053e01e4766808500e62f42042c531050901e64d38e43090a016c57780710d2a349c50b8c9b0de618dc33d800301c21bdc39d886f1d3223cc643806f023a0a7c0268d1102963c446b382f701a202846bd8079025604c4033855d093e14c419982631d32269c721805b15de01c434a8d27142e326c37986370cf6000c07088f3190e01bc08e804d093e14c47668a9480f33c4415e813d1d9a07645408647152a098a039c8ad0162395a037c07100b62bbc0a582bd059a0bdc4488003006e03440ac88db0c0602840b8858f052e082c4d08287018a2e5441c8761099a141c0698b2f059e104c40a806e80e32bb410881710606180c05082bd00f22bc400188db041600dc068807115da0c0c05080d680e3021403989a1081212f4057820500e101ce30188810142016c576821100f2000c58380d115de224401b817106060a1c1058af111b60af4042837f134204f40378b9500e61a7441c86ff0ec20b3a037c60311020dfc46d83030142016c577806f01fe05440a781530dfe1a443d940af880e12f40b6408595da163c15e86f913c20b9c0d884eb059607f44cc80e5027501e65768303014213a4031407181e61074547406f86062dcc02d8aef112200dc108860301420af44408c47044a0c2c15c854710721d845ba82cf13220432031c04f0799016e02d8af100f22bc425b80630b6e056c068831d04021a6408f405b815e01bc0c3840901aa000c6b38c9b12ca0a54479807107ba038c68883a3088e02146438c2700b610540d3405b815e3b3406a8eab00de061c2428e9900b6390c0018d671936259414a84fd010e111c39d886f1576180c0fe83dd06fe02f43238284810b180c0fe840901aa0af437c89e1063a01cc042838481c71334001860301420c0c0b88a890b1e0a1c1d38c0111f205041578b75094612e440940bd848a1d72037c05b1c86000c6b38c9b12ca0a5427e88db05ce321c04384470e7601c407180bd10de02bc15e82cd07ba00dc15d860702ba138c76680d51d561214096801d004202b429a806f148e067c6888d7b0c32162c49f8c27024a2aec142882f0eba01340a18280825b1214038805b11b60b9c64380e3017a0af416683dd01ba00dc15d8ecd06fe04b474c831903ea26140e383f315c20a2c0ef885113ea2f7c05a856503de222c41b412d815e0f741bf80031ace326c4b2829509fa016c7218087088e1cec06a8eab10de2aec142882f048a1d72092ce99063226143e340bd8006359c64d8965052a021c223800b017a03846888b8681c7236c17382bd03d6)))) (q (q (q (ReplayFast.packedGroup 6 0xcc578817302ea07bc42885d8806707643238072804300740198011004100ce00b80d115e6001c100899713be043c01a82250616096463240218c0601bc498401d806618d400b8201008e2bcc0198031000e369423f8201000a269c0508e9905ee180c0278a210806133400e81f901a5007604980330c6a0344579800708fe000c3018a21080600c457782f70402265c0358ecd00420074022854d1ace349c16e8da5090a24244d38e4301423a646bd81f911b602c437280c50ffe2dbc03282f70142013c4ec822b03e60344043821908ca118447881ff0a5a078a032ceab0c8e2a541a382f7000602840278ecd1ace35ec60a8bb107a201c2023c47f0c06288420181b4802f2bcc0038017047a043a022caf3000e36944d38033006218d423f8201000a028474c82f700da180c02781c106b6288420181f901a6133464d848515e6001c6d28e430006359c6938503066a0b740fc82ab17ca21bc1c782010806265c03084a301220bdc050804f0c06019411a80450a6208a405b869904622922022cecd050900ce57980071b4a11fc1008485000a008400e89a71c86000c0508e991ace0bdc6bd803301a22bcc0038da51212001400e89a71c86000c74c802d1ace0bdc04c899b046e0c7476680bd152a011c18e8d2715de00b401b82e90366065c2ab8007046e369472180030142359c0058d7b03f20aac2ef8be50ffe032c0588aed1a26149413b804d0c8e14c41118045093d011e5788e5906d6011c5ff89ed17ca111c64d8770808f2bc425b8e5901a22bcc00382f7005a02644cd831d1a4e2bbc01b82e90366065c2ab83211b4a000c0508d671af6191c298829317a21ffc456827716de011c03f81430442042409e8a170db211345f9898b03cd02f60688af3000e00b404c823705ee266c18e803705d206cc0cb8557018a3b343ad80d5134e02f401680990185035679082f2806701b4301804f012207041ad8a2113c6128c766840313b2265c030809303f207640c082951d560cd406a899700c203440168037063a1b8403b805d1882081407685510066143206ac2ab01a62f94323886f152a2aec3ad8c15099a04fc52480b707c6057a069c0031ace0a547218d2705562f94057875d07f23442065c31d000e369447980031ace35ec5b7804d0c8e14c4111849f190e2e2c64d80e6818b2bcc0038da5134e390c0018d6709fa0cd46938aef090a24240028021003a028474c800b1af603140fc82ab0bbe2f943ff886f053e09dc5b785250162344a062c0031ace13f419a8e5908a20e3c5ff82930399030e001820a817b00b404c8ecd01a22bcc00382f713360c746938aef006e0ba40d981970aae369400e8e430006028474c88f31ace002c6bd8aed1a22024c05880b707c613041118c8719360cc205bcd7b0006359c5768d1105321b943ff8b6f1c86127c1e88b8a8163034417b892d112a2f3c03383890d0604c409e8c8281272bc410080a105ee013c04940af9af6000c6b3800b0532177c3ff8af3000e369402685250e21028e14c829515e6001c6d2886f17ca0e8c223408f805a00dc04c808e812f00b417b803713360204047c2050a190226790803a80e3395c5c58bd50fee01c2043caf3005a028c240821900622fcc0f98aee810300b417b82eb090e18d404c406181a218c4190848680a7090c01c4047800e36946bd8246805b011c0018d671a4e0b7457980071b4a00b45f28087088d00b60018af3030e028420482f7005a2bb40d8860301ae176420f806f02e207f40218053044900b6579804715de3b340c380610112191c54a80071b4a000c6b38d270a060b0405084851d323aac20482f71af600b4579818704e900b6721886f15760d1c3018881005a020404781f314a20b3c64d82b705e208ac3b884831176018c3ff80df181e395c5b789ed115a3c84176408f9d9a0a12016caf3030e000c30181cf008e2bbc0e1880301423a6403080071b4a0afc7668d6705ee00dc6bd8ae3186a271c121802d0a8e0b3c05a81f30ec220e41918c9b0ee21ffc5b7815f07c608a425b82a900c50226579818704ea2bcc0c38e991c8601343ae8047000602840038da51ace0bdc6bd80870ffe19141e884e900c5021e0238c9b0ee1011e1ee804715e6061c2048007037a180c440808584fe01dc11282550615020617b80a1009e180c4f189e1088a311c1aa85c8808f2bcc0c3860308122204023827f0449011e0018af3030e0bdc3c184090142180c143804f00a626cc02383550b92146c43f407984520f8a022cd67190e23cc64d80e7022e2bba016c04502a2053c2ab8037005a0aec303822b05ee0204022807881030284037806312620204578407984560bdc050804f079a0064578404582a2053c2ab8e43006e00b415d8607058a138c1748f11045635ec00380031ace0bdc0058da51d56011474c831901421214146806d193619f442888f300c601bc4b28af11cae019414a81810cba1e2445c893d00f2275c0a8814f0aae001c0018d671b4a19e449e8057190e05e203ccd11066a321c6138a3b1d9a1d0c0c983d708560c7c5c586b113da2a041334045806e00b417480a108a608ac17b804500c62bc2037c2f7014208041aa814480d312ec36c406582e22812022ce43000e36946bd8c9b12ca060419a80031ace0a543c48c87010e111c5f2886f000e) (ReplayFast.packedGroup 6 0x90c11b84fd066a005c5a380771a4e35ec00e82f701420dfc09e802d0c6a06cc0cb8557193625940938be510de3a6424287710ffe1b5c014802103a2303c5b7829f11fa23cc459824b190e039c01980d115e6001c6d28017168e004c12180771a4e000c6b38d7b003a0bdc050837f027a00b431a81b3032e155c64d8965024e2f944d38e430dae00a411b84fd066a21bc318862f13360c4436c802f15e21a9402c8115044a09a404f83fa80573c4403687830416085c5408d110e1a0dec643849f014a14c42608a95019900864d380d115e60bdc00180a1003a0dfc09e80170c622d1c3178013048606cc0cb800700ee266c188802d0c6a155c36c86d71b4a349c6b38d7b193625940938be51c8608dc27e833510de00a4017877115de121474c800b006e16440108a511a26300c3b18277053e00cc57886a505ca01642e682b307f609a2010c0d115e6001c6d289a71c86000c6b38013048608dc27e8335002e2d1c03b8d271af6007417b80a106fe04f401686350366065c2ab8c9b12ca049c5f2886f00d21b644cd83111d9a18bc31884851d32002c788806d0c0619cc10583bb1a22030460180af053e21a4540802b00de00d4010827d15e20764133402b9e223a644988f210946147401540339d9a0764790805a805f349c2ab8ecd000e36947218e990006359c7378c8312063c44036835f041624c468880c1094602bc434851d1e4200ae0a3825b13e21b32014c04b0e161dd2010c03500be178a009c093004200b400b8635006e0ba460486071d9a2d1c0688af3000e369417b8003014200741bf813d134e390c74c8d671af607e446d81d9052a01a464d8029006a08945c0830b01561f14362878d0af60ae4067832302222bbc3b88be51072083c3ff849100261d84065828480530bdc050820109a20512010c2f70006028401680170c6a00dc174804f058a138c0368f111812181c7668b4701a22bcc0038da5003a0dfc09e8201090a269c7218e991ace35ec1d086990ace1b640348af11cae27c464d865d03f23aac0c083350e862aec540802115e207e40018d671af600a425f8d27008a049c22c4021828a01bc2e885091a22021401781a310d208a412083e3152a057a00bc0d115e6001c6d282f7000600741bf8201090a269c7218e991ace002c6bd86e1002e349c28183350042100c4ec8997021e090c01583a10d3200a40138e570eea07e42ef81270ffe2f943ae89ed00660194323845d08ce048a015c0d115e6001c10080210806265c2438311021e090c3708aef05ee01ac030801713b2028400e837f027a269c01b8035044a08ec18580ab013e05ac2ee895711b60e242c888ff00960a8c05985c715d900860688201002e3b3457980071b4a269c72180031ace1b846938503066a0bdc050801d06fe04f42428e99005a00dc6bd802107421a645788e570cba07e43a1812717ca1d741c78043005607647558647152a0d1c01d82e90ba2057c06080788087080400b869915e219740688af3000e369472180031ace1b846938503066a395c3a184851d3235ec0fc812717ca1d741c789ed0016177c3ff83a105ee028409e802d132e277c0878061090e00a40138243062204043ba84a900660d7c0748261008a05cc0ba80650c8e14c44f884c904521c1c5b78d91181e19ac0f781d304b9008626880210952128c0688201002e2bcc00386e115de0bdc00e89a7006e265c4ef810f090e01ac01a8243062208941d3823b06160acc0b5825914220d7c2ee86cb11b60e245c28afe8077001c6d28e430006359c3708d270a060cd4121873f01820222015c00115e219740688af3000e369472180031ace1b846938503066a395c3a184851d3235ec0fc812717ca1d741c78ecd15de23cc005803b0486041c0eb882715da34443c48c9b005e0dec7908c87049e00aa01dce9901a22bcc0038da500061b846938d671af607e40938be50eba002c2ef87ff05ee028409e803b008e14c41148b6f048e010c5c0403b81a22bcc0008e99000e369400186e11a4e359c6bd81f9024e2f943ae82f7014204f4242877500e200ea023caf302ea05cc0008af10cba001c6d28e430006359c3708d270a060cd472b8743090a3a646bd81f9024e2f943ae838f0016177c3ff8ecd11e62a541a3804715e6121474c803a808f321c06c804b15e2197472b8e430006359c6bd83a5127a24ec2a78b6f04523c8409b84c10b121fda01dcaf10cba001c6d28e430006359c3708d270a060cd472b87431af607e40938be50eba0e3c00585df0ffe3b345778f21050a01cc755804700761f2c13b8d130a4901ce0ba8173000e1b8457780d1005a0bdc01b84c9010e1c2c5f98aed19061d840d8829c80e32bc464d8d7b0006359c0058d2703f2177c3ff802d0c8e14c426482290e162dbc11a892d112a22642e8406595e2197472b87430eba0e3c7668047050a3aac04385d8808f2bc432e8e570e861d741c78f21050a00ec45d819a808b3b34016803703b2191c039403395e20bdc06887750006028457980070dc22bbc32e8da51c86359c6938503066a395c3a18485071e35ec00581f90bbe1ffc766813d005a00dc0198aa901a20bdc03580070cba3b346d28e43005a00dc25d80690d8605cc0ba870b0876240c0ee81ef0a9e27ac41b8b6f1e421d7c4568c2b05d900ce09180b50a8e)) (q (ReplayFast.packedGroup 6 0x90c6048607015a344414c8295037618bc03085511b4a00d44eb8ecd091e005c46d81af0746274c64d89f5155a2f94005856706b6025a005ceab0006071420f8f1100ba390c09788f31ace35ec5ad804b01de10e4643866b049a10ac5c588690c9e1af434f864715022a5404e82890b6e24545da87e080132bc41cf85b7096e0f6a002c011001e00342ee80031ace349c16e850315de00741bf80351c86001409480df026204ac0e2801301a200b417b80371af62bcc0038da500c20cd4004805f0212395c243899b0102326c3a181f90c6a090c10287710556302420f87ff17ca181c03389ed015a2dbc00c40098006359c6938503003a0dfc01a8e4315e6001c6d28335038a018416e8aef0252037c098812b0456004c6bd80090c6a00ac1498f110ffe2ab420f855b17ca019c4378b6f10d200642748f21045d002657980071b4a000c6b38d2705ba00741bf8035000a04a406f81310256004c64d89650ee20aac5f28021002600741bf812901be2bcc0018d671a4e140c01a8e43000e369419a800505ba07140688c9b12ca0aac5f2886f1af61dc43ff82f705c6090c577806b091e04ac115802d006e1a3c5e78b6f10d200e41cf8e57115a0a0c221800b0076244c48680090542031c019400b800e36946bd80031ace1dc43ff8aef0d1e2f3c5b78e431cae22b476688db13ae349c479800b15da34441e88b8b07aa198c2988a95068e0024428835f117e057c4d2863f02320fac643402180723b340018d671a4e140c72180071b4a0cd44378d7b0ffe071417b80d105c6090c577806b11b6275c115839f1cae27b401e89ed1d9a000c6b38d270a06001c6d2833510de275c577802d006e24f45e78b6f115a0a0c221803f0c8e0084577802d006e1d7c028883914ba24440f78173035d00861138043005a00dc0ba8173050a07bc0108547032a1892021c2e9050900f601e81c5000e0bdc06882e3048601ac46d89d7006e06640c5803b15da21441af88bf0232158c46a403d807a019c428814916de22fc4588f21044e22b4788875f1192156c10e82ee807b2bb401d4019800608ac0158f111d9a00647218d671af60f4401e403f927a00dc0ec817502e607bc41c85470ebe210a01dc1c5000e0bdc06882e30486236c4eb802d006e00ec1648215058e285201dc8db038a107c2c7885106be0462004cb911d9a00b401b8913035e002454d817303de151c1428195004100e6579801d06fe07140688035002604a446d812b11da2d6c576804b081a01d43f04035838a1ce40848035000e2bca01ac0d105ee0184243899b0c6a18bc2a8858d06b2023a00ec0d105ee007401f828e803b00ec7218af3000e36946bd80391a220a640c083350006359c14a8013038a007401a841f1e22018476686e50ffe2ab45f2886f008619741e8864510d200f2021c011001e00342ee40418c6a255a01ec1c5001e0034790845305de22b43278e5717160e7c02f84b71762148431781428073004c01a803d0b1e034401c403b8022003c006831d188100e617b80a108bd00d657981c50022003c00680d105ee177401a80d105ee00fc147403591b6028420f802f8192294455b402b859200b405c81570081007600e8013073e017c0e2800f001a1a9400c86351761008601680370592042c0bb82c6803b2bc400e8aef0026034457980210da2264c0198019099a071406882f70c6a00e40b98175029a090c01d402180262bc400e8021099a0b6c0178af1002600ac31a801880572bc401082db15e627c40038323003a2bbc0e28011001e08ac009803715d205341218547110e00d40f881ff0f522314015403595e2004c00c8af3000e00dc57889f100420c8c0e2814d0012003c0088ae901a200d4190831100260bdc0b989570aee31542d18043007e2c3c1868593128208941328257094a28cc195848d119d010e5798af1005a0bdc58e88db03de00a43f0403b95e227c400382f7006e236c1b48135087900ce5788af313e2001c0e282f7006e0e8421e8019071218d401c817302ea1d7c121829c805f2bcc57889f115de0714068802d05ee00dc1d08a9b004e006401c817302ea090c2a381ef087a23145f98774805706341164021802607140688af3000e121c31a8018803b004c00e805d063a034425b839f00aa16dc3098225002e0f6a00ecaf1002f2bcc0188018802700741bf89a71c86000c0508e9901a200b46b382f71af612141008af3000e04f46d280170c6a2d1c00982430366065c11b80770aae13f45778d27066a326c4b28771024e2f944378021005600cc01782768067269c0688af3002606cc0cb855705ee000c050801d06fe04f400b8635005a1b5c0148e99090a08041218007168e01dc6d28d271ace35ec64d8965024e2f94721823709fa0cd4437802100560a7c0168c9b000602846b382f71af6013c04d8699011600cc578402f9806285c68985e9049500ae76680071b4a390c00180a11ace0bdc788804f04161a640608af10eba08a414f81d90a622a041f18a950199008617b80d1003a0dfc00b863500060284579813d005a004c0d981970aae1b5c01480071b4a269c7218d67048608dc27e8335168e01dc6938d7b193625940938be510de1dc43ff8aef1d9a121474c88f3001600840e88c0f16de013414f802b01a22bcc0038da5134e390c0018d670026) (ReplayFast.packedGroup 5 0x2c006800915de034417b84cd15e6001c00282f506fe006457980290b1a19e40eb800101f10066010830c802f0b1c164801c802300242c68af3001a236c0098005005a005c0d981b700220064125800101f10066271800915e6001c010801880530bdc13540218b1a034417b82f506fe0f1407a850d094a12b4442825f1335005e0098009001a005c002858d003b0d4407c40198012034417b830d05ea0dfa00bcaf311b6275c068802d05ee00dc45f80a1142a0ba4483800f094e0d22008c1cb02ee138c57980a113ae034401682f7032e06dc0eb81e90496060c1da83c7182e26345288aed07ce188c0d883c103920792006c00915e2295a005c00901a200b417b8037037a0c7457980070062266c102800b063a034417b800915e6001c4cd8243037a02042c68031002600b40d7827f09761f140168037040a0aec3038c4c80171dcc578400995e6001c002800d0c6a002443f810e80132bcc0038da51c86000c6b380091a4e140c19a82dd01a2004c006800b001e00140088d1105321b945568be510de35ec3ff8f1113ae3b3401682f709ae005c26883a1073a02ec2b48af11cae143432e83d10a4a27b432288ad053605f4790828508a614ec177853106fe1324330802907aa22e4608401780162bcc003800901a2004c0068005002218d4030848706221344579800709ae369472180031ace349c281833505ba003c68882990dca2ab45f2886f1af61ffc4eb8ecd07420e7405f80bb15e2395c32e83d10a4a27b432288ad053605f400b887700ae2e2c1ea86630a620a1200bc6350afe143409c85390142180c0488103121e113a008caf3000e18d40d885d11835003e31a800715da2bd40d8858f031e135c15a400b95e6003431a8005002603440058af111b6003c57988db0142004c45f89d701a20bdc428802f127e04a4095819e801f001c5768af50bb206c426b812100910036579801313ae00b4006802b043e23844a681830585003657980071b4a000c6b38009001a001464d82350b1e029a006c00900262bcc78880071b4a390c0018d671a4e140c19a82dd05262ab45f2886f000a3c84229822f00170bdc050806280132bcc003801313ae0014068802d037a0c7401886e100ee31c4040800911b601a43c6827f044a0d9c1a7802d006e090c6048607047a081431e856713b21e5a004c005037a2bcc00380d1063a0dc463840058026034401680031ace00dc6bd81c5003a04a41bf80df006a390c002831d00ba2bcc00380311b4a121c03b8081040a090c6048607015a344414c8181066a028c00480031ace00b40e28af3000e01dc01b8031040a034418e8081090e))) (q (q (ReplayFast.packedGroup 4 0x162c46089c507f604cc47d804b0d0a2502002c1c50009004e17b800304dd002600182f7047e0022008c2ad01b50036000800305ee0284041807d011a271c011801b01a200b40b780910bf60684156800b013218d4266800d0022000417b80030142002c003800d00c20234041807d02de0684156801b004617ec27f8585121e24ba008c6290af215fc43f86cb004e02ca006c00105ee000c05089c7011a05bc11f89970c5215a4268400b8006000417b80a1011a020c03e816f03420ab400d80230bf6271c11f823d001618d426680910142001c06882f71376143c2858c670b2216141af899700c22714487810101f618ac0898af08017000c00082f701420234041807d02de0684156801b004617ec06b8091138e08fc121800701a200b401b8205057626ec28780eb18ce16442c2887f132e01844e288c1121e04f408080fb01ee0094013862b11f62bc41fd84b307bd002604a89c6800b0b2401682f7006e0b1c029821e8003002c0068635005a002400088e911ee1b645a3800514ae2bc4488891306a213340148aef01a20054216818b092608040fd400d80120014006835110fd0036004835115e6001c087400180120014009802d006e16340088017001200a4579800d11b6004c4eb80d105ee000445f80a114a2241c25383488003) (ReplayFast.packedGroup 2 0xc17b803713ae236c05089c7186a090c04c8547058e003c0e58177033a06b439b400580020024006801f0036034457885af06ee00440008009001a034400984e3000a2ae2009caf10b5e02840094011925605bc46a8a570a7a058c2668aed00f614cc34c850b0a1e0e5400889d70c3209a42be835f0b22)) (q (ReplayFast.packedGroup 1 0x1c1d5400195e6180c2668001001200340b783dd0a7a058c577800b000616341c08513015208ac0e280410055000e00682c9000a000412980d1005a) (ReplayFast.packedGroup 0 0xaf30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440000020000080000040000000000008a004a0000008200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440000020000080000040000000000008a004a0000008200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000020000080000040000000000008a004a0000008200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 59, 85, 87, 90, 101, 103, 107, 158, 183, 205, 230, 234] 0x440000020000080000040000000000008a004a0000008200000a0000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j6.mp hpred)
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
