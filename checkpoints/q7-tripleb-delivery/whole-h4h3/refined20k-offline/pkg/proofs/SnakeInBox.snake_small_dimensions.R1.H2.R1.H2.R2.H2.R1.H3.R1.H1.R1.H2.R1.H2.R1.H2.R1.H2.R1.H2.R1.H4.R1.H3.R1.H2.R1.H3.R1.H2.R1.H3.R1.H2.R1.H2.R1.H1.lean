import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15587a)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xb614c2581b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1151c5)) (.fork (leaf 0xe61ac31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11620c05803)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b7)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d239c638a7)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844f89d) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xba1540e815)) (.fork (leaf 0x1822c448831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c631461883)) (.fork (leaf 0xd619c32863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x11518f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10716f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de37c6788f)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021e434839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [96, 72, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x188f0a2ac)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x112a23)) (.fork (leaf 0x13e25c4781f) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e31c61847)) (.fork (leaf 0xd219422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1161ed)) (.fork (leaf 0x10e195) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e2444788b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2dc53897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c63867)) (.fork (leaf 0x15623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14227448821) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da374668c5)) (.fork (leaf 0xde1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ba3546689d)) (.fork (leaf 0xea1cc32855) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c828))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6604c)) (.fork (leaf 0x1722a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a433829) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13a2544681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x185703604)) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2581b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1d62b45588b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20230440841)) (.fork (leaf 0x1722dc53897) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2bf)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce38c53867)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1c619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba15429845) (leaf 0x5702e)) (.fork (leaf 0x10d1a7) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1ba2744d895) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18c7112ae)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1da39462865)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1021842c851) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d18f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e470881)) (.fork (leaf 0x10e1a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xba16c2684b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d857) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c23827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x10817b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x184f022aa)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4d88f) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2744c895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2bb)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x19226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a23346288d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e1b1) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c634c61883)) (.fork (leaf 0xce19431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14224447889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1578fe)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x14622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x118a2f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d452825) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xe21b43284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3746688d)) (.fork (leaf 0xee1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1722644b889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1d432855) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca31461845)) (.fork (leaf 0xe61ac33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1568fc)) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021fc3783f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17e27c4d81f) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3b47586b)) (.fork (leaf 0x10f18d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xda19426845)) (.fork (leaf 0x1ee2e45b897) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744c821) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3446688d)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x110197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a224446889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646b859)) (.fork (leaf 0x1021c434851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x5b036)) (.fork (leaf 0x1161a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b3)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xba16c2a81d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4e899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10218428821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x11218f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1de1bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238460881)) (.fork (leaf 0x1131a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43a839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc217c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xda1942682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ea1b)) (.fork (leaf 0x15629451883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c17827)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xe619c31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021f43d86d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1558fa)) (leaf 0x1822e45a899)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61b43584b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a25449815) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61dc39833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b42682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce19c31847) (leaf 0x122894))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2e45b897) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b9)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a2540e815)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x15787e)) (leaf 0x1141b9)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1181f7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1161bf)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce31c53867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422644b889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x130830))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15687c)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1b434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3b4758ab)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba15426845)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x63e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xc21742681d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13623445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b435865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224446889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c437831) (leaf 0xf15db256))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x5a034)) (.fork (leaf 0x1111a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1111f5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1b23542c855)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(finish h)⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18ff1862e)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xfa1742d855) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x18624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xea19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1021842c821) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11018f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023c470881)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0x1021e43a859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2344580d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1141a1) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1151dd)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619c31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc54839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1857032aa)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12689c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce324638c3)) (.fork (leaf 0xea19431825) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x18620c21803)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33857) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b837) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bd)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742a84d) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2e45a895) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xce19431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16224447889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4e01c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18bf102ae)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da394628a5)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d436865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda1341680d)) (.fork (leaf 0x1da2b45282d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023045f8b9)) (.fork (leaf 0x1021842f851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee35c63897)) (.fork (leaf 0xde19c2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023e478881)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xa213c2684b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21b43282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda19416825)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a2644a893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61d439833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45b899) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1887092ac)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1101f7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10e1ed)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xbe15c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x11218d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b837) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844e891) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3446684d)) (.fork (leaf 0xde1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x117197) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625c49883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c434831) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b5)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4e891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x420740c815)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x18e31461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b806))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x11318f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e434859) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba35462895)) (.fork (leaf 0x1da1b43284d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c31847) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1c61cc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021f43d85d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f609f8ffc84f72bdc5768b7e84f316c42d2427796522bdc4268b5084eb16cc5be42738d7e19d2138c38b179e0e32137cfa109ca3e8a136cfe90b6e3faa09fcff9027e3fea135c209157d0996497826484d32c945a8426795f62dfa129c25316cd0996496811483e707cc5b4425f81ca03b408c425791ee23e45bf42538df2304437b425195de2be45bf424f911a23a2126c4a5179e129a124cb67107208aa121c9330d9219d211bc4d517aa135a118c929138e2642117c931022908b62cf8b7284572d9c4d286cf0df108a616582c50225089e25084a9010e138408b422596d205ec2a7816a844705ec267422195ae2b0210fc3c1077a045a10ec1ed16d108365b98acd15da0832109c801040d08464758c2f11dd083e56b8ad9070d08365b98ac718722b0a104c9ff14020452103c8fb11ea0462101ca9b11d1080623185a683eb1bf45b341e78b92166a0f2c70116cd07865b685c9012a08ca0efc36106be044a0edc351069a044a0ebc35506a6044a0eac3230652045a0e9d01b205505b60b68e66838b05b473241c182da398a0dfc16d1cc106f60b68e5e8287050c6be41bb828635ea0dbc1431af106d60a18d768367050c6ba4149829235ba0d8c1491ad906be0a48d6a835b05246b441ab8292359a0a6c14d1aa106a60a68d4e834f05346a641a5829a352a0d1c14d1a91067e0ae8cea833b0574674419182ba339a0c7c15d19c906360a78cc882ab055465c418b82aa32da0abc157195505860ab8ca88297326c0b0814b191906260b08c88830f2d943b3418596c21d5a0c1cb650cad06065b0864682ff24a44e3898882fb0d6c089417382521a0448f867482db396c0008e5c82d707a45b44163823a00cc09141599406281408a403f96e20bdc01f82fe82a7330466181518d162daa0a6cd450256351a0a4cd631aca051e0be8b68828b354c5dc8d54828735c40978d7281eb1b445b740d581ea346a005c00b1a56346c082800b02b6057469580d519b633ac67e800b1a5a344c682410599de2ec467840d59a3633445d48cd28017058c06a815d19da056c66f8159199e055465f8105028a051c0a4814d0286002c8149027189d002e0058c5c8287050c635414d82a231d20a4c14d1905051e0a48c92828b0514651410582a632c206ac15d02b6053c0aa81571a02340c6778cf119d6336c66e8cd1199632e465581050296051c6458c8d190e31ec06a8c78820b326c0828c9482c7345c682416182c231dc08d8c7882c3051c63d415d99c204b4671415b829e0564666414f82b605740a7814b028e327464f8c97191632346438c7b01a631e20aec1571959056e0aa8cba82b305640ab8153195d05660aa8cbc82af32940018ca682ab32cc0948cb482a705140a78ca0828b05240a28c90829305340a48c80829b05440a68c7282a305440a99027204a31320a9c00b18b505460a18c68829f05140a58c8e828b05240a28c7e829305340a48c70829b05340a790252046312a0a7c00b18b105360a18c66829705140a38c7c828b05240a28c6e829305240a59023204231220a5c00b18ad05260a18c64828f051463681470292407c80e8c448293002c6294147828631820a2c145028e408480f8c46828f002c62a414598c6050e5b18c5e80172d7c628400980122ffc005414180122ff4005413f80122fec005413380122fe4005413180122fb4005400780122f240054005800a2e3c003412f800a2e34003412d800a2e2c0034003800a2e24003400180022e1c001412b80022e14001412980022e0c001411b80022e04001411996ca2d845bd411796c62d7c5bc411596c22d945bb411396be2d8c5ba411180162d5c004410f80162d54004410b969e002a084cb450015041e5a0800a82072c5c00541019552002a07fc89d000d03f644c800681f7216c00540f990b2002a078c857001503be3bc800681db1ddc00340eb8eea001a074c771000d039e39e800281cb1aec00340e38d6e001a070c6b3000d037e335800681bb199400340db8cc6001a06cc6310005035e316800281ab18ac00140d38c52000a068c0030c3a0002067c0030c360002066c0030c320002065c0030c2e0002064c0030c260002063c603001103162ee8008817f176400440bd8ace002205dc45b001102e61608004816f0afc00240b5857a0012058c2bb000902be15b8004815b0ad400240ab85660012054c27d0001029e13c8000814b09dc00040a384e20022050c26f0011027e1358008811b0644002408b831e0012044c18d0009021e0c58004810b06240024081830a001203ec183000901ee0c0800480f30574000407782b2000203ac157000101ce0a9800080e302c4002406f815e0012036c0ad000901ae055800480d302a40024067814e0012032c0a50009018e051800480c30284002405f813e001202ec07b0001016e03a800080b301cc000405780e20002028c06f00010126036800080870194002403f80c6001201ec05f000900e602e8004806f016c002403380b20012018c057000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3f5a0e2c1c5067e3d7a0e2c2831ed907060e0833f1eb907061418f6a837f06fc19f8f58837f0a0c7b341b7836e06fc19a8e84837f0d4474941b79d2a3a7a0dac1b5036e0cd474141b786a23a420dace951d3906be0d781b5066a3a020dac3511d1d06be74a8e9a835b06b40d783351cfd06be1a88e8c835b3a5474c416d82da06b41b98e4a835b001c72c41a5838a06941b98e48834b001c72b418f8382063c1b98e46831f001c72a418b837e062c1b98e448317001c7294189831206dc0828d5b035d062619c8d8682c305840da81ad034a35620b0c3391b09054e0c7832902a6062c0b0818906a90c5e3f587ef0fe21fb418e888b0232194c4758317063d10a6000888f10cd0dae56a8ad9052612a21adc5c706d50a9600082a482bf04ac233816502bd0c5656a835a85d704a418a407f8252026403f426989c60baa004c00904d109ce0948272848704a41214277801209da212c15d10a1108e1d98bd50769108636f8172883b0edc5d383b0882f2d9c37d8c0b03c910465b587bd181a1eea057c0af016e12920c9c12f09c605c40fb8167032504b65b985a317d2167a059c12d016510262cd8b72880b16945b944018fca2db21ffc7b916d50fe63db8b6a87e71ef45b543f18fc62db21f4c00110cd04ce0998aaa87cf001444f43e38df22d9a1f0c6f716cd0f7e37d8b66830f20945b74147828e061a13fc00104fd0f7604e8b650d4d04c609889e287b7230c5b843d98256057a1ebc12900fd0bde17b8b7087ab046c01641ef83de2da217ac2f516e10f46097819283d707ac5b4423984722db211ac23516d908ee11d8b6c85ff0bfc5b842fd85fa2dc20a0c14116850f3e45f8b7087972b0c5b943c9958e2dca1e3c00916a10f1655f8b7287571ed45b543a9958a2dca1cccac116e5069e2ce8b72832304a433a41578012183a082c1a716ce041469c8d051a5e34c469d87251a36347c685815719de03d467841058732064468d8d051a1604140ab43a7933e1b3c4c5414f8ba205ec0a743a58186030408943a396ce20cc34481f487432da40b781f703e50e7e12d804d02390e461a1821f07210e76237811286ab0d5464c41918322348a136c26d1fdd0e6e1368fec87330644692415382a63312194c32919a90e5e5b6809b04b608ca1cac8bd16e10e4e5b587ef0f710e0e54a8a6d020223b21c0ce050fe6381a1bfcb6b16fe0d743f887b886fb3c644b48f1a86f705742298719023d0de60b1811686e739040ae8e3e86e3384c70a8e051c0e37e45e38df086df3b2c47e8ecc86db1f745b642fb85f62dc21b5c2ab09b10da6149838686cf087c1b14365937e26221b1c34308320e3a193c207064e04620f8c1f116d10d860ae8b690aae014c0b5435f82ee2da21aecad1159a2dfa1adcad905261282184cb7304ce2dfc5668ac483cf079c5b94263851e1384252419d8ba208ca0c6cb3d0c9505761318b6882b71e2c3c68114829f155c184414d96e229e4461414996d61ef460f87b8828b2dac56a874d0f69050e03c80a90225049e48f891b022903ce0908ba7024d03561df83bb16f9002e0a2835b028605240aa8d61029a06740c6800b029e056c0ae8d411a5e350c6778d0501aa33c46988cc30dca2d9a06accc919ba03546778d2f01e6334206acceb19b233a467f8d1301aa349a0c6c18d19f23414687419d9a0a06746898d290016350a1adc3391b1505166ce8d9b06b605146c6435b82aa35740d881bb03530ce46c4415583520d6c0c88d2902aa067468a435b9a7e06446918d1b1a7a34c45da8d2e832305546878d0482af052c67a41558296063467d414b83220d6c1ae815502ae0d540a5435d82a6331a1adc32919ad0d5664a8055192d001e72680071c9d0d4674380051d110cfe7aa84531ea50cf67df82ef1f810cee80581412019067e8098009202906760c68cff033e0ca40ad8cda831b067419d815303190cee1948cd882a7054c5b343399afe2dbc3c743359cf60ab473c423384662db2199cb690a9e0cbc10f833182e207dc0f8432f96d207ec023821c865b2dcc1178abe8653334404e8cd283db34bc69887310e5a04620f4cec51db23b6c7658ecd1d7e2f7c75b407b96d207a403d81ec85b304640968116854b0a9416c827e864f21dc46143258fde1fb4103431b80020b3418d431f92122dfa18ec8e911e2194c18b811912022dfa18bc8ff062d0c6e144827e86331eec5b54317920a046218ac9250cfe19d2189c3111006095a188c8071016081a187c341066e045a186c093022d094e7028e07101e2daa083cb671082041c129417d86ae05f211ec23d16d90c2e2d08b7281570eb405583b286130aac267430793de27c408a43038e3e046217ccb7105fe00fc25484a1016e021c08b42f38dfe2d9a02ac05516d10bc627084e3022d0bbe29f8a8316e10bae0b3824c85d3138c0b384a485cf138c0b384a685cb0a8c27082df89b22ef426942c3937e27345bf42c18e661cd45bf422f926608ba112cb01044a2db215fc93113150af6362899285771b24499898a85732dbc4248824856f1ff45bf42b593f627e408a42b39b723732158c9cf13250abe231827884cf2bc4133429d8cee090a14dcb6903e62ef410e42999fa604cc7ea42959e320f0c78d42859dde3c02141cf6102623d8a13ecff504f90a065b786cf166a209209fc13f1ffd)) (q (ReplayFast.packedGroup 6 0x15c644785708bf3248c49281148bef153c0bb816a8beb0d0c10f82708be30b3416981128bdb2dcc58083c48bd734c43928d2e8b0f3bc414a85868bcf2db42e8817b046917964e389928bc7074c7cd8595096e113419f85e1827e112c13e85d888af29e4536400b8abe115c00581ff1b3d002e0c4800a8bbf3dbc23f8f708abf354c0b48d5483a7157c5b441538bbe054c5b3864503a5177e5b881d30082054a2eecf451e86176e2188b668bb340240cf45d596e6171c15744f983ee13e22e5caff13ee2b222acc5590a9e29b22e2c2a3077a10722e0c2ab08860eda2decb2f13da2b222dccb7312522dcc58083ca82a30544344838c8a832d9c38f863d0a8230241ef45a58e421c8c5bf45418a822d9a2d1c1510d1209c2285c59f1812142a017c02f008a0f522d0c54f0a4509ce34f82728a172dac3f6850a8b3f2dac3f68751063116765308a5f0789166e14582a681db0eac07683fe854f0a9c13f4431936e10c45b84599806a0f52004caf9001115767cd84b70aba16561378fa88b1f0d0417a458b9f2a3e9a105cdb3041636d22c4c17109c608da2c3cef91e1a3c8a2c1cb6b07f230741ff414b9a0a052a0ffcdb303fe36d21e9cf1907a63c6a2c0c5d50b920f2a2bec8a311d915ce2e985c707950fc66ed8de281d30fc4074836c80132a74004457190de0fa22b7c55916d115b67c8826f09363e647d4855c8ad739a414b8e6a8ab7137c2ad43cb8752310c1e545678fd6159a2b4c2a905bd159e3f88b7e8acb02f45be45639f323ea22b0c895153623c22afcfc90ab23f2a2aec441067e04fc22581a904fa06ea2adc4dd16f915463f781188a930e5461483ce8a8f1a040c8414d96e2081c08c88790299151626e854b09ad150e33e81908a8318f438f82f28a7f1a840c845318e3e097a295c90b120e2dfa294cb670e3a1a140fa450d84221432293ca9514e229b2292c217042a131a12ac25503e114862e385d307890f1e54e83c68a3f0ab428ec9590759146e54a851994e629b21cec5b10739145e0e58bb703a1145614883bd071d131610387f90989144e61181868a1f119c232811288ff281c23f8b728a1b05ec2e8814f11de23ac1568559099d142e3a883f88a1321c41f44327864e2dc2283c5b70b620ea2282c5cd0bae0f12281c57d073914060a88b6689ff05740c3408785261284254808706cd08f65b6823b175608f21cec5b707310976236839c84ab095412e8b7c89fb0a1c13f44fb855209fa157c2af16e513e60b381ce89ef2dcc2e6840909eb085c10a811289e72dc401a84da89e30a2c13f44ef908e20b40c344ed83ee07ec10f417582ea0f62275c47d08f6044a274c1c7177e0722273c1f703f6045a26dcb71052614f417b44d98b62169a26ac5b703b610641b444d3807607ec0e644cb8daa0642263c2e105c6044a262c2570fea081a260c431134e2dc225ec2951e4d10f67c08f96837f3dd47a481be88773c7c79944379dea3c3a21acef51e1110ce7688ee6800f001c75d43519d4e3aea0dec1bd06a110be7058e1e8857382c7124373805a37d21aacddf1be90cf66ef8dfa801f003c6e643399b2236aa19bcd911b490cd619a843d1ded0cd60d6843b1dd106b60c584371da5062e00383731d79001e19a818b035a001c7384335866a3aa20c5c1b3031610d471b41b3834610cc71041a3809e10bc706404f805a10ac6fb402d805a0d546f0402d801e0cf46e7400f801e0ce46dd400f801e06cc6d3400f8356068c6c9400d801e003408d804f045200b216cc3411206243419b82d8853b04a434a829c8977276c33044b99546197a19dcb3f0d590ca659f865a85332cf43ac4161967a1ce20a5c14b1a3e058419d8d368357052c0d583291a4109b614c826c889b0a6422644418882113225bcf9f1f5d12767cf8fac89373e747d644999efa3e3a24bcf7d1f19125679f81c489273c5c79644919e2a3cb2243cf151e5512167778f0289073b1c76e44819d923b7223ccec91dbd11de0db8eb282db38ac0b6446b9c5a05b2234ce031c2d117e7008e1688bb380c70c445b9baa37aa22ccdd71bd9002e0058dc688af002c6e2414b88ae052c67b445799e634320cfd003033d06ee800819e8363400c80341a9a002401a082c1051b5d06260828dac801704140058db082ab06246ca410588ae06a40dd81b1020a05546af44578312366222ac1891b2d067e802819e827f3fdc09f426d9fce09b2226cfe504d90e6e7f1839a88973f841cd42999f7a0a62220cfbb05310c7e7dc831e867f3edc18f431d9f660c720e2cf51038907067a781c085073d34141833f1eb50a0e1418f68887b3b9421dcecf086f3ae41b9c3351d4906de73b81b6836b39d40da41af9ce606ba1a8ce6f03590cd6003837306a239b419a8e7c86a30d4474543739d2a3a5a0b6ce3d02d9069671d81a4831f38e40c741bd9c6a062a003c435037a001c71983731c85001e0038e50886b3874219ce09085f37cc215cddd06ab372c19ecdb70673368c0d9c1a31b1d06ae69a816083470cec19c81b30356355c69981a286730ce46c1433b9a3a0ca66798d0882a7321c0a941d3990a054a0cfc1d3033e0cec808419f833e40620e9c1d306520cec8074329833e405a14cc2991fa20cf47e3429985323f6a18fc31f1f9e0cf47e2431f85323f6218ec31d1f9a0cf47e1431d8532) (ReplayFast.packedGroup 6 0x59c0e64705822a0d841f447018b9a0e5a0d5c6ff03562d9a37fccef01ea33c235bcde51bf21ada37ec60b1d851bee0898099075917ae5f9830a835706ac0a585eb1a35107e01c803105f5105620a841e8df3027412146118ba2184237bc3c10122108a182cb710526136c18282f48deb0ab447646f382d20fca187cecb061e3b32378c09b0dc51bbe0c78e0f1c450a9676582a51d991bb607a84c107de262a375c3450225022604481168dd30d1c37046e782ca17c2372c67b1f091b8e1d68be1075d1b8610f85c50766024408b46d9933e1b6224cc16709c6127a1c9c39309311b7e0b284a08db70e1c035838e8db31a244a246d7806207320c7c6a9031d06be35481ae834b1aa40d2446b8d5211aa0b6c6a902d9062e354818a800f1aa400341ad8d5206b20b1c4470686026c2118163043d1b1658083c48cd31b1433446d5822e087c146838c8da71b144d289928da3143c178824c8bfb1b442fe87ed04791b4608c85fd0fde08f2365c9f7153629b2360c3b30762114c15688f087ab030c02683d48b5716ac2d7869c8d7f0aac1ad8081099d1af60ef822c80bb24a4320405b80b601741d64065876e01941d646bb86860d2c4c5422196e6247411043f19c260dc41c083f08d733b2c4868ecc8d6f38446ec8354896712cc7c846b582d21282359c5f707551ac659a86328d5f0d2c1e246ad8b6e16c41e446ab8136111c1d646a99c6217dc7174105820a36846d446a79dc60d2c77046a596d62b5c344816910660eaa350c6c902e515d62db857507911a760fe81f916f91a6e33f81908d332dfc3f88add07fd1a465368c248c9f111c0b1403f96e21064149803e8c13363419c8dbd1b7e07fc6cf83368ad7049c327449981da0462234c86f024e0fa21becf231e4a0df47828434883f107c5be445d88d211747028e071bfa37c45e38dee892f266c48e899281c70f7c07183e284ab2da41df83bb09da09521bcc17d088e02ac1bc41c5838a12620d1c1c5092d063e0c781a2831306246e04105820a370a24cc60909310a0e3048f8a836f0a0c78f8f38836b06d42b581b71d6919ce0da8eb08c1706d475742838506182a0e0cf3d038117de5b5884316cd166e06786728abf280c2ae44d595ae135216bc2d7069a166a29fc9b10d21147e4198b66834306842fb450b8a162daa278c5d30a3d13be2778b6e84f327dc5b989fd04f111ee23282a909e10a9e23d82a688db24ac29f42a592060c3c486855e851711b41a2828b054919e633c8695032100264e980088a9315245b8435788ca0d5c154831a8a27144c5b74339837a0ce234bc67f0d46090a29cc3430b8114d629c853516f91a4e56b83a88d231a2443e8ae512891a3e79d81c089bb14dc26e84a88d17245c34543cb87962dca346cae302811a2e0ac8ad70c811a1e2388473022503d607a8b668d07048c5cc812488ab115424b467b8c163cdc141467796ce07d460082f2870b13044cf89a5070a0a4c5b846759a6204dc6974673860e21cc1f4467186de2dc221dcecb17be3b320dfc43b037d19be7c385e28cdb2dbc422882f030d19ae59d8b6e8cd3273c333c99f132519961778a6c83a307445cb81ce8cc71cb45b3466186c2262232fc6a30a850d7e364867d06bd02d605a81168cbb2db46f783811bf2383a32dc03905350cc61988b688c531b4c314465782fe30541184653932230544c4465182b20fa226bc4cf015a135a1b0c927125604521afc92b0d4606421a9c35f06c10a9e1a98287058a0a9a1b8ce1506e237bc6fc464f933e262a325ce050bfa381a1b4c4c1134a267c1b48b708c9318247c4464797960e2a321c6e10dbe0452320cb01159118fe156841c8c770a4408b463981360eca31ac8330d120f8a313c62716d118ce57f8ac88c632b5c1d5462f96d2011c12c81f28c5b2b5456441ef96d207bc5cc81f08c571b3c314c9a51315189e023862584b605aa124cb670c820922311c18702ba07ca310c6cf16cd187e0b481cc8c3b20c441b81ca8c370a040ae821c8c33059c27184aa8c2f0484030811c8c2b3adc76a8ed706de3a8c1a8453f8dae14fa309caff0789184604d83ac86071c74181460f934a26322ecc0b9022d12567c8849b088204fc24a8f991f520cfc225827d16661762135cb7315fe09aa2efc38517c20e1a2eec9cf0dba26222b6cb6902e207dc0f7455f825e04622aec29707d1074e0e9855c82ab157c6d08b691b1a07fc0aa8da91b7912560e9856c88ab177424a41bf8bbe17740df431d83a60c72141c5dd050506f62af8454835f15ac0de41a38ad606ba0a9c55f02a6068c71241b58ad606d223bc56b08ed06262af81888c1b157c0aa41058abe041219ac1530ad6157c19a8f088317157c2b581530315001e0a9855f0ad6001a1b9c55f02a60dca027c55f02a6013a0d6c1530abe15ac0d68ee68367157c0a981b2801f157c0a9800e8357157c0a981aa8297157c0a9814a805b157c0a9802d1bf5116e005845a88b3002c22c444183a61102136c1d304d911360e9844c863f074c18f433f83a60cfa24cc5df0931125e2ef8496838317740e041c58bba3d040e2460b8bbe3de2304c5df1ef5181e36386cb022918164da814087b31b1c365815882f305e41ec4603822605f415483ac8c030a4c20c8343070d17fe1b88dd91bc517f64068809023117ee5b587ef0291))) (q (q (ReplayFast.packedGroup 6 0x10cc77f87611e22124c25e81a30382192424e8441027e06c40cf827d0b62112c251833f0966158a07ecb730f3a2b5c2b983d907560ffc1f183a30c6e0d0c43b8159128a151c29c8beb01fe02743604003895e12b420e8003072621dc4b8894481bf2dbc2b2805b00ca2dac3d4853d06b2171c5b388330d121d1c18984af01be12bc1ac85c716ce26c434480fd09ca12bc1ac85c7106619ac3c78447083a12b40018551064a21dc4b883e71106056a07ec447083a12b4001855110ee25c44a28ad7055d037e3558b6c817b1b0c424877880cb2d9c4d88b6b10661a242b7878315ca14fc53c8b73068e171c2e0877113e227bc30383e30c6e0c1c07687310f4a151a02dcb6f166e2dc45b7805b16ce2dcc5b5879d13da11fc29e82e915ae0f2c501868910660f64352831304c61cac0ad8b6909a6151c08b809d0f9a092c27f85e680b72dac5b78b6710661a2406f8b710a7a1ea4174856506ae0d642e38747017a12bc2588b690aaa060c02d806501f9060e0cb81950ee6044a032cb710a7a0fdc2ec83b700ca1dcc2698165083d03f626f8b710a7a0ba41ac85c716d22d9c367899f07c6111c19385d903f218ba02dcb710a7a2dac5b3868910661d1c17483590b8e060c1fa85d900b603f20c1cb710a7a171c1ac83fd07de16c403282f881fb1b9c26940df8aca037c5b740e19436284c3b840df96d62d9c419868906b2171c5b8856f0d9e267c0fa83e30082037c07080df16e201045b588330d122b941ac85c7072621ec36c8beb01fe03f42e0866911da1e3402a818306520602070cb6d0cd21e343558181055a19342cd833b02b60384210456596de15945b347a988fe118c3ce467f9d5619fa3d3c7991c1d181658d8a7d108218122ccc5f10b311df62438f110ef9107e5b881130be200d42cc82fb083e02d229fcbeb0a7d04f6698813d1a5d1e9604e86c088af27b422b46c988722df2254c0cd0d91128e2548bb7094517fe0ca85fe8f471b3c3cf47a1984e061a3cfc779184d1e765b98b310ea91a6634c8b6a8f3716943964799870237c23c3c787035d1e5e04c85f087a7091c1e94311832a0c423cac25b02390f7627b82170285038607083dc8f2301540c1478f8d8e1a6c3e181868f133b2c4838ecc8f0f1db421744a5894a2fcc24f46a79d963b3435c86a681af035c1f14615855a1b8a159cd8d16d236840ff82b288771d4421d86148cff3afc3ba4539936219fc4a28beb0a711e0e598856f13da115a3c0c99b13151dce22387728eff0d0c06a83b68efb3c9c22a868f09c7192424a44ad895e12b427185d88ef7389c0d247799066061a3bbcdbd0e9913ee2f884fa8df705f437d47759daa1d42159c33705651b26364856a8ee7025c1d642f393620bca3b8cc2714d91dbe1598de48edb0acc1aa429f8686087c14f439b873609f2186c27b15910a7e1db83b3053e0c323b5ce23031d17661db80650bb11d9e19f85e085ff026c1cf42fd96e20bfc5cb82fc836706cc0d7463d8182025c08e42f3840e0bca1cac63d07291d964f28a9b184e115a3b1c54f16d11d8677d8f0d052a3c8a2b8cb370dba273c3ae43f993f215c20e7c3ff07f217dc0e74311842a17fa109c31104250ca6194864c8b972b5c2e5475f812e044a3aec99b13251d6e5718add16fd1d661a884328eaf2cbc110475596e62b5c1cc475396de1e12295cecb0a563b323a3c4a9094a16dc3a34733900a2dfa392cb6f0f0919de4cf83e28a931a8c34d43d38496045a1e6c3d3022e3c641e68f1a835b244c0d644158586264a193cb71082a1c92179c5490c7a0c9a0e4c67705e619140e44007800e10ca0e7c169039d1bfe366863707c51aa64768c0711e11a9e48181188b5b112c13e45a98b5216b45be466f8e6619ba24ac7330929074e39981d28bc71ccc2f144338d4e10ca0a9c6ff1b92054a242c6a709090a163538284866b1a9c37f8dc90d520cd2003c6ff1b92001a1b9c6ff1b920dca027c6ff1b92013a0d9c6ff1b9206ca007c6ff1b92003a0a5c6ff02950ace6e482b2805b372437f802c88b7372422d400b9b92002c6ea8dec827f1ccc09f427d8e6609f23a8c6a71dd51d3e6e48dd28e9b37246e8471b8d4e3bb2384c08f04691ad635a8b710e360bfa35ac9b10c8a0f8a2b3c7070e1223a218bc3171116301c4e288ed1202159a189c1490d69084e189821304ad069e5b98405178a069a38dc4310e3515463f685508e97267c59b87498d9e262a006c0350186003235ac3ff082216dc35a43d5806a0f523a3c1690755159659b83a6835b267c59b86cf0bc902fe2528565094202fc252418b9b921a9c37f818b08661cd40d645e18e6611342f045cf939e26322dfc5bf0b9e1a72215c42b031d1d165b98ad507311d0e5eb82f48e8302e404681168e7f00cc021829a8e7b2dc429e82f48e732dcc48e86928e6b10ec75b47339fe2174c7f944599b92374c22c43719bfe0dc2398cb6b11ea23ec10386850e531ca4396472f8b622dcc2db839d18820ea2396c1f518060792125c7f304962db21d1c7ab07460f8c06f825e8e57066c5b447298756097c1ff45ff82ca05d22f5cb6d1be237f42ff440996e60d642e68b730bd61022393c13d023d1c9602082f68e3f10bc0d7471d852616c4254471b80820f8a11ec081011a08f238cc29305fd1c5e1da8bab076d1c46149849e8e1b) (ReplayFast.packedGroup 6 0x26c327432d96e62bfc19645db96e6176c4f6820a8f4b27b43a2408983e200dc04447a38c6a2dca3d0c06900be08d23cfc2910945038e4568207114e038a398c287070d012e025821c872b11240298616829b2dc4103839502990f3e60183ce8c0f181c5b741df93ee077a01bc1f1006e05aa0f5cbbf03d51c6659a87308a5b2dc429687188f3b24ac0c141df965e2a6c3484011802e00440ef85cd0759176e2db8ad5034d105e20b81e507be14042ed83868f33114c223898c8f2b134c08b454196ce26942a0478f855a22541d84781885a16d4149838e8ef3045c14782268d1b114c4e383b2887b0e6c21e868d0639093e4e3824e8ee726945b84767807a00c408f46318c622daa199c33316d501f65b4811709ce01f40f7476396d206642a785c5065e1d42199cb6f06661b3c5b3475196d2139c08b817103dd1d3e0bd825b047d0cce19985f30cd61d3c5b389a505262dc23a7cb6f131624c4499815a8e9b139c0f845dd8bba1d063c5878d045d1cce1048115045e10a2398c91d074d01c603480708e5b0f04386838a8e5307dc0b781f08e3714bc36f433396de17cc3358333123a0e9c5b3418f83ee07ec27382a3031d0cce5b78333126224cc0ad43338cd617cc2bc859116d22d9c5b7883305020574367819913161304199838e85f31b6c17c471382ba0cca30dcb6f1066186a20ecb6f105a21140c3436d96da21241b64231934a08c420e422d845a2dca386c06b00be0eca36cc06f00c20eca323c647071101c603886470db119760de8b691b4236a432e47099bc617ac6ff83f08e03007c00c8091043e0eca37fcb670d12267c0fa46e7938e225447446d980e201a41c446c18ba20ee235fc17d0c211af6048842300de047a0c7c5d905bd00b60d581bd1b521ddc6f2802d031e2daa35bc2a90c2117867d481a9867e06a226bcb6903e2135c2734153915a0f7a027c04f02a516b604a87948aa31fdc262444d9d4215420d4c44d0bc216b433581a884172dcc1178b2f073108166d98db516d2082c10246b5813a1c4c08e4081811a020411a439796da05bc1cb46138c262dca07ec9a5125203f2359c3b308a623a2357c21f09da1c322adc50f05bd11a61a786ae82730bbc29786ca82430bc42ad804704b204e409043239f2211a2116c5c9045906765b6817b03390a861508323064108865b98b3504411ac65b98ad70c69081610281168d271a4c5b9431f886a19ec0df8f85087a3e6c2ca84b70bc20c7c346c26f1f4d162e7c8826f0b15022e040808b03dd1a2e0b7823e8cd32db412d863c8cbb07fc3bb46518b8e1afa326cb371325192e2e18b7c8c7b2db42e4817b046518e62e686bc8c6f27b432041bb9bb2378c0dd8b6a8c6b0ea4620839889cb13945b5462f9c1e069227dc4fb022518260a581ab1a3602f468344b18c1612c2303c6c307dd166e5b7859b0b83246c48f815a8803211420045a796621a2a2cdc76300062dbc0d68b6686270c4c5b5458f89ce073a2c1cb73166a1ce22b9ced90895158e15688e886e72dac1b985628acb0dbc751456387021c7a2b0c5170c3e1aca06bcc3101ae049a2a8ceb706de1d62099c60707dd03be31e811281d703bc0758132833f25141a183c3084504fe09f819e8a9317340ef85a68a8f2cd415845038d122d9a189c68910660c4a215c3590a05054e215879902a514fe15688950d55140e223850285631b7415845398ce63b0a160cd31058234ba281c5cd0c7113963448833075506ee19e818e835306a40dd44df8c3e0eaa25ec65d0ed512ce0a5833689633b0c256ced9085d016e3ba805b0d720d44325871e8953279c35844938c860ca2242c09b0d0511ee5b682af0226078610b81e08497092c3848b6c878f2c241e341e196da096c0f044778d8e1522235cb010b7911a61418f9904de3ea425b876681a3034423444658196033c32841b5819212a20b6c16d036911662358476836305b423b413f827e06c20d4c13f0351112e38d848488831c6c77f442f8e363bf20c4c1890e9d0416082874e834b38a40d244219b7e1d320e4c1c916cd107e3948b6683d307a45b942f385e62dc21fec7a316dd073e2c181ce87eb1de45b743ef8f3e2dba1f3c6ff16cd0f563808b6c879711fc28140bd817a2dba188c47306210ede3d08b6e84e719f413943a38e5a2d9a16bc46505ad06860d08b6886ab0d1423d418582d2061219dc0710e810ca64cd85e4864f2cdc3c042af85a60aba192c215042e17c217dc03b0b1d0af60cb819502250abe0cb83d484fb09f45b340638466018c11d427d8d6a0bea0c7c7a70d6d054e0a9818e84a718d45b341e98b62075c0d341af938e15820c1c9c70ca505567028e0704a61cca07fc9b114fa210434640fd965e272c15e40df82aa1d32032c6090e99016e76b87508007016c2b28b6f16d615bc5b38689106626c407e856516d62dbc02d80650f52000c1ac85c70d5612bc2d884a2800715941ac85c716d62dbc02d80650f522d9c4d888330d122db422380df15ae000c2d884a281bf2dbc7ef8b3701be3a845b58b6f0aca016c03287a91e0a3ec470d8d8d0c1a041422c874f1bb2379c22e8d05035618243a68de306e211ac23b8b6b0cba38a40d2860b1c46063c7558ec508f207a438d848516da0e046f7826f1efe2da4159855706aa3adc217836f1d7e06bc76a83510ea2)) (q (ReplayFast.packedGroup 6 0x28201ecb6b15362cdc3c589cf0dba01cc5b989f704ee146c277824c80272dbc59b86dd0026046c5b482ff16de02fc01e8b6f166e2da44e785d50afe02243c5403d81fa2dca009c29b02ba13fc28985f70a2d00462058013002e02a40f480330026029c05482cd16e202941fb83eb0806103401e8b69002e000400a80750ba22dbc008804302b614042368077099503f659b85d103f607dc27685f501fa139c237851505461c5c49483ca81fb1c3407e8b66817f2da417f811b00d61e2a050c9970261023623f85b70af6082a044c4ed0a2a139c5b380930da60d8411783b30b9a2dca039ca9b166e1e2c36e89cf0b9a13bc2d88279034e146c536822f04ee29f41588997061901ae0938570807b2dbc2e88b2f16d200f4332801700020054008878b0f1a056c2808643045e064404e86030d8211b44ae806b02c60bc435684690956128c039811304fe0c6c263845716e101e60b1809b043e1b0203bc09d0c0501d60b18485013601d2021c9290d7d00f62b78a9b0ba2088a008cb2f00022da403b8b6b165e000400a8b690022058c31089cf092e0e341c383bb041e15fc03c8b69007a010c4fb89ed0ba205ec2ad85b5099e123c2458555017e1c9405081c680f30e64499815a80232cbc0008015013601d403c857f00220e1c494878b092501e61078399079224a42eb86aa80ef12144e78b670da624cc0ad407593ee1744360855b00de0bc2009c03316d20fdc1f5840b0806103416d814f00f2053c201840b05b600cc5b78b3716d62da41fb83eb0dba13bc00980570226050c03a821500e601dc095850116de2cdc5b5878d045e14f418a863504160ea423781590bae11b4386811709ce064c12381ce80eb2dc410a807300ea01dc09580570286140436e8b3716d21e34124822f0ae208941e2839d0a2a0424250829706ea02244ac846d0e09022614b8b3702561e341178505042a0f1438683b3022e07bc10d815a80272dbc201840b05b62dac1fb83eb011a004c094821704320b8a03cc09b04b60474341805500a601e45b4825b01360b6c5b78b6b0a02015c0338113028604ac03b807500e608543c6824904aa27dc52a846f0ba21d4417885550a96045c27382df07a20ab41238245048223a434680bb16fa14ec25385b7039d01e65b78b6b0f1a0f74395878d0f16004c03c807500e60854124848d0f0a1cac3c5878d045e2cdc5b489f7140629540ac846f0c8617442a282e10d262b5c0b9868109e21f6c4ae88e9046a1b644bb80890772067a246c22104aa007c2fa43dd822604a410b82e287730a5c001425596d2088410585b70a2a045c394856f0ee20bbc368410984162b441178b370ae20e741e286dd05de14dc29d87710ade042412a838f091a08dc549830d13820932112c50113ee0564237846d09961744386809d0a8a045c36884230b1208940c942e382b22cdc3c5815b045e082c1e28505041e0a5c1f482ad12b21bea126c22f0416264c4cb835c84332dbc3c6408d96de053c201840b05b62dac08981430f1a2dbc2058403042a04ac2ed822f00ea2cdc5b483eb011a27dc2e8854505620b844cf8b66811b00cc2058403042a04ac2ed807300ea01dc5b483eb044217d400f8023032608640468089049a15bc177877085c317d41388589032609a4112c555048214ec06a421b813a150c5b341ef825608bc5b483e9055a25641d6821b0325053e201840b05b600cc5b483f707d610340b1822516de1b7459b8b6b16d2140402b8113028604ac03b807500e613dc17089f71406053c2e881ef139e00dc2b7851f076e1e340ad822f08da132c04e870f0ac60eb2170cb6f166e2da40f780370ade1dc434882ef03f6147c36b8622844b2dbc59b8b6b0f1a1e2c11782250252026410b815902b6082c1e28505041e0a5c1f482ad0a3908965b786dd166e2dac11287250e562da40fd811300ea01cc3118031039a2d9c158853d0ee50b6e1ee8b7280672dbc17182e10816100c16d8b6902f600ca16dcb7308ea13da112c83316cd00ce5b58b3516d2103401981630dba089427f851e844b2da401981990a2200da0f7c4ff10662d9a0b1c25b0f4d00ce0198b6b0a4a2da41fb83eb080610340f781630ba2100c1f582d116e22dac0f78b350dba1ea44e7849716d206642fa82250b6e14545b38117017a1e82112c033166a1b741688b7105b6273c24b83eb0bea015c263812b05c6050c10f8b6b09de14945b483f708060894049811708de18d4494822f0e2e1954156820282c7026c12d868302c62da40cc8b35123a1ce434987550d6211fc2a784d700da1b64580823482c7058c10f85b707160e3c033863a82c72da404d868304b6066459a83b904b624a40b143b98c6a0e641d4847f0bae153c0b184d7160201b42f34225939e2cd41dc83b3055a24a415883a9132e268c112825100aa23e447747a9966a1b7427f883316cd07be5b4819903ee2da42a781ee88df1744172403396d200cc23785fe84931e342ed403385a22dc41fb8403081a131c04c83d70a021ea45b4809907ae14041248b670d9e1a0c2d68033166a2dac419822b0c8a1eac4e381990a5e1abc21147ab96ce26940cc8993125214bc35784228e73174c2e687388f5304a459a89cf16ce2dac4d286d3106624c41f381150f151846156888d0c210c361ae830c8587095c16182108f4f) (ReplayFast.packedGroup 6 0x11ea032c065056606ea15bc5e90bde2df2044c8f911ee022415b84c487af0d6435543d18d9e0fd21e7cb6902f618921e1c9130ccd0ee670d877a837706ec70d876a85bf0274351844f0dc502c608b821f05460e3c05882de8047187c5b58ae509c900760108023003a16c40d343af8cee2d9a1d6cb6f10920eda1d4cdfd1c250e665b983470ba90e5e59b860e871b1a24381437995361dc21bac21f022e1c34323435b8ba617341e4406d82de07dc0364287800a008c00e8b670686106414686d506ce2dac28085b7106603b41d5830302d2053c274402d850e00b20e5c03b03f6072a119cb6d02f618f411985d3078907260e48b72867b2cc431b433b9066080a194c35f02b5050659a8a77107626a456781408647263461a898a8637272c330430d86c2060a027cdd9009d031e0638b7283a31a740e8430b80a20e1a14fc443053d0bfe2e9857485d314f417442ed843e191a174c4f909da087c01d851685c7082408a888f07d2228c35442e193fe223c2ae42dd808e1c9a16dc9a501ea2cdc3148c3513190b0e117862a840316c410042b18b6e16c403a42919efe1922025cb6903f6012a13fc68f0cf609f60e2832284f305745b480470e7e06843af837a84ef16dc14985de80b73afc3ba805b1d9909566ec8b6b1bf20cf46f8824d8c120aca124cf99093a1782122c54d08ea0d6a100c5c7040108de281827c846b0d3c26c421996e6279c3a2406d96d207c45ce81f280c301840368234818f27b410c40c596d62b5c34483fe813f027c06280c716f908b615183bd0761089614884e10e8d088e2e383470b89086e1a3839884332b5403a419d84d2067210ac00509cd084e280814884072dac34285fa83df2dcc2d88463045907a62608b7105920cac29641e3819603240ad41c995fa0f1202dc77500b6240c76541c7852a3c8a0d3c463033b045c178879e832320cc27f417d953e05f20c4c085043d060633e83a282fb276413b417996e20f3c1ed414f83ca0e8c0a1c04116e104ce5b882d509e504c62e68505045e2dca095c5bb0c95046e2db85b10415043e5b985f90ea904260cc85a08207061c5b4815d00a6066c0b540fd871e130420c874916cd03460c48db3020a18346c68bc31b6902fe5b880410301013e0278b6a805b05f427d400f801e00b2054c15b16dd029e0998b6e814b18e45b940a3925211aa050c0c902b502260878550810b1ca45b4407d9662177203cc913065101de23e821502f101d65b983c9186e0e62039c15d0d69010e5688604807b246423b403381960342013c6c90efd004e2e883ae8023009c205840300222dcc2e6830b0b6e004c5b882d3059a13dc20684eb01320f5c2808b6716de2da45b58b370d9e20cc01940278ba2009a019cb6b02f6010a013cb6f004e280c0098b7100222da401e812902b5009e206840316d200440098b71004e2dbc019803d01320f5c28086dd02f62cbc5b58ad516ce20cc0214033804e2dbc59786dd00662dac27f883316cd01764998542808713fc1ff819d0fe608fa01ec2d30be2143c2ff403380262dc45b4801105a600cc04c85f10a1e17fa019c01316e210342018b6900222dbc597853d02f60fdc0ce823f007a0f5c02183d70a022dac3f9802b02d200cc1f940438a0201a45b5805d0fe6066c055858e807b0b4c2f8850f0bfd00ce4198b66805716dc18a8bef0e21009e5b7840d07ee2da412d809b023a0154242816300262dc416382cd05a600442058403004e174401e806d014600ac20683f716d2121420180330022004c5b882c7004e058c12d85d1007a01b404d811d00aa2cbc54d853f13ee077c37382030a7a0ecc055872b13020cec08b84e702ce0e5c0e6861305da1292015c17b05e200ac23f846f046e0b7c08b856f03ba078c2aa82ad048a02141238b6b11d205d4346811301760f5c29a8501062a073a015c53d16d2096c04d819d02f6121401e806d02c62cbc3c5878d045e1cac0af81130252056c308855f005619042f685b708c61522015c3ad01560de403e84bf05d1009e2e88b2f0f0a27b43c5878d0e5608bc5b4809b090a058c3a7806d004e008c1518078804f2da412d809b033a045c273808516d6074431685f716ce1f6414040138ba22da40198011002610340b183f7090a096c04d811d00a600ac5b7805505fe100c01e806d004e010c0098b69081a0fdc12d809b023a014c02a840315361b9c26183ac808705ec178850f0252010c2b784d105461d44395404388fe2cbc536878b0f1a056c11786110afa1192013c163090a096c04d811d00a617fc597805505fe01b40138a9b0a7e27dc365878b0dce23a447688a306f226044c188f511f61e34214812f072e046408a867916d5009e051806d0bfe014c02a809b08de05ec17881170a8a15a416f8237025e09140b38113055a15bc2aa81e307ae23b44748501040e25dc4c1868d0cc602ec5be853b004d00f604d874e80570044205840880532a4c28c402783ea17dc0e440138022102c2048b6f00261e2c1178b37139e1b4c5b340138192032c0ad401180662da41fb83eb0816100c2068011023600ac01382dd00520b4c5b882ff00262da45b78a9b139e2cdc3c586dd00d600f423f851b14da1a443328a7d16d60234044861f0c3a073424484ef030e0e1c1c7884d0a020f0c2b083f30206084c1618b7f0e0e)))) (q (q (q (ReplayFast.packedGroup 6 0x1602a80e501b600145b8806700be023427685b702ba20cc2da85b304e2168c01388490b720e4c25b8214804f16cc2da8b730d9e057402a8b6d0ba22db427681f903fa05ec0b587a10aaa139c1518437004e08c2046c19b02ba0a6a02fc00516e22694367883300be023428a84e6811b066c0ae80550535019e0028b710d9e20cc03380ae80c3018405940678336057402a829a80bf0f041c5850102ba015402f806707461c1c04640af89da26940ae805504e2168c2d885150746139c383813700be02363cc811e800b039406d80d300aa054409581d9000a05442768160800b2dcc0028177126224cc0ad4005906613b40ab85b702861b3c0ae853d052609c42d1878107560ffc0b4828d09ce00142fe841f0e7a039c04680ae825720cc072815109da04ac0ab85b702ba01540b580db04e2168c3c0828d09ce00141c9817b16d90a362d985b702ba0a3442485b9096d0a36034805f0bcd055e149838e8257057402a816b02a207dc0fd80e501b620cc14685b70256139c36a80050a020e4c0bd8b6c825716bc0ae805502d607e40fe80db01a605ec5b688490f2204d432c85ab025606340ab84510e02185c16d843e851b054427680e501b6034c367815d00aa0e2c1c7828d09ce01c402f80670bce21243c8811f06f61964223818d0c1e10fe39280be826b024409a843f023d097e5b685cd0f41058614985b1071d05460ae805505361caa072c6cf106603940a884ed095505460cd815d00aa0a6a072c1510d9e20cc0b0850101b2097c25c85b70756039212fc19b02ba015414d41e58a0216dc39784c3075505860b084ed04e105860ae805503360a6a072c50101e20f8c0f2899901ba1c1c072825f0f22001432c84e702c2019c39b44b989da054407886cf10660e2c1c78501051a0f8c0f284e71332037438380e5026e1cdc39d84b901b21e42262c19b0535130e073822e82a305443678833098613b425544c38336057402a829a82a3057402a8150896f1af4228843f0d3905460cd86cf05260544276829a89572dc44d285a307c50e1e14985b1070d0e2626484cd02d50546419838902a216dc1ff449d80e60fba249c073009a2da2247c69b02b5048e42588450eb5023e2b78691000501be047842b00de048a0a6cb71134a29e40a6448d934a08bc2a3443792520df219cc91d159109260c58434838f10dc0e38f290382068c124427d9e523c8c0db81c104f9095670d8b6903fe037c3b7825506710e261c7838916ce1404218883307c5122e54d86e68913114c4e3809b01550b9623182e4830320cc0c043f788a60fdc4c443eb89820fac4c5438d90660e3219dc33b16d5120608a8361112614221f0cb670cc61a141f0418b85661db438f8eb70eb2115c0c5426196e216c420c826086fb26942f241c786fa071a23ec3490dd5112e5b383ff075614c41d142a18aae014c22482a085a314cc168430f861e19c2210c5730842112a23bc2ab0ba2113c378442f895a10bc210c7351d7d0a46148849484bb044c12e871a828719140a1414b829610846d082b282d705ac5b443399bb22dac3778339070237c43b6446d8c3a137a235c53d0ac10f263cd8b6686bb0d7413d83c888b72db427a8668843b114c4e3833682e32da40f8821d02e2100e023821e844f118c113404f809e10846d084b286a3116c2014287835606f422e83a909010816102835080430084143442f9db610ba220cedb0881112e76d844a87b719cc1ed44698ce63b12204c60b07b5069670881a4867338443b540d181a237a2005c0d1001504160828de6837b04146f441ab820a002a0a5c1ab067103be0d581bc809f052c19c402d81de2da200ac0150059003e007804e83cf079c5b9415788a2055a1f8c92908110f4648e8468872f0f445b7427795ae09da100c34704010656367839682ef11b45b9415f88d62dca065c19502bd028606580a082db386c6d080d116da37bc0bb860902da19741f8424d96de2cc4126446d96621e92126cda101a2037c2368e1b02da1dec23e824d08ed0b0e59882c2890b24bc32f440388ba100a240c77b02d9100e201816c87e30fc43bd426388fe27b4131447d9bd217aa23cc14b037911de6f48de506e1042623a810887532db46f78381075111b60058de908b911ae59889f70c250fc66f48dfd07e111365b781979092181a0bbcdef16da002c22f845d0702376c6f340ef888e0cbc0238195032e03ba0afc17702bd10f65b586890c6110ce2268b7085f33adc75f843a84c32dc4149834f05f1055e13085c30bde055a1a8cf7f1f0a3e6c25b843d037e10d4219835106e604f42358116887b3dfc7c28595067e09b421e813e88d7118c173437d886e0df2200c6cf16cd07ae5b4855702f6100412d805303d5071e7788437038d0fce5b9815907e510ee21d877488032da40298557079d0b7e15582de84af2dbc3c2408996da0224200825688d32cbc2e542d185a217cc291425396ce1b3c129446596e60884620858288af34c469786750cc60a92091c447024510a61578112881b10c420c85ce82d707ac0b542498c920922204c34b07820ed2201c7090ef50ebe5b386cf075d0fce3ab8b728193032c064815a83cf13d40f342bb934a0aea036c06d16d10f76449870487b711e424087351d850cde2e386e8856706ac19b406580ca06ac68241bb8002) (ReplayFast.packedGroup 6 0x2b3436d83bd1d7e14ac3ba8d050b0e19ec10240c981921e2c11740e9808e1cfc07940db81b6072a053c25716ce20cc5b6813f140a27b450180a71092056c33e82730d3e2ab455a836d01d2051c3b48299030a0eaa0c7c26f1efe3adc7d88258814f2db45b3813f052a36343068d1b009e06f41d489ed04de3dfc1ec8a03140a11fc0ff8eb716623ec47828e1b049a029c054877b1b4205743c6819b149e19f4259876f097a0f6c29c818f0cfa20cc55e8aaf0a861f0c1ff418f9fba063c7788275050a3c442438f2703461254324868f1e5e0d0c223822f0df20a7412186f708461f5c27683bd0a0e0a6c023819d05e2045c29e84a3025e2dc41038172831f20cc05380a905d61f0c062413f96ce063c5b880a1027e1e2c246413f84e20a547828ef11d6e063c5b8836f16da0e046f78d8d0c1a06ac22f8ea101be06f41d4845909060a1424381ff1b42346c259876f1bf218bc37e84ad1e223c9c70d84bd1d563afc3ba8587038207147c88b311f6208047bf826f0c92126c7cc8fa9067e09b409f839b063a162c7c281b7086a10cc38f8dd90ed908065b6820116cd063e5b68b67031e212430340218336008212cc3db0a7209d4142877c84032b543c6878b16621b3c0a0822f0cda149c2de8af104ce266420a418f96da2d9c13882951e0a3bc46c6860d1a36013c0de83a91c361dec14381ff1b4212cc3b784bd07b60a142438eb70a7209d47888f27031e0e046f78dd90eda1c7c75682f90b0e0804068819a840307040e282910e810346149853d088e0d0c37b8419070e088c23185b102c21404273861907760efc1b380d10076011c184846b0536015c56a82590402137415b418f90663cbc367819b05021a3c0ae878b0f1a071410a822f08622cc403985210a7a0e741498291068e047c1118463031e186414d804706e90a461378b311f623f743a2829084e32d9c5b68b3115ae0ce41cb88330f8a03120e8cead1d7e10ea0e5c343088e1b82010c2930a7a0d0c361883300420ba40e584f90b461e041388363022e16dc2d982ff07561c340b4844508720742168c7750c920b442f1430f85461384268430986ae10a216dcb67000a20cc14042d18b0e1b92146c01900360c3a13ac4ad0aca0232063c0c716e5097e003843484bb1b741d6425382ba0a6a118c19905a1085659a822f1315043e5b989f716621e2c0f1810e83fb049c3ae41f996e61c8c390835c83cb12cc3c340c79662031a0ecc3110b5a044a0dac689001506966ec8de2834309c40f2838e831b08bc56a84a880e30ef410f83d30d1501862e6834701260f0412f807100c1048e3b7812282f312d42514173852e0a4c0bc41578d9e2cd421b413b82760a6a0a8c6db033904ee27383a5072904de6ec8708826b0b3427e413396e21064149811f02c202d601f80b505f901566ec8de3097a3aac75f883300aa1dd42cf8adb0a5504ae04e845a824737c46fc80790349028e56a80a2823f0a4c2d886da82230e1c024811c811b3aac046410b9d963b343c486b91206242c091839281ff249c0ad40e7966a195a072c4df029d037640e83f9091d036e17f836681b30bc409d812081a70a6c0fd833681a305940b084d3043d033e59080fe817f2cc448e85ca815f03841d5408d88d210ba03ccdd90ed901ce22984470ca501564198dd90406378c35384bd0cfd01061b0837c800b2cdc00240138b8e1d8a002c005133e1b3c02a80d900260d2c05f83471316114c20380730d420fca009c00500261c5438786a1015d004e0cd808d000a267c367815d106601543cc80e500aa20cc3678005133e1e64020808d01b21e4425d885302ba034c06e810b01a2004c4c0819b00f2036c3c583f907a204540b980e708e211cc1d2844702521a1c24980cf019a029c5b340e7893a103c2d885c7080903965b984650b06088424b85d312a611fc009818f053503764cf86cf1326246c48f815a81b70a6c2e38463031d034e002808d0d9e0c9c0da891b02b5034621280f90dfd02fe1a58993131e2cd41ac8b72811b001404687150e1e1a84057408d8d9e00144cf8041011a034c3c88659031a02fc3c940af966e267c36789931236056a046c99f04a5010606e80db0719004e048837b026e1bfa005c041075d00163678005068e2dcc59a80e7001610c435d400b96e200141a3834b00aa05745b98b3501663ec475180af06920d1415e83431e5e2f8477886cf1316194c4d489991b42002c0ff87151a3611e46d4877701a21174085845302ee0a4c7bf8b73166a3f7414a815d00aa09bc6ec87091bc611644e388e5119a3c1404681f903fa0f3c04d855500260a8c25f84af09ce128c09a80e4811b3adc7668b6d1bde120c1c088451bf20a14184862f090e044422a808d1e223c9c347815f09c5039e1a38b73166a0d2c1a1862a811b2394295808c81cb16d413a40b3834204cc23e40af800a0d241a282bd02ba015414d405f96e20a4c099825c800b0014059841916e20fb402f83990d9e2cd421b405f800a02cc20d841307ca02bc02f40b38166017c0fb81fb000a10c436780e516e62cdc307832308a60cda072c0b3000a10c43678b35057e0aec05440b3966e00145b8842d084e017c21886cf0646263422980af83ee07ec2df86e0811b3adc258406788e61b7a02fc05502ba1cac14d4005966e0012013c35f0901)) (q (ReplayFast.packedGroup 6 0x4e441989f705b62dc4149840d006e00e42db8ad1159a083c1b183670a021abc097814f0b4a03cc1814039803227dc01081e30f16082a01bcb7105262cc409c8a9b007e134c01282cd05a605944768113111e04a40ad400f814e2cc400c89f715361e2c0f182db16ce20cc365809b001e0b0c223834304b600dc098801b0e0202ac45388ad022e04bc071820701ea0f843414037966204e40fd87670c9e0b740e680f50182030c0b28181022600040ad400f814e026c68d80210032000c6828b6703fe363416d803915aa2b445668f7f006e18340d5814b037a11744fb8b311b420acc3b783711d4611647ee81e315361e2c3658ef1052a3adc7d88f051e5e1b3c064813102be0f141b2801b1be2048c57b810108121bf41608155050a003c2438eab04ea115475f8f111e4e1a3c32485e31f0a19ec2c3843b1bb206ca01cc1e30f1627dc105402585f62dc2010cb310032078c54d878b0d96000c09c8b67106627dc05382db0802173418885b1007205f403e802115aa2b34558803b004a19f4171403b95362dc4149840d06c601145b88293007600fc17a85f10682026400d40458932087a010c019166200e45b3840115361b2c41982db008a0064598803900fa05f45b38401032216c43658003027220cc54d89f705261034300836300421404276846d01ca0ffc07683ab028600ec0e1830301c2041c10f8087093e0c5c2cb823c808b2dc4022888b111e056c33e844a808b23b445388ad07be159c0c34039814e2cc45b38019080206442d885cd068e078c54d878b0d9604e441982db0136006c022809b08020b0c45388ad01c6111c21583df025e00e2022c04515aa2ac40398146808b2cc400c86cb05b62a6c05385cd0136006c0808b67080206442d88003027220cc5b88045088e10ac30084ed0a0211b43b383ff075601c407085970061011614985b116620d1c20081e30f1604e441989f7042a032407e899913520da456484ed04f6140407280fb07fd00e616e821e80630c941304003803227dc5988ad706722bb457b80d1014e0d6c5b386a50e321a2405f813910661b2c3c581e3021e17e420085b1032200c40128b7108320a4c269808f010a0e4400188331536038421e40038006128404980690b2e08e2018c09b088e10ac2768377039a023c3b38188804b146c53e83c880070c445b884d30062139c08b81cd039e05bc1d08085004a0f4c11d8003051213d2018cb71051e129405c80b7015a08dc3cb83b0803f1e3c359401b842223b422986148033006c5b3801916e202843c5848c80331e1404180a70ba200640fd81f70395006600c801b16ce1b0c598883309fe066c086829a8033029c04185d10062006400f81ca806314f400d8b670d86029c598883309fe066c3c680830ba205ec1ab80d502ee0a6c01881cd007205940b3847f02b211bc0948117008a044a018c54b0aaa0a4c20c8343006200d4178809f0b46031415184bf022e1d1c0c98247029103162e883b10132156a04fc29307760ba410f8193048e027c06284990426180201cc0a702f617440cd801b16ce1b0c598883309fe0354149808308320d0c16d803908a6063409f816a831b15bc17a88eb115e156201ccb67014e020c0bd85d10336006c3618b31106613fc06a84190686063414984190d5e13b414d803900220c020c6c5a30e2e0a8c25f84af09ce0dac235416b8b4605aa0bbc3430ba2139c0ee846f045a119c04c85990a1d05ae0e6846b0d4a16dc1c7413f8d5e13b432d40d5861e1d32041c07d00371e1400d80a7006f0d0c04d8447084613b42e886ab04b605ec0cd829b03e2011c2aa854b097e12bc0e581670326090406a85b50a76186425382930f062dc200dc01b126224cc0ad401b814e174404d8b3116ce01cc37182a30d9e262c218862b16e2066c38c825b02f60a4c00d83cb097e177c0b580370ea2020c0ce401b96622d9c3158b710a7a0a4c68d84790356363402781bd08ba3a8c0ff8da109661dbc1b8845900e61c64778819b1e5e029c12d82951e0a386c3bd818f02ee063400d813e831f09540c78fdd068e16c40a3419d809a143a0c6cb3113da05dc1ce8619066d061604d85d108b60aa41eb417989ce011c311410380a6155c19880d2814f2d9c0538179020505c6276818702ba066c0b841798886066c0bc8a0305ae014c36788331662061c054835300ba0e9424e417986862cc40cd878b0f1a0614117852082072db45b380a70aae063423f89ed14061b3c4198b31030e040c05482bb00ba24cc5b887d705be141c1498178831b2d9c05385571662066c029856d089e1b3c41981870c3605743c5878d01a60b0c10a822f04162dc421887450a7a00ac0dc8304830b155c029844f0dee1714273861a81a30d2c10d40a79662029c4fb8a9b0d220342079c88b070503465b680a7030a2db459880a716ce0d1c20083ef02ba066c09c8aff13ee1ab4079844701a2051a0c2c0c902bd051e23186f705ce067409fc04701a5034605f819b0eca03445b840f396da029c57f8b31017e27dc356813916ce10043c6878b07de212c3368347052a3c1470d8d8d0c1a037c0de83a90ef63bc475b81ff017a346c6d084b30ede12f429c82751e223c9c12683db050a121c6f78fb11e5e0b0c0c680c90d1e2dc475182151efe18cc0e28649052603f475589a90862) (ReplayFast.packedGroup 6 0x612010c00316e617341ac809b088e02ac1eb825b06221adc26483a502c601bc3a8819a80332dcc2e6846302f6151417283590622096c04d844708561adc1d2816300de1a0c1cf81170176079c27a81930bde04b412085a8801f001c04d825b00062dcc2e6800f166e2d9c1a38293153614f41cb819b000a007c27685b108c61864201829a801f000c5b98463000e05ec18885cd04b6026c007835906ae0c24157847b074a085c03f80a5047e14042db87f307fe20cc5b3400f80062dcc007800702f600641ea857708c614f42e682e504b619ac149861916ce20cc367819b0f1600840308179022d006600c819716cd00666c6860d0006001c5b984630a7a096c007866b068e37640828f2f04de3e4470d8fdf1f623c1468d804f0e120d443bd82950b620a4c30c806507b62d9c41983970f161f1c0108ef100320a1478884871e4e1a3c0e2849b03523ea47cc86491efe0524280864705da13b402384c4801f000c1cc40078f0a001c00780031fbe36340ff829516da2d9c0cb8d1b005a37647828b7106de3adc70d8def16da0e0430681ab08be3a840d88483009e06f41d4877b0dfa15cc24387651efe3bc42568f111e4e068c7d88de3097a3aac75f87750b0e070432480291f0a06dc21a84331b420792016c00f16ce001c5b68b71019e1a244198a9b166e1b3c1fe878b083a1e3442581fd024e26fc1fc80dd022a1f0c34a80368053178c33581d2801f00a47788e1b1b1a18345b68b67032e346c02781bd07521dec143800f08320a540ff800316e60d641c08def1d6e3f7c7d88f050a7a16c4149811f005a00a45b380070eca000c5b9800f06b210641c385010a7a20cc5b681490fe60e640c9840b026500b67bf8b371a0a36840d284bd07b600641428f11090e3c9c0d18dd909663dfc7788f050eda1c7c0e88587038219242f182271f0a0a3409e825f036d00a6149853d16da2d9c0038b37005a1e2c067868910661b3c1fe841d0f1a212c0fe8127137e037434c87c3005211fc189402d852a3c1470d8d8d0c1a2db45b381971a36013c0de83a90ef60a1c6ec8de3097a0f6c75b85391d463aac21084871d7e000c5b98007001e14f4149803b1efe166c2d88689106610640ff83811bde3f7c7d88da109661db402d84411e223c9c0d18d0503161d840e086490bc63e140db800b07fa136c0ae810b059a00b419a8675044d00ee344883315362b940574039809a0e2201bcb7108221a6453988f901d60bca011cdef16da3adc0e8877508ae0dca007c7851b1a18340ff8b37000e1e2c7978b6d1d6e000c7ef8fb11e0a386c6d080df02da0a540de83a90ef600dc70d8d8d0c1a2db406f81bd07521dec14a8b3702da36840ff878b1e5e0e046f78eb700063f7c7d88f050072001c70d8d8d0c1a2db406f81bd07521dec0018295166e05b46d081ff1e5e3f7c78289e50eca003c1bc8ea31de21024142848716ce065c1cb8d1b108a212c259876f097a00647888f270d1e071479782951e0a18340de83a90ef63bc4259876f097a00647888f270d1e29dc59b8b6d070237bc75b8fb11bb201542c3867b050619bc682802280733dfc5b381970042346c77884b30ede12f41ed8019050a3c442438f2708aa1a3c32485e31f0a19ec2c381d10e3e37643b6403796e23a843b2836f08121bf47bf8573090e11545b381970042346c77884b3095a1dbc78884bd1e4e3aac3478ebf05a1008e12481be80431d2c3c68126801f2cdc2e083a716cd001e3c28b671066000c5b9800f06b22db42e3800716e2065c223802105ca2cdc0118ef10e020e642d88689019e066c3678397081e10743c5878d02ba212c07481fd028e1d444df82ef0b3605cc47c869880473c140038b7106de3adc70d8def16da0e046c6860d0356117c75081b109062d9c0cb8d1b009e000c0de8021026e1dec37e8573095a3c44248826f1efe07fc7c88fdf1f623684259876f097a3aac75f87751df2071c219871f1bb21db2010cb37000e2db45b3800f088e000c5b985c706b21c0411184e71066066c1cb815d0536011c0e5812f04060532003cb6700062dcc00783590b8e2db40118b37052a3c1470d8d8d0c1a34140a581bd07521dec14381ff16ce2db405e8d1b1b4212cc3b784bd07b600847788285090e0064788800316e6088c00784470b8e0d6438084e7070237bc7ef8fb103360e5c0ae80050536011c0e58751025e15bc25982951d6e3c146ec833b0eda0a9438f81d11df23c3413e84350316001c7518d2f03da23d407b861511d9008e23183990a7a0d5c14985b10cd617bc2f482690e3a1b7c05e84470e02072c18483a5008e025c06c812480432d9c007844700062dcc2e383590e02088c572868909ce111c419819b0d9e0e5c4cf800b0f16057401180d705360bbc02387510b36156414b89ef033e027424740199d6e14e413a400f80062cdc7978d8d0c1a2db475b8fdf1f623c146d080df037a0ea414a83b900ca386c0b683db0a72003c4198b66801f003c59b878d0f16049c1d38b66801f3bc413a82851e22121c793827f0b0e097468d84b300ca07fc5b683811bde3adc0e880790e3d000e0018477014d000e00c81df03362d9c4198019153627dc16d8b310d960084007817d0d86000c28d8a7d03f206040ad888f11da229c0a9400380322cc4007807d06862d9c361817d0006))) (q (q (ReplayFast.packedGroup 6 0x1065b6825b01ce0b4c2f884d50252015c04a8233125a056a00dcb6716d22dcc5b7883300aa2db412d8051009e007c29e8049008211fc025801b122e1a2456b804d0e55006e5b98b69009e01045b7804900aa2db412d80510023007c23f804b140a280c5b48b6716da039c1578419052605ec29e88330f1a066c0ad8265025219f41128747009a16dc36f81db02261b6c00d84af002101365b6817b0b020eac1ff816904960132020cb69003e2d9c0278b6f16e6012407382af08320a4c597853d00ea0ac456b8021093205940ed86db071e010405a405580922d9c5b78b7300aa0f645018485015101560248b73165e00da028cb6f0f09013e5b780c7009101361318794809714f4134404996de2da40018b6a805b274c01640458d9e2cdc194892706f900c6597803115ae2cbc580833880872da4029815d06a6007409d401f96ce2dac5b8804316de2cdc3c6801e80872dbc0018b688083055c5b9403f80061b1c49784850a860274334402b96d2096c00e81a709ce011c14d819a803f007c015403b8092014408e4031938e1a5c0188158807324a45978182806f2dcc49486c480631b341e1402f96e624a459789f7039100b642583c680131b3c3c6800880571b3c020402980622dc200bc3dd0229005600b801480470b1c150402195aa00aa00fc78b16dd006e1a681348033271c44688f280272db40bd81e08023189c045811680132cdc1be878b06c1001e425800880071c945b3801116e2001c00c80030332153c419828102ba0cc429986cf065e007c011800303322d9c003854f10660a040ae8331065e0f340088ea303fe007c38c8b711e5e006c00c801315aa0082009cb670d9e20cc59a82b91a360e047828e1b1a0a03bc0d58d8d029606f422e81b11b420acc3b783710ef610247788285090e3f741408f7f08aa376412a808d1e221e2c52f878d1e4e08bc1e2868f0fb21924009402396da17440bd878b0f1a008410a85b715aa118421887790f4209da010c78b14be1e34105401f800606645b3800710660a040ae854f065e00445b8801906622cd40018a5f04420a4c06d401b800600445b8819916ce001c2a78833050205741988b350d9e0aac1648053089e07ac1908b6d03aa0ae404886170d7a0fc437680b28033000c0cc854f10660a040ae8331166a14cc3678475066608c4084878b0f1a0b54167822f131209e410e4007966e2d9c3678833030e001c5b9800500320d1c00181990a9e061c0ae8331065e2dcc2e3821d02e218fc52d88e880332cdc00184750b8e06642a78245055619441cb815d089e0cbc1a385d880232cdc00180070a9e11842c48b67134a1b3c0088019057e0aec0ad401196ce001c001854f08c216240cc86cf1066061c0ae8010803320cc140815d000606642a7878b14be1e341178521065e072a008cb73073217cc3078453065e0cda003c75300222dcc2328b67166a007c280867d00320284003401980320864498815a80331e3400186cf166a008c104801916e218043c5811a80331e2c08d83690429001e00c8b6d013600445b9800716ce006400f867d041208345b68833050200141048b670d9e2cd44d286bb10660a043c58a9b0086046c0ad822f0e6604c400d82e111f2229420a80f9082d007e3c6801116e62d9c4198b35003e08640a2822e803f000c5b386cf00222dcc59a8021004600645b6809b00222dcc2328b67166a001c0108b71052620cc00f84310342000c0cc8b7105d20a4c2978b6d10660a04002815d166a1e2c54d89f7045e046c282801b004a1abc10f81c30102127a00fc01116ce00645b686cf10660f8c0fa8143003d008e1a58349068a1aec397843100bd00860088b7316ce006459a8b6d10661b3c4d283e704560e8c35d8143003f000c2978b7310660a040ae8b3503321b3c385809b0f320b7435783b30ba61e2c117859c803300445b380190cfa1e3400f401980222dcc59a8b6700322dc4001852f0d9e20cc140878d003e033402e8933065a1f0c3d1847f0de60c5200fcb73166a09ac3c5822e8033000c0088b73166a2d9c36788330502001c4d283e704560e8c35d8799028600642e886cf00062dcc0cc8833050200144258b350a5e269454d82b90f321aec57f815d003e017437c89330fa20b743d186af15a22b341da80890de9007e5b98b3504d61e2c117401982ba1c043b14011966e001c0018b67072e00140cc8a9b02ba0d1c2e380110e262e9c00f40139d6e3aac75f8ef11e0a37bc011818b0b0e0c7a008c3470dee004a003c0030aa62d9c4198199000e2dcc140815d00962dcc23288330502057459a86cf0f1627dc3c68a53041608bc2db8ad502be0f145b685d3051601b414f821f13160b0c0f48431070a2dc40b9805f00b203f2003cb67000606642a986cf07de0574029844f00f6034a001cb3716ce001c227800316e6066c1cb815d0205003e1298396800f1e145b3800316e6001c016800f0022065c0144011800e00b4010800f805a2d9c419800316e616c41a3800f16e2001c2e6801908c60e640f786c30f1a0edc0cd878b000a00444e789a507da0fec207806b06aa143439685290a8213d447a8119005e04bc058402d96ce000c5b98347001e2dc400385cd032a114c244870109ce096c5b9834702f607bc35b821709ea0af402681f28053173412d83d70072) (ReplayFast.packedGroup 5 0x130419140078022001c5b38009003e11d45b4854f002a08c401c40078022001c5b685c90026002400f8b67003a006c00a8b68803b118c00e8039046a2dbc0d681570a7a00a200ec01516d1006e5b48b6f16ce001c5b680090072004400f8b6b10662b54598817b13da24a44e386cf0282066c14085270b7a264c4cc825101e2052418c867d02d2008c03b81ba802b2dac0018b6e800f001c0048b6716d22dbc5988011003e0a9c3678b6b0036028c22683fd0336010c0bf400796ce2dac0048015007200c40088347003e10641c38501138e2d9c1af8929165e2dbc1cb86cf1066001c3268b69108a00140ad89a913320dfc54a824e802b006c5b540138022002400a85930b0a2da412d817b00562dac5b380110012007401c801f08321644010811f002500ae031801396d2004c0088009003e00542c68579009600aa009cb6700222dac0048593003a00e45b7803f002a05ec00f858d00262b545b7833d125a056a009c0130046000423d82bd02ca05d2011cb6f02b500765b58b6900062dba00acb6900222d9c004801d00722db45b580210046007c20c8591023e0584149844d0bde17a42c9858d0af20abc06584a3088e00541dd83a50241008e5b580110cd62d9c004801d16d22db45b78593007e2c044f6862d125a056a00ecb6916d6000c5b7400f86c2271c4c4400987322dac5b78b69000619ac5b3878b0f1a0c340048b6b16d2007c157841900222dbc5b6817b04b617245b383470006102c0d6800f00c61e842bb873109e9003e5b7878d0f162da4001836116ce1b3c4e380110026007c15784eb0e562db40f5817b04b6172441984d70ade0edc002824f11d2056c156854309fa04aa004cb6916de00443358b6b00062d9c0208009003e14f42d884630e560a4c00e8419068e003c5b48b6716de06b4001400f823e05442738047001d002600f8b670cd62dac5b78b6900060104226872b0012155c01186cf07ea0574197803680132da4008866b16d62d9c5b78003008217cc00f841916de1e343c5872b16ce2da40018041005a007c1af840b138e1b3c1cb800906c2056c183864d0a4e10740ae8005111a093c1f489a9133223bc2b7829716fe0cc417e8adb0a160b62020cb6f0f3a060c07f403d934a0c8a01bcb690aae0e5c0cd840f02ba0e543a8402196de00f42d3878c80372dbc0018b6880232dac5b4804f16e62dbc024801b0022006c5b98a0316ce2dbc1ec8049090a02a2008cb6d04b6007c23f804b140a280c29e8b6916ce20cc3c2878d0336056c00882650cfa2b5c026401b80362da400f853d16e62cbc5b38b6f009201d4010816500822dcc59780370091)) (q (ReplayFast.packedGroup 4 0x2da41af8007005e2cdc367801f0a7a066c00482930b62019c3c5878d02b60ad40008893001611345b3400b8026014c0088001003e00340ed8419074a1124089800b0221004601e83230cc213042298015006a075c089803b06d10026007801f0a7a2dbc001800516ce001c0178b370d9e06bc1a381ad008a118c14985b1001200940a8400580062dbc00b8b6d003e2da400282c708320a4c003802f0f161e341b0872b166e2d9c367825b00da0df400840178032001c0178b6d0f161e3400d85b1003e0a4c5b4831106c22cdc5b386cf0636014c00b82cb058a08a41fb83eb03ae0c2c0ec401796d22d9c3678b370f1a1e2c3958b6d04b601b400f801b007a001c0178311002e1304191401789e6075c00b401b96ce1b3c59b856a80172d9c419801f0d1200cc0058015852614f400a40178526005c17e401996de000c0028b688023007c29e8b67106600440da82f6802f047c0ea40158e86136a008c34f026500160038b670d9e20cc2458005076d003e5b38b6f166e1b3c001878b00221e34007401382ba0ff2008c01116d22dbc001801316ce2cdc00389e506be1e2c367801f058e10641fa878d02b600140138017052e0bf41958a9b0031004e5b681eb0023000c5b38b6f10661b3c0038b69091600141db400396de000c5b440098832) (ReplayFast.packedGroup 0 0xb6b16de000c007800516ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080084000004480000000000000000a000a000000410200090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080084000004480000000000000000a000a000000410200090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080084000004480000000000000000a000a000000410200090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 45, 52, 58, 85, 87, 101, 103, 171, 174, 178, 202, 207, 219, 235] 0x800080084000004480000000000000000a000a000000410200090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j8.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
