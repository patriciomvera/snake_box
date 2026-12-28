import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x140e7a284)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b875) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x152874)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x16e2cc53897)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14be9028a)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x102159) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2bf)) (leaf 0x19a31461845)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1656c3298)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84506)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa15422815) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x185703604)) (leaf 0x202304588a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14b866)) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11318f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b616c2981b) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f86e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xda19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x114195) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 60 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x142e7e4fa)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234466891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x154878)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2444788b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c678cb)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14685c)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3646a855)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca592)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x148e8a288)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18c7112ae)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1626bd296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31833) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3646b897)) (.fork (leaf 0x19623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1736df2a0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x141e7c4f6)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x1141bd)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14ce9228a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10f1c5)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14d86a)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619c31823) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x188f0a2ac)) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1616bb296)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1021842e859) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10e1d9)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15369f28e)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x87))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623445883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1706d929e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x144e82502)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15587a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c436869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x14f69752c)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea35462855)) (.fork (leaf 0x13224444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e8ec)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c288)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235469895)) (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1646c1298)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe61ac32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1576a7290)) (leaf 0x1ea2d452835)) (.fork (leaf 0xba16c2a84d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee62a2)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1141f5)) (.fork (leaf 0x1d62b45588b) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 51 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14167b4f4)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17a6ed2a4)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c69128a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x10c159) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x165ec4298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685508)) (leaf 0x1822c456831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1568fc)) (leaf 0x18e31461883)) (.fork (leaf 0xf21a432829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x160eba296)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842f859) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61d439853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15269d28e)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x85))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232463889)) (.fork (leaf 0x10316d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x144681286)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xea1742c855) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1a233448851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1816fb2a8)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15deb4294)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x14ee9628c)) (leaf 0x1e62dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d897) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2b3)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744d81d) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c868)) (leaf 0x1f22e45a899)) (.fork (leaf 0xce19431843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xca58d240))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1566a5290)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 47 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14267d4f8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215429815) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17def42a6)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d69328a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1181c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1686c9590)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0x122894))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b635c69853)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1578fe)) (leaf 0x19631c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x161ebc296)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61ec39833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629451883) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1546a128e)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5702e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1508f0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683504)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba15422815) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x184f022aa)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15069928c)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3544a855)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0x123896))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1458da)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x164ec2298)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x105177) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14167b284)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b869) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1528f4)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14be9051e)) (leaf 0x1762d459833)) (.fork (leaf 0x108159) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x63e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1656c3584)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(finish h)⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x146685286)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15687c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1606b9296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10c15f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19231c62889)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14f8ee)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x117195) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 50 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x143856)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1548f8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15d6b3564)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x10c16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1468dc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61742d81b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b23544a855)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x104147) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xda1a432863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x148e8a512)) (leaf 0x1101b1)) (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e635c69853)) (.fork (leaf 0x102a03) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18ff1862e)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16629c51883) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x155ea4290)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742d855) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be35c698c7)) (.fork (leaf 0x15626c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14267d284)) (leaf 0x17a2b45282d)) (.fork (leaf 0x108153) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14ce92522)) (leaf 0x1762dc59893)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1686c929a)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xe619c31843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d439835) (leaf 0x122814))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1131a5) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x147e88288)) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b635c69893)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15787e)) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1616bb574)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1101d9)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x153ea028e)) (leaf 0x1722d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5602c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x150870)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x145683286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1558fa)) (leaf 0x118a2f)) (.fork (leaf 0xe21a433849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15e6b5568)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x14fe9828c)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf616c2984b) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1aa3144a855)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16bed029c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda19431845) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x149e8c516)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021f43683d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1101e9)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1646c1580)) (leaf 0x1101b9)) (.fork (leaf 0xd619431843) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d855) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x176ee65ca)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x104177) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 51 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x141e7c284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17aeee2a4)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c31847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c691520)) (leaf 0x1e62d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x165ec4586)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x144858)) (leaf 0x1e22c456891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1887092ac)) (leaf 0x19631461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x160eba572)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f851) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1cc31853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232463889)) (.fork (leaf 0x10716d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16fed829e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 50 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x144e82286)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba1642a815) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c32829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15deb4566)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x14f69728c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea35462895)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14e86c)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21d432835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14968b514)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43d85d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14c8e8)) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1662ac51883) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x156ea6290)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d81d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1518f2)) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x142e7e284)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e6f52a6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15ceb2294)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d633c658c3)) (.fork (leaf 0x10616f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14d693524)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x110a1f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x168eca29a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xea1cc32835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 41 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 49 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x360300588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x18bf102ae)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x161ebc576)) (leaf 0x1822e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc31853) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145e84286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1857032aa)) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15eeb656a)) (leaf 0x1822e45b899)) (.fork (leaf 0x10115f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646a899)) (.fork (leaf 0x10d18f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f195) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1942a835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14b68f28a)) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2bd)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x164ec2582)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121892))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1776e75cc)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa664ae8a76852f29fc69a8a7c852b302450d8a7685272a246008a78851f0724636428d915a09f2145c9f31a6627da144caf915f6055213eca0313fa056213dca7f1a6a29f213bc5ef0b6909d62f98c1b18dd09c6543827084e7100c202815284cb0994532827195160562136ca19143a0552133c9f518e109966398a6102262992130c3fb07ee054a12fc40107fe054a12ec3d907be055a12dd133228507460e88f6e84b307447b6425783a23daa12ac1d11ed109360e88f6683130624741424783123a02122c1891cfd090e0c48e7c847f062473d4199833239d211ec1991ce508ae0cc8e70845306647374225833239b20cdc19b1cad08860cd8e54843f066c729421d8336394210dc19b1c9d08660058e46842f06c46fa4215836237ca109c1b11be108460d88dee841702846e9419d833a370a103c19d1b81067e0cf8db4836b067c6d9418f9b4a06d40c78d96840706d46c9420198ca251a0f5cc650db902b663180ac80eb319c03a41e797d61b6443e41e39812077e4af8b1a83bb3e044b08f8283a33d8c0008f64838f224c44a8897113205640e1ca0d142232020dfc1c518d906f657e8aff02a906ee63588171a0e20520d7cdcb1b9a02ae36d80ab18e5066e725815f1c9906667348e6b029b31b40a687d518dd064e72c8cbb1cb506367428e87031705fc63641899cee05bc73c41019c7238dc6598e0e814b0404711400b801638cc71181870016065c0d88e33014a37946fa8e07001606c40508e33014a38d470d8e1d1c1e380c6f981bb1bc5061e6578dfa814b388c6ed8ca31bb9002e0de80a5036237dc0cb8de9035e37640ce8dc9031606240c681930332061c0059141227e3562005c00b1acd061e0c38d74833306646bf4193832636320c6c18d1b3906260c48dac8317066c6dd40a58362065c050819d033e382c7068dfb1bea37946f38ddd1baa370c6da81bf031e062c6ca8d971b2236140528d82837f36943b38da0837b06c40cb80a11c3e388470781b71c0e37d46f381bb9ba6372c64f8dcc836f383c6548dfa836b06d46c0815b1b0506d60c58d84836337ac0b38dec832f02840d78dd6814306c40da8197031e062c6d38da91b4236546cb8d911b0a02846c141b5833e36da0d8c19d1b8906be0d7819f033636e20d7c19d1b8d067e6d780031b6106766de815d1b7d066e0c481971b5506260c681891b3506360c9818d1b15064e0cc81931af906660cc819b227e44f46ab419b801635920ccc1871ae5065e0c4818f1b3106260c681891b1106360c9818d1af5064e0c98197227a44ec6aa41978016358a0c9c1871ae1063e0c4818b1b0d06260c681891af106360c6818f227644e46a9418f801635820c6c1871add062e0c48d770316063489b91351a9d06360058d5c8317061c6b541898312062c89c91371aa1062e0058d5e831335b40c3cc671ad1002e6318d5a80130024682800a830b0024681800a83070024680800a8303002467f800a82eb002467b800a800f0024670800a800b0014648800682df0014647800682cf0014646800680070014645800680030004644800282bf0004643800282bb0004642800282b70004641800282b331a46328c7c82af319c6318c7a82ab31946348c7882a7318c6338c7682a3002c6308008829f002c62e80088287002c62d80088267002c62b8008824f30a40054125984e002a091cc25001504865d5800a823f2ea4005411d9742002a08dc975000d04664b98006822f25c4003411592de001a089c96d000d04464b58006821f25a4003410d92ce001a085c965000d04264b18006820f24dc0014105925e000a081c91f001503fe3f6800681fb1fac00340fb8fd2001a078c7e7000d03be3f2800681db1f8c00340eb8fc2001a073c7df000d03963ee800681c71f6c00340e18f62000a06ec7ad0005036e3d4800281b31c2400340d78e0e001a069c703000d03463808006819f1bfc00340cd8dfa001a065c6f9000d032637b8006818f1ad400340c58d66001a061c6b1000d03063578006817f1ab400340bd8d52001a05dc6a7000d02e63528006816f1a8c00340b58ce6000a059c66f000502c63348002814b199c00140a18cca000a04fc0070cc6001204ec0070cc2001204dc0070cbe001204cc0070cba001204bc0070cb6001204ac0070cb20012049c0030cae0002048c0030caa0002047c0030ca60002046c0030ca20002045c0030c9e0002044c0030c9a0002043c63b0011021630380088107181400440818b3a002203fc59b001101f6255800880f70da4002407986ca0012038c35f000901be1ac800480db0d5c002406b864a0002034c31d0001019618a800880c70c440044061861a002202fc15f000901760ae800480b7056c002405382b20012028c1510009013e0918000809b047c0004049823a0002023c0d30009010e067800480830334002403f8196001201ec0c9000900ee06380048073031400240378186001201ac08f000100ce04480048063020c002402f81020012016c07f000900ae03e8004805301ec002402780f20012012c0330001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x59c385448794ce31ca242ca6318e5120e000832c89032994639447f80061ada0bac17515dd0a2e1458c7088fb27e4638447793e631c223ac15f0251109e2138c72885b10b4639447182ea12ba215c42b18e5072e0e58c6c835706ac63541a5834a31aa0d0c1a118d5069e0d38c6a835306a4635446d82be1eea235c81518d511a64078c6a88a3205c63543d5902231aa1e5c18518a5087e1ea8c7084270f2c638419f801231520c3c15d0d89037e10f80df1c8238dc3ca8e3881bf11441098e23030e084c711845101be067c70a8dfd042207240d78207036a10541018d8f192a36420c3ce0f1c26061c0cf40df81be37ea233d02706f640a20d1c1a318d50a561a6829488cb23b436c874c88c731b40bc8145037d0c963448324815b02ac056445f897a054a22dc0090c3e192a22ccb751a722db220ac4151b45084e1098e2a88031004883445588024412228c2131c5906be0d78dce839307246ef444f97162dd2226c235197a08e2225d0e11726438a02fc13700be08da1f0cfd507c23f5a223cf0d11363c3a222d027151a40a2221cf0d11423c3a220cf49036e3d1a21fcf1b1e3a3c347878f0119ba3be221acfd5140a3f5a219c88518dd01362bf8b9b18e101260268049037d0fb613e83ed02b107360e68c6c88632fa45f28c80885f0cf42ef84e488532a245428c808847286c50f827688330cf42e684e4882f11cc247846e87a305cc16782c285f331bc37982a4843315f40b48546842b262c34089c484171fcc3fc8154836f0be448c8c6e8363083c10681528337125424b86f30efd066621b8a8d18e5065e1e88c7083271fec3fe81548313056c33a40a598de1f4444a888881433f541f88fd68017064c20b818903320674733819b042a082c00580a1032e06c47238e371c9206dc0528dfb1c721cbc6e640a59ba6379c0528dfb1c721d546ee40a59bea378c6f98e091c360294717420b8416380c10c81011c2d085610c8101042a386c718800b1c91105e0c68e9083273a9475184171d26064c74a4417833a398c11e824704430634747419d8442105c1098e31033a085470e44179c8a084c7158e231c8638e465a8e368427067470c8e17036e067e0c78dfe833b063c1058e04831f084c20b8419033a067c20a818e883306bc6e844178392378220ac4151b3e1a6c6d0441598e231b46d080731b3d001e7aa80071ead104e7c780051f2110367ce840d1f3a0e147cf440d98e226047cf440ba0c22b948314409a1ae2e1486c4401a206174488043ffa24606148924217a256002489642158416382410b81c9032e3792105c21507fe06bc10543ff8392378a1facf0d050e3c3a0e4cddb0dea37720e2ce371c721e9c3d0815880ab1a34631805480a331b40e2805103910fce0b3815687db250c4e643e580020dd41f243e9866e10921f2c33506590f8e59a8b2487b31c3c33e867487af1c34387815487a7031c0ac43cf879222bc17243cd94be31ca1e4c8b1116a09f21e3c3f507e6055a131c26318dd0f164098c6a81971e0c06583c38f1e05620f8c1ef03e2054a1dcc54b0aa631fa1dac98f132605521d8c551097613921d7c4b509ce0ea628a851702ad0e9e26884cf02a50e965058a1502b1032e3c180cb0efd0e8e5308c728743173425c85c0859b2a041668a76873f09ac0ab42d9826a0b621cec517026a13aa1cdc6cd0e910e66413882319010e5e6368c71068215f418783cb038a01bc1c9c05102ad0e463898abc870f228c44e8c8086f72a7454b815886f3261457e8b6e86e7177c212436b997e072a1b4cb29165e32021b3caf515e605521b2c3cf18e10d8e7608ed686c33c341378f0e858331bc3e882c086bf2a0468b8a7a86bb29a463942c589720b12194c4b306510d5e4ae835686b731b40e78cc1051d0d6617289c681f703ec63542ef81c20bba1abcc0905122c7a1aad0eb030243b21a9c18318fd0b3606682cc86a342d485b8b35166e0562189c95f18120c4a1a7cff9201d0d26837817520e10cae886832a868712e42db434198e215f41e7433386460c9c59040e581ca445a195c0e522290c461888c72865317342df4327822a04644e1432591e21c443a543238212042c4e1431d98d623c418e432195e20c7e60587d116350c763fb80ec863730e4601891518a903b6635881301da204218bc31718d503ee07d80ef101d038e0718c6a86331c34362431781fa03c4407431598e215f41e8431385d229da188c42919ce10aa187cc6d0afa0a3a186d0b50a3242da185c9c51a6e270a184ca991901039688881832225038e07180e5101d0c1e42c885702a90ba651882e8860b1ccc39e8784860730dc62a430194022e1c4e342ff8efe346c3c042f590a6213c0aa42f191e21c443a441e395e2078a177c0db10210ba65178154839f073c63642e798de223c695888685cb27fc5008c8085bf1d2468d874681af035c0ac42dd97fa301464042d989d2339c27542c583e60b12168ca7f1a8a29e2166c11b02b10b1e63889f11a6e27ba132c26518e50b162e785bc8583302c44242bf87a631c215ecc6b11e21fdc15b42bb927e271215bcc6b0d122e0c40842b386e60db40a942ad98e2056413e895313ed0aae27284ed00a614540ab42a998da052c2bb81be821b29dc0868a7c854b31bc6068884854731bc09f8262853f057c3e087f30f75)) (q (ReplayFast.packedGroup 6 0x1bcc17c80e7093d17d644985f48bf3342c4e545a198de22542d045f5913232022f9d01f20690d361a684828be331c413e815912a611f205fc3d5017e11422f5c20b16dd17a685690c08bcb257c5c8847c833306640ab45e189fe13f4072850304420cac12345dd912e05622edc2fd18fd175e34385d5970617464e38d2f1391172e367818681af1bcc53e810d01ae1e122e3c897093d171600081548b731a1c4e380c7078916ce33d8188894703fc07584a28b631a143c7874e890f09c40ac8943090d16b63c686e90f0916ae0fc85d30b6d08662a882188b531bbc0c3456b8ad6151a2d3cacb0d12169636c88fb0e91168e3c686d30e9909461258251037d0136026857d091916863e884a28b3f2dec5bb459d98d6069465c81aa8b3719fc0c445998fea1fc40aa45978d0206222cac4b7096a054a2c9c12d0b23051c23a458f8daa1e343a6458d82b209f44aa847c8b171fdc47241f182a607c4094436b98da0dac147445f8976117a2c3cc0b18dd161609c855f067a10bc67c84e2826b04d40d4458191ca08144888c6e8aff0cdc241457b866a054c09784c3041215c60a28474834331ac2af8139034233140d1456f83a6075c0ab456d89860e2e2e685c0834f31ac02581d7034d0e263908186820f0e241c58152820b041c0828b1a8ad342e412c4567a12242aa2b2d0912149091684190570489158e81690408ab7087480e4557a0064072284d003202d13de7ed8ff0800f001c7e244f59f5e3f12206cfaf1f950936126840c89e73c4c79344f19e263cb2274c4091df913767738efc89b73b9c781423f847e3b5a0c6c18d1d65136674c8eb289ab063475644d39d323ab2268c4cd217613dc85144cd881613dc853440b8816133427a90848817102c84944cd899a09142799058899b110427890428883104c274902e8827087426e9018843b087426d9004843b080c26c8ff2840707742208fdc83bb001c2098fc6800f0774101821d000e3de20eec1dd1f61080e266820309aa3cfa266c4c509a63ca2262c4bf09a23c5225fc409099a3bfa204c409098a3ba2204c23f097e3b6211fc225047e3b0a112c18d044a3aba0c6c21b031a3a6a18cca310d96057442386ef0631100648d86e287ff18d42fd40778c6a01da02bc63300ad063e0c78508836b063c71381b5081238fa10dc18f04360ffc714435586aa1002282c3550a0913fe27f85048aab42c48634553a16643122a5d0b121891516845909e8a87422c84e4541a09a095a29fd025207514d6811903a8a67409481c4531a04640e2296cff9202114967e88fe68a473f4c7f3451f9fa63fa228ec2431f75074679981d08a373cd40e845159e163c7a289cf091e3d14467858f208a1f3b7c779400b80163b3a286c00b1d991426713821a831f14240c78e008a1337f470a4217a236085a123d119042d08f688d911e8443446488f40df81be3ada0e4c0df1d69002e06f800b1d7106760e48e9c81bf14241108247047a037c0ce8e648a130724750450783923a7a10bd11d042d039688780e4880343fc2004505a1fa100222ad0fb08a9140e87c845486ab43541aa44ffa1a60d5220ad0d1082913f6867841484b3433412c44f9a196096227bd08f081713d48404257a0be095a12ad05d04a90d2682d8349081641a21a4c34920ed13d627984f520aa102c83244f5869241ca279d03f09e340ac274d01509bb400426dcfef09b33f64220cfc3082707747d642439efe090a115cf7d045508a67bd8228881b3ddc10e41dd800e10342098f7503ba3e12209c4131f2510362068fa083a33d140e842119e860842103cf41040d093679e8202800f135412680071e7611047a54007800e3d6226acf2509a73c44268cefb099b3b94262ced5097f3afc11fceab044b063474b421b9c7a06d20c6c409031a08fc1128e5d1c76086a0c6c18d1d11102671283ff9bfa38420d7cd91035d096e6c781ae842f096c10b83ff2251085e10b913084b7096c20483ff224d102610b912e86ab0d54874840921bd0d561aa90f2882b1054873840921b910561aa90f084b30964872840921b509661aa90ee84af095c205906c84af0d2483d425584aa102c8354255869241e2122c2450816419a122c34920e9090e121824503ba3e32122c4131f35090e2068fa8845708ac12181dd1f15090e2098f98845710347d34229845208ac0ee8f888457104c7cb4229881a3e9210ec21d045207747c3422988263e5210ec40d1f4507460e8821d08823d4a10ec0071ec1084612c821108823d42108c0071ebd081e12b820708823d3a103c0071eb9080e12a820308823d32101c0071eb507260e4824501be398411541c9831a3a320dac1b5048608a410e8e5e836b063474541af842207240d78207036a080c20a43d984160ed40aa869707b104a60af8179028a04a2257c2cf027208da1f1c95507c512b60af84b7025e04a2255c15b07b10b6628b82d8865b000419a84b506590c0e0af8177028e04a2004c00906050e6e38b839a8953057418c431b80120c6a253cb7d17162dca0b0c74b1a221d420a0c16f0a2e05040e9813502c112962de8cf50b710bbe1778c6a81ab059c06a44a3911a31ba250c88918dd127e4458c6e893b221c637449b903231aa212c42518e512660008938892f060c6154491800a25da246c9ef18e106160c2863c8917) (q (ReplayFast.packedGroup 6 0x7aa100c33f0401136628384d88d171a2c63747639332265c0aa475f970604423aac4c70c911d1682482548e872bdc57885b685a70b4c164c2c918fd1d065c1868913891cfe50d8c0d14f91cf6313838b01ed1cee07b81528c43124c310846e8e732fcc1e5473189ce13b409d8b8507a9190e10286428cd315040aa456d8982130c0a9438b871615b426081528a83023c04588370cd10fbe2a0854287d70fac1f78c7e80e71cc42228c72807301cc6364037806e00e411a46c5a0620d2636290450691010e0208047046900f601e804304691cde3a68d070e9d10e648888e480fb10e403e4735909621240aa473381fa0562398d027087a40a21f7cfd507de3f5a1f5cfd71faa0fac397c43518e11ca67ea8cf11fad0fbe50283ef18e1158e2b182448ae731fc2b981d9051d1bee636817d0df51c9e3fd8af516d91c8e56d8ac11579077e5c881de8e031c6436588390e0105c60b6817102a50e161c2898118e11c7e635868912060f52386c07902ad1c2e118803f046d1c266378ef7088e3c0478b46a398d61a24351470781ea041a382d0c109f91c0e0eb81ac8cbf2fac32f439f84d20e7a2f7c5ef03e61292073cc6f0172039c06b470194561bc40c346418a9a190221fcf1d087e3bdc78046378c6e182c0ac46ff95861a243a546b39e1a1acc78744998a52055c59a84988dfb1b0c84c46fb8afa06fa37cc6d502b11bde1e187868b2305e42c84433922210ca376cc7118da019c2be836500660c3a372c8ed0db21d22371c84117d62f8224cc00302b101fe4ae8498805f2e0c5bc4027805e009c0e5407d80fa01fc63f46e198e210d47ef456b8a9215aa1e1c78d07851b7e3c18d150f0d1a6e03d8156868717341a1407380e61a6c63846dd8e2a1d3236dc54f085d089e6358139008b01140b881a28447089c11184e48da3173c32145978e4a1fd434b859680c30194030828e8d932b1c5678c80890b31cc5f5866086bb31cc1ae84848bc3112c2f044cd8cee18040d785ff04b613322a0c6770a8109163008677048915a6225856889f3112c27c440b84b6180433b81af0bfe102c85543498cee0d22283c25b0a0d09362ff824c845317fc11444c584b606bc2628f2c845717fc115451d8bfe14720e4c25b0391067612d819c831b06bc12d818c81bf096c06f421d835e17fc12d821d202d077612d85ff035e0772003c1af04b617fc00344e984b606bc27444bf84b606bc25f4413835e17fc12d8412840706bc12d85ff04063fc226ac1af04b61352363c1af04b61314793423f84b606bc11f422584b606bc112421b84b606bc10d410184b606bc080440984b606bc2048f028a1f002c287455b84b617fc0d7855a89ff112c27f435588960d52282c44b0a091056225841489fb112c27e45458c0215122a1c6010a85095633b825484af19dc82782568d8b180484346c38c024222360c7170e36055235fcacf07950cfe4a2833f18e51af60ab83a90676139a35dc1a3005e06a235cc17702f6054a35bc2c319611ad61b08f1a8d6722dc45981588c0f256c3034481890a34bc24046b18aee051c0df465f9582197a357cf0d050a3c3a356ce390f2a38da355c7151bf51aa60be86a785e60b0a352cc6b0cfa1a8e47d83d487bb06bc12d8ea9047d0f6e1ed83dd18fd1a864a2842101560e8a33cc6910cf2062234fcc6d05e6052c0e640a98bbe02a234ec3e11f921a4e7d58fb28d1f3f7c7f083e11f5613d233ac0e50a060cac33a468b893a3494219467397222c6c4ad8672831f2444425818e8ce719cc340c19316d919ce4bc897f02a917ae5c185ea823f225c37384a0823b047408f8b228a1b25f45b9400b84b614343408ea70cf619cc00546818392002a33dc62f1d25180683e8af720fd096e72c813b1cb506be0d7868d04b517fe2ff860118e519de8298ad120a119d689082168ce7067406f4487890e31ca338c1730aea151a337c10b022e29fa09ac1d3026919b66058af117c119ae49d89510931170e2e18b228cd305541b387d3053d02e63c280b90efd199e3c786850b621996687874a8b8f31bc37385c68cc71e443c98c808cc331cc4a2865f8db20e8a1aecd1106b919760ac86950195196e3c686e70f0919662bb85468caf272c4e6868d170a068a254c6ed0951195647d868905bd194e4af8b268ca32e144e3464f8f2223dc3a8464d98d61a245c1820b01d9192e19b86488223271c08889c48c930d2c2414647822e042c53d42ff8de60bfa2e1c10f163517062e185c080bb01740ab45a198de302c2d045f98bf22732322c3e702ad190e2f785c08c83152463f4009980a002231fcc0d0c7b1bcc53b463ba182430c18690a1215102a605486128c733aec0f48ebc8c6f3c344528f0e836b04244e4418f8dda10ca080c18f020206d231acfb31f9118ce75d88211d79079e3e188fb03cd18be75d81db1d7917962f28c708c5b1bbc0aa461f95161ba453e461ba12a42a2304cb83170a182463546198442091a30bcee31dd5184e09c82308c23173c2e045d79406175a307c20b0bf9183657e86068c173c344548f0e8c1304e427540e7893e039c2194009972a0022303c93f09310e0e1c1837d02a507de0fa81f702a511de63884771a62099a302c69508ed180e7ff90068c033dc419f8f728bff3dc44a28f72819b2a040668a768bfb1ef423645fb981a) (ReplayFast.packedGroup 6 0x3ac0ac80bf0d062d2c24d80c7017611da0f8c537041603d407b800102a604c40f8486f8b8231ac07487bc90db255c434cb350921219e29883ee80871bc4021486585c61aa2431c57d0d5231c42208c6e90c303dc0fb485f83da1aa2268c35508aa1342096c1fd02591a3e7e08c711f6a3f24347419f95c6067a42ec6cd0951216e1a6835e821f043c13348559e1a205c78747899a2e1e22096c12d08e920fe60a81de87db174434283ec9063059c0ac4723987e2644391481b8e6e1d3c34681a2902320fc0ac45c18a6e14bc23842eb8bce1702165c2cb05d60b0a3dac00709ed1e6e5968b3319011aae41881548cef1c7433f87488c03225c44a848684cf31c41338d0d08f917fe16582ed0585178634b859a8a0720e4254444192be1102268c0e506561862220cae107fb1bcc60a803c84b7428485487b4848b140c19541af87fa1aac408879b048a17fc0d7825b088241021eec8110d560f72266c81b0bc1112e40886ab07fa1e6c266425987fa2044355879b0896096c30086770bfe06bc268825888170ff440886ab0f36102a27bc3fd09ed13163558811098914b61fe852c869f0ff41a7418d8d56063210ec3fd0d5620443cd821c800f1aac408800689d31aac40884e8897f1aac40884be88270ff440886ab0f36104a26ac6ab09a91b1e35588110d8d08fe3558811047d0896355822482031aac080436390220d8a204c8110d561022287c8110a1d002e408800b1dbe3bd22adc3fd10221aac3cd855a81cb206c072432b90360caa428c3fd1fe921264088edc908f204476d484587fa3fda421cacb0d1a1d2241fcc7112aa1634686826690671d6c3b0848c90630d9c3e98b1a905f31c4570869709190f3e4af8b24851b0f3c14682e48b7f16fc66b85b68ceb1c441e187528bbb22542ee465d825e11d2238c1390b9e1392101c71115c216b432e41dd90220ff435581dd09ee207410140319036141433a402d806200b4238482d86c23bda413cf191dc613722d9c6910b6513c62788206904704c43db481f82721eda40ecfbf0e523f0240dd109182e442a1fecfeb07fa3fac50f8fec87fb31cc1fe8fec887f3c1c21f48198e9a34243a84817850a0a040ab4815825e15c2409cc7312860f32408ced103f63b4a35acc6f1df23c1435a480f8b9a0fe42db43438c460fe41a147e99faa282c7eb45b58fd216d2406c39f0899202637e90ac8dff23e437f480789ea2016279824c90030cf42e684ec84730e7c0ab80a7047104a609881288fff31c42be838104251fd65618ad108dd1fc63558e230d5a089210dc6ab043511467768f0108a11fbe39d8fcc879b31cc56586d907991fb64c2898b02a91fae05582308fd333ec2dd47e7907a20fc0aa421b8d5a086a3f2cae50de60b423f1c46f19611f863fd846c8fbf2c8469a8b228fbb081c78b8f2a80b7016c0ab460983f212cc2e7870b075218223edc1ed0d6d197e32f8c728fb304bc2724041884a010421643a398e61b641d14149829212b2103c79b040d09363cd824c84231e6c108451b8f36146a0e8c79b03a107763cd81dc800f1e6c00342038f36080a3ebc5df0272138c67c84e4874731cc5f583a28e471c4c39147d58e262b0c55e47cb95e22e445bb47c988be153c2a345c984ea077a0c2c5c903091f1e01c81be8f8b2e142a881110f871a2463547bd95961a243a447bb82720b3c0fb80a304611ee638888ed11c9185e78d843f088e185a3dbc5df04611cce75d88291d7911461b08f16817f02fc39984508f6b42fc84685648f3342d485b8b370f311ece7ea8fd7014219123d8c099013a121a132c26518e51ebe00281588f5b08dc11982e301561d2237cc05309d9099637c82648f57005c00882728f53211442381548f4f3f541d28fd68f471f4c236466d907619b23d0cc6d05e605f4154458f8992341c2c7479d8f3a1e8c1a8479b9e720b8c79b40df81be3aa47584799a16a126485b45898b122e4463847978e36166a061c0c302b11c8650283e718e10d1e1a3848283b325841a5848c830f1c84392815481ab07640ea8c7e80871b340c3403d94ee34fc53c403782ae0e7c053803d008600dc06a479596ee34845b6478b836215b423a476d86de1db23c1cc11033d1e0648887110f091df60db82f3093d162e62089110e22162a3bdcc41032624443bcc71111c91dd6517829886132a441844773921e1e443c4477184e205644ab8a808edf432425c4767811a1d9a34cc6990d2e084a1b2c6990d2e0d923b6c47908dd132636a878d0e9d131e26384c90d610bfe57082fe8ed308dc65082388ecf082c25547659e1a0a0478746c398e610ac650842c8a2b32ac16145118a2a14447868f0f1e0a3be466e8ef6819f1d2c06787488a8b04c418145439faa284c7eb40c5818a02f43c3425784ae1512114c2570a85081e10382288393072476440df81be3b2a2a2c6c30a89090e361909a845708ac2ff82431f791d561158fb88e7708ac7db4255a0960952358c0f50e7516262c48c6c85c70b8c4818c6a8b1b163463843978dda0e5a325c37d07ee192a09ac13518d5047e08f8c6e8c0f25e4303417982f21ac22fdc5fb18dd1b3e25a864a8c1b26143064389907e1b3c1c4459382c6164a1bfc37f0ea915060498540893314ac24c459189921642240c48118e5063e0c78c6e80132b7c00441eb8156)))) (q (q (ReplayFast.packedGroup 6 0x1fb44e2460795f2181a497cf17042124b645287af102d22b60c988ac91c731bc60a88e292071cec481471b8d0a1e3c3a546e58e361b92495c6f3093d24a6171874a924f182c3578728924b2f3c5e48458879b34fc1e649239fc614b23dfce0f1c461efc3568921900a111c38b44e98e2e13a422388048cef0b8c16a86d90ced247e3d981670f4d0fb64be83ec86bb1bcc53e426586ba099248ecc711f820f8444748bb81ee151435845e186fa17821aec94306b922d685488738c7622d2251cb230b86128c0ac44ef8aa204e42ef84ee87472b2c1d1423d847a085a408d01f0a96406c45d45e3a06221ca2dfc5e317d616fa36bc27d102114de36b85368b1b31c413e858d0d2a0a2a12ad03104a9246e17987da92331d547e64913a0660952451c8a30f4d2436067815892173f046388fb50f163f247d583e111050f3e60483ce8443088412347098e12212a484cfab0a751b96565867f0dc9241e67e85b6920b040426949039f9a23fe7f1884691fb404c28448f788061ac213bc27304ed1a9e0b286a691df06dc35b48eb906a1ee2474c1650f1113e684b90a9218613f41aa823d042e201c27c830d2179239e7d5878a911b3b8c77584db111918364ac860c907b408481a47bb9826067a3c5c40d1106214421a8fc109e90cae85e832a8bdf12cc2e785ee8e2f3b8c25f8805105a0932324ca8b14fd010e38b8042825b04b435845e1880619222a2c01700261e2a254c091011212a2006c015001a1eea162c8f105890f2657a883d0791146e4bf870f0bc112de25b81f50a8908ae28d822a83a30744115451d8a361472422c1d10a3908f6072823c84430394110452d908a14b2424c8452019211e422900a8393072442440df81be2122108cf310421209e76388468e6322bc398410f821e31c22c0c1fb0b011c8e51087228d072e4434147b1813e1ec23e2c54f0f891d9e04487668c9712c40b485510cb10e361c2838c8413130c10445038d96140a25ac4b50c95165e4bf859682f305e4636460d9446183203ac03900e91146228882691970d9c46548e38fa610ca3cdc79b216d10ce63786f3086505d6506817491bf1f3c3ef80f10fc1236e2e785b6868b0d1424146f18fa620fa363c87d2181172e37885ca849b1b1c126487d90fa42d244fc40504e615b41044451913e1142262d0132035081e262820691af272c69c89c291ab31bc60a87d10fbe03fc250483798de1f4c41b84a091a3173c2b685b68fb70b3c3ed452f98e2257c29748cfa012404c80d471d836e1e2238cc7190e3a05523c4c2cf03f20b0a2e4cad90b91122e374848a81970f0c3c480ca8c27173c30948cb8fda14e40aa473995962dfc39c48c58ada11c2461c36309b51ce647e8738917f0fe43b64391987e261c56c8390917740d445cd0310e8a0d2437e9095215a42a486088b5a17a134627e84f909a122ce27e832a90a33f84428489f913e3c5a458cc2d16fe23f435f487787860f5c3a748738692430430cd09509fa42a41aa90bd01ca21ca22ac4fd20620d541a480e5212a21dc30c432b86aa13e40728455047a0cac10b48af89da32e4273481582c62052456c36708b1229e68a80a4914705bc3d948a18cc6206244fc4471df10fce85a90b706a214ac29483f2821f25540878b248b8b1714358420982c6082244ec2050c4e16d244dc243215922662b6880e87cb15b41f248938d2a1b7a394cb3709311b8642887290dc1223e7e48882911b209c1b08f16821f0464087488b95fa0bd442e81bc808b31ac2af804491133cbc10845158c5207e428a470d80661c32443cec5108d13ce279824c91073f7c42841ff9e2e220a0fec1fd03fe054a442d00720350fb656583ec91073f2479582071f6522065b98d2316ed21f635590b690f70d8c776487986c6137243bd0a9065642f427c845490eb3f547eb8543141e3202439c61909f2201e22a832a89ef201c27b48719f6a3f22437d01b1fbe214480343e79faa0f9c7eb468f8d1e2142431c855000a18da279cef718de383c71187bf0d5a1b1c27984471dc5089e113856c904f3bb4413422798d60b3c11340318dfa43dc0184045808a31aa413cef70e123c04413484b9e56081a3dfce0f1c461ab42744031a15a430427e80308dc715b430845e98b9e04e42af856d09c913362a586fd0bd21332355c5290a56055a1f6c27d07d9062634289c6830f061c0aa869703111a0e5788c410fee00ba1e4c7bf0f9e1f82104c20910290a361e4828c8c3f2fac33645c9957e261c55e45c182aa0e263778388800f001c0ee84f70b170f847d5453d95e2310460486e28a7713d427b4539927e01fa29bca8b090114be1da882e817702ec38a44a985ea12a224dcae10de61e1223bc413088a158a131c14d04c511d660586aa87c704c423a42c78d061e3c0b0402f92fa00ba162c84d0b1509d66358689170603b205dc0bb143614dc297853b0a7a14e42c48c6d15e219642be8c711812078c4af8b2501d631c4570861f18e2257c57087710d2a0b1a05dc5c118d602ec47881f905c614e44318c6c83e3255c1af40bb83f202ea05fc3c302c102ee63680bb0afa110463840439096010a05dcc6f18da21bc2be8c710a5e14dc29d853d0a7219644af85c118d6162436686d503e20b142e782750b6e13942768405080604ec098815302b60d9c2e48b2507c6) (q (ReplayFast.packedGroup 6 0x28c44b48af118da286c6398d45146620fc58d8b1f18e22d045c58b8f01e61bcc392877b12221e5c33f81150b6623d44488039024a03c449a8ae50ed90326864862b15e231b40be806b011628bc51889691436351451980d701b2034c0748a2f14663514518896900d6035c06c8b070fa24324636808b019214ba069c83f163616245a08b8b171e03cc07486f307ae19fc2d9859b00720454078890f0eb603fc3f2811b0246034c364874b138a1d3c1008d0f024d03fe63883810c5631b40be87f5072e1d2c0c482e301fe046435b412783d610044a6411983da1282078cc71070218ac636817d112203fc078896f0f0104560db82f30549032633f814d0c5605f404583810afa0f5c2d9859b00721f1c14180c9022a046408d89cb0fca1fd2064c3c302b216b406487f50e9d0366864862b15e231b40be808b163e2c940a687d10b122d045c58b8f172231c41c080f301d21bcc1eb867f0b66166c01c87c705061df407887f506ca044443b80c901b103c657287e50b5a1e1409381590f221b2408840d7a19218ac636817d02b60ddc07a851b18e215f43e4406b95e231b45188a2f21920ba423a86f10b1231c41c0806b02fa18ac07a80f70f9101ae5788d4505d21f4c58f90c9145e28c423a8b5b05ea11b407886f118e20e045c78b8b168216244b48a330c5603cc07486f312de01ac379862b18da05f407887d315ca1f9408d80c50e2901ae6a28af1145e28c44b482e90fa6432423a8b41163e28cc5c58b8f0de231c41c08b5b05ea11b4078862b01e6286c63980e90de625bc1cb8c6d02fa04ec2c4815f0e2a1ac403586f314da046c062406b80d62ccc2e684b90e8d01ae23a8b8b171e2bc43788c710fa62c7c864838116b60bd423680f10c561bcc4b78c6d02fa04ec5a08b550b1225a41688ad503561bcc864862b18da05f4638838105ea00e43bb834104260a94037806b05e6035c1b582510a8e1bb40288c6b032a1a9c3dc82388357032c3b981b719021bb44b68c6b10ca03c41e190c918da05f409d80d902ce25c4346897318d631b40e982cf035525ce0ab833709760d124b8cc6b138e1d2c32282e308a1219610f806b04311e061cb81888e8f0cdc27343978e8e04544e6418998da0d041cb816701b305641d28188818b0f0c3c087870072034c0ac8685018a271a069cc6d01b2034c250881904a221924b7c7f515ca1f9407c811b02460f0c364890f0f09035e864862b01ae1a244b689c50cc60cfc42f85d305c603e44b1496d8d1204441e180f912d71a24480874a92d343244c58b5908e9259e63985d307f2109209fc36b039a019c09f4965839a00a40df48f391e62dc2196c34b0659258e0b087510e9602ac568842492a707b40bb81310ae103f607e80f1037525465498a9b190115d65618666843b31c42ba834b042506be10e8563035e11147ff42ab82ae0ce415545698aca15a2103c2071095253e819834885332b6414c439380660e4a0c7c14d031d11460b484508cbf31cc510865e85b70b6c11b43b182720ec2459d0a1212e42a412d90c3116523ce6a48b6e8e8f042c08c8b1e838f1d1c50381c685ab0b8c16a87488d6b31b40b288f28c2f3bac35a8f070c2d252e6388ad71322257c246403f808e00fc213494982fa05942f58c6a88a3154409a4409970a2e0c0d44187876a061a103c21b0a0e3ac44438eed0812114410349478b9e12cc2db493798de24442fd49358cc61e02408d00907de2042486caa10cc519d604c86850ce9093677c824c8f371e6c85a48cb95960e6a446c14d0399032606880c90ef90d7656c835c8c733aec75e8c6d0c7224da416c13b057913c6638897d172213c21c8cac314520e420f4c1e9078913c6638895f15c212321b1c97d170a15443e542078436141c758888709a60d8c4468ee3097e081c41684f08ce3154433845ad95ca12542d64241870209023a3c5f51412071a37ccacb0d121d1a28bc1370a2e139a360c6890789090607488f1048212e42be86230fee08640be8547170a153c3448acb04ea0af41cd80dd126a1fb449f89430b721b04486464587e21912337c26d1195108e37c84e486670a243d14241897209042be86230fee08640be854701d2153c56588f10d120e6c5c2862309720c943bc8711017e1d643b089110b021f144a18c6f16c22d643f689c305de19bc211833288b7124c2f6845a928b053417c435992fa0d624a0c96113ca084a141c1b70505035e488884d0ef102e605c80d6827f04fc0ab48f381aa0732343c8f30d0d24f6319873302b1176e17685da921704ec2b840a19106242c1f380a110aa201249dc0ed074a271a038ca8900e1090625c824083e309c40f8815884830e0431482410afa153c0be8546817f1c4447880ed017d093e3798c6e84830e043148b830fee086407488f10e222b2c34482c70b1e03b40ac8b670221018e0a3817900c6072a05fc8f1017d07be120824f046d04a60f7812886172b2c344830a8ef323c43bc493982fa18ac2a3493783c2055a3b8c6330e661dc2343cac9126d01c654282710d0e01c2437c34910de40c249bcc3117ce0f2a49acacb126124ce572849501cd04ae095813d0a891f3e214835e8b830534219439984da1702141c14d037d09fe141827f02ad01c61cc83c480db01b4038819680ff0a2403f45fd8f9e17f2498c6891706) (ReplayFast.packedGroup 6 0xe0418a87ff089215f40be867901d219344ab8039078605643c2881902ce06dc05587c7051e01441c9870d00da10aa027cc6b145e28c40048961143631cc51990c9009e01e40af80c880f343241bb820b02aa056c06c851b18e231b407a817d0afa1f22027cc6b0d122e0c5178a310416002453a8a7312c2286c6398079009e06dc062876f178e2f3417a884f1316029c03e8b790b12262c6358689041643241eb851b095619e46388c6d00720e04079831512721e14059865101a60f0a062c00914ea013c0628c6d0fa60452062ca2f146231ac02781b70d122e0c0048a7514e61fb403e80c501a203ca06cc62b2191034e0b7864481a30f5c3c240c5836e0f0c63682f30bf501f6084810b1391013e03c80ab145e28c40048a1b18e628cc03e87ed02aa43246358689041625841eb851b058a12ac6388c6d00721bec0be80e90192013c35b895705c619341e1875080fb43240048961143631cc519815f019101e65178a31001229d45398961143631cc6a28a3321921c5403c815f019101e663586891706082c4b090c902aa1fb40ad859b007203cc28d82c50cf231c463683810c5605f43ff8315092603148648c6d0afa0e0463586891706082c4b08c7315a20c4407a845f0afe24e4358854d00f206dc06881b5016501e603c8c6d02fa15f437d830f009e0e4c35b806100f9031619189c70e42034c4e38c6b036e0bcc32d8159127605bc16087d105c623ec32281fb018a1272069c6fb061e05341c9816702b224ec41082e308d60b0c07781fb0231032638380f501ee1ac422f857e818b0a1422640b38cb60c14326815880d731ac019c7c10d4500a6258862b070219c2004cc6d00660ba40af90c90e0e286c6398a3314524324074803305d2057c51881bd145e0bd40358d4501f203cc26386b1001243240de82f50c5600a43e6860f0c9631aa014cae518e64324263815f0d62034c2bb893901e61bcc07c862b02fa00a4224815f0d62026457286f318e60cdc06486c280530f0c3c28787036e00e41ad87a1037e0a0c250802921920a7c3258c6a805300a416781d7032215bc40b80a7045e174a014cc6b041611b409d85df066e03642bf40098fc611ec568847308f20024864862b0c950026635820b032a31ac34480d3219215dc49c8b850de605f401480c5029a21fc177810301fe31ac3448b8505de240406d90c902fa020409380b305fa06e463f821d030600241ac40ff839600e417f86cf18e103165c286f3219205f42bb862b096a31c4570897d05a21f14062402998d6034c864817d0aee1df407f8127094211b414f87a1027600a40f6839f0bbe0cdc28b81890d7906563e6860e8313029c119412798d61a248648577029a036c4b281bb105207840ab816702b204444be86cf18e103fe34f888d094103c6053822e81b313ec27340d3865e0d1a064c37b05a102d668489c8816707540f281ba806700cc07940b183ae07a2031c98b03261e5a019d0c900660e141c08c71105e2d6c28d4033945243240358a1b18e628c45198a2f0162432450d8a33145201ac5178ae5016a2d6c0648493006631b4315864a806731cc864858916b62d045ac80c9096a432431580e901160f5c636817d01921bcc3b785470d6231ac636817d0b3600e433f817900c6051c0db82a10396164409d81bb0d4a0f544108305006502c63f18ad108f2262c06c898b219203a433f84c718da15dc49c8b85138a0cfc0be808b07ae1bcc1bf86b1028e02cc864898b02b618ac0db891101a61d9c0588c6a816703c401c80b30f8e018c0e582fd0542164409d819103761a946358821006503c635890c9098e31b44c5808b07ae056c315859b0ece064c63580b10542164a06ccc71105e2d6c28d40d3807206dc0bc86b081a3196c18282750749032628d8c70816b03240358a1b18e631b451980b4819331c44c9882e816b1b3c25b86b0816307dc1e8406f98e22e44297406b80d628bc518896915e231b45148a1b18e6351451990c902fa18ac05881fb0ede2f1c426883b17721c3c33f806f219218ac636870f169a2d6c059820b064231ac06c83d080df16cc28d859b18e20e042be8547170a2de45c58b8f00de1f4458f821901f901be636857d070200e4315817d01d219fc079870f0de631cc05a81b705da0bf4179806f070218ac583896f05ce03243e283c281931e143a78ae501a21db41cb815880df2c7c0a681cb00661fd45678ae50fca16b43c2806f02b102d61c0862b18da03cc0be82c30df60b8c0a686bf163e25bc067874b024e0562058ca2921922bc4636817d00d6056c0458a2f146225a450d8c731a8a28cc0648b4d0ffa2d6c059820b016a02c4592832118d60364297862b01e61bcc069876d15ca03fa069c6f30ee60e0431580f1122e034c3fa8ac7159e2b941b486f681a703a408889c507860cfc3a582e30d6e174c1d881f68193032415380d3029a03240358a2f146225a406b90c880df2a543314033810231cc1c0862b082e19fc019875d0786044423c83ab07721b0c21d82d080671e143a7874b15ca02ac17187e30d320d9423d806f006631fc13f85d90469049e597866281ff1f943c3811b078503c6065819b0fea044206cd0c90c56022c0db82fb0a5e0e040cd87e30eda2b4408880ca81af1e5c28d80390df631c2069c0c914524324315806b145e))) (q (ReplayFast.packedGroup 6 0x173c0658c4111ba236c2de8273182e0c42065c2b1053a173c1008139046202ac0f48c6f122203cc07b82b901d20ad439580cb0e560b02065c6f305ee0bfc0658c6f05ee0262065c0cb029a197413985b7109a24dc24f80e711522b940ac846f159a16c2065cc6f0de62444219849d118e22a4452815901960f0c18243118b821972182c0b702c10bfe60b8c0d0b79026604e8099013e30540f842f79436287c46d4201853a1cac15880e904010b0650b82c085db15c4637420198d623c410087bd0156173c118813b05790b6642187bd03450b2e025870285832b0456c898715790afe1e481f081731f4405c41fd8262005c0fe85cf0e150ab660b8c090b690a962d388fb0db2346c37c42a185ee15e422d416f95e605ba14fcc17182a16f41028c6e839f1bac5458a82839b31b40e68c9b039d0a663798c1505310a3e31988310c710a2e4a985868507213421c407b88ce000c03d427f841a1972062c2d9018909961bb8938843b06c410e425194060a2a127cc711406181211fcb91079d08e60db82f3049e1dfa11acaf117222db2119c273039508be5788b910d01087e1a488fd2065087648385ba818b055c1d480c484270e1c24b42078f3a1e6a061c161019e030a100c7110b4d07ee57e81bd0d2e018a0fbcb9915ce0c6a05ac0b5139906262ef818883df0d843058c6e83d71c4436a8acb0f1a1a24478875283d3173c0fc84ae8393072475d80df033a3a547498ccd1d7907966378c190bed01c60388c6a827f04fc63640bf817e31aa0f0cc73159609920eac84d0ef5074e2fc8656839707cc36841878326061a0cac08f032906ee0458332837308fc10341b5812e19d20d6c5b918d502860508c7081232afc33b407f812201fa0d5ca170b91034647880d08067024c019406f811201ba031c08900c504ae007812a835328742e5419b8a6e31ca0ccc3a318e5064627c88b283072444475416f943214e20a5ca1b0a790506007854482530db4196412797121a1a091c4bd025104665728940822b22a449641119446181a085cbe91161042648b87ba8207132c2f04043943a010a07fca1d071101ee03d902681e30814165401d803a006431c40ef8046007c31c40d99716167a06bc74d05c6206a027c4eb009e06a2015c21f0056084a043c1390abe10ba040c5cf0c220b3c0f74079982a18f2035c25d00d5016e0e6896500b501ae63882bf1936087a02ec9010795009e2ef8337076100268648c6d004e0e04004862300a712e410c40518786258a026cc6b17061a2418e400980a631ac5c18a31145e01340c98c4118da4324013857d070200246378a1b18e63514519862b02fa0bcc074871111e21a2418e83c500a20a7415882bd027631ac3448b83063a23c438890c90702057c57f806b05de1ac436785d3066e12ec3858963069a139c3c68499163d01460aa87ed00da018c06b8679158e2b3c3fa8039029a052c572828f105620945788b79171e1b240288a750dd2017458f405195e2014458f812305a101761b48158809b31b4864800918de28c4517862b00ba034432690c9001231bc5198a29143631cc013838101d228c4029804d0fda28bc0aa805d18d61d9c01c862b18da05f42be82f308c61ac4147841715e231ac5c1820b02aa19fc3f690c9146618ac1c08bc9040a133c5bc86b70a8e2e2c5c782e300ca021c04083c500da209456886c900f20d4a068c2e310bd0176864800918da31bc0be891a809b28cc50d8c73004e03a4636800918de28c46a28a2f15fe0132019cc6b04162e0c019404d82be43240be862b0702246c42f8c6b01f203dc07a86b105c6082c5c186890c9a0f54177813b08be0cdc2ef86cf069a258c2738b1f166a0f0a013cc6d001231bc5188d45145e4324638897d01b2009c0be82f3009a03443d0803915c203cc48d90c90c5631c44be8c6b04162e0c344885f01f20b8c32683c51052017415640d3940611fa02ec09d00b903466a28c7115e2077c0048c6f18da009c864817d0c5628c4517891b10be31ac07b82e317061a2417783d8809b4324636817d039a073c01c8ae112be0132013cd45001231c45188a2f004e03443418c6a81a331bc63680d105e631bc8648c6d02d20aa401c8c7112fa2e444af8ae1091903460c98c7115e22e440ef83cf01d223b40758c4118e225f45788b9116f21c44638897d01662b842f240c5867622ba059c9b104fa26b4067402798e2009c3418c6a804f0b3c8648c6d02d231c40048c6f143631cc2ef85510272031406981390aa231b40b4814b0aee009c06880b281a72e4434184510d76055c19d8af101a60f3a06cd0c9029a052c0f18b4f03bd034e29484e281a309a40a0402798da075c01381ac818b09ac07840b38962055c1d4833b09dd01ee8148073033101e630e849308dd01761e181590dd21e1a029ca31143631cc514805d219228cc1bb862b08f21f8c57280f701ea117c19e854f001231bc51785cd09ca10b427680410276014c03d815700f20ecc0258c6b04162e0c38f885f18d901e61e3825d18e225f42f2405d9436432402e84bd09761ac202ecc7321921b6c09d81390579013e35d805c8013002402790c90c5603dc07a845f18da01e41c0895f18e101e610c895f18e101b60aa87ed07ae19fc08883c30e9501468648c6d18d6082c38a859b007203cc28d896118e2) (q (ReplayFast.packedGroup 6 0x134a100cc7112fa17c20fdc3f90651075e758888683ab081435341bf8966190a0d6cc0914362f820d2cb1f1a922c720d1c6890ebd067e7828f1a831f2e0c360418798e23efc21a888e83071ccc1474135878604d20bccaf70b121404592414998e225f42c6413f8d2a094209ac8ed016102f605e847c825f31ac3448468820f0cbc1a241058072053437d40ff95c21792073c6d501fd03163f68b6e80ef1e4c56a878480eb303c48a806b971e067a012c0250982130c358406984d20a8a031c1390d7501663c7868512c5015e34482f080ab31c41b7806a809331ac2af8cfb001a089a01dc7f70ef1009601d82b90562117446d803b004a31c407a8383056a0ac40628c6c807f2b2c15d4025804a310401d845d05720ac446d40258076117415c82b111b61a0c6358139056a31ac1b18b91054e0ac401d80f501e6012408380e9004a0a740d186bb072a015402c807700ea01a41ca805500ae0e3c3468c6b002e0e3432e814d02be31b40bc8063007e04140c340698d62039c0348a2509ca31cc2e6410785620ae401d845d11b60ab44af8ae118da01e453b8c6f0dde254c073404987020e0c1dd83bd02be2bc43418c6b18da01240df803f00c60c0c0a6867281cf03d41c286b1020e000411740b18da62062040c1ad02b1013e2a786588077020463982b90562203c01d8c710152013c426830718de0004358895318d902a63fe851a809f00ec63880f7010231cc15a82b10e560a740738c6d018a02a4130851b053a1cac158808118e603a4073803b05720ad406286b118e615fc4b08337000231042ef8c7115c225f40fd819302aa013c09780ab0162109401986d315a2199c09a8b9118e104d622c85f10c96237a097c001032631c44be8c4111ca20645c8883281cf0c6406d80ab0161013e4be88f111da31ac05884af0272013c5c88b7881b728c42d440c581b60312054c2b505621fdc0c98c6b0002036c358403f8cba2054031818e8077020463982b10e560a7401f803b01ce23243fb8c6b0152207c055881881cf0204639803b0bbe00fc62082b505621cac14e80e9016202ac053881911e231ac2578139009e04bc09a8ad1083a035c3a785510d1a19fc1bc859d01ce0d142b78c6c81cf1ac40af815501ce31b209ac03b053a1cac15882b5010200fc0748c73016202ac40c88f118d604bc05382b9054e04d401d829d0e560ac415a8081007e03a463980b10156206446388f118d6230432e814d05f22054636413598121ac419b83450afe0e4423783bf027d04be0408c7307f102c62ef881f105a08c2023c54f0afa151a01dc03b18da23b401f8c41010231cc15c82b50e560a7407b80e9103202ac36586d3016231b415a82b1018a018c63682b1056a011c06240b184c21ac457880b100020cdc1a2834d0b9a2b440c9842712c60c9438d868d0cfe31ac2ce8155043215bc1e48b6f087a05644ce89a110d222ba062cc6b057a0b1409d82ec808f031432e403b98da23b401f8081056a0ac43958b8318d603a440c80ab029223b4395803f0562020463980e910321b2c05580f7056a0a745c28c6d170604d46358841054e1a3433f81a3034a06f409d812f03ae098435885cd00020cdc1a2842703aa05540ab80470076098c3f041498e962b4405880db8cba018c062c81501b502c607b8c7304c21ac42e683e8807f00fc0588b8318d502c601f808118e60ad4158829d02922bc4604803f170a1e343c7808118e60ad4158872b108223b42e68c6d016203143588337027213920a4c81f0bbe04e4257804f814e177c5c28b83009e0cec11140c59882197440a814d18de24441418b3f094502c6604803f170a1e4c3c88c41010231cc15a82b1053a2e0c5bd80b1108205244698b3f018a067c2184149856a0ac40c18c6f029212d435840c598821ff43fd8b4505d22f82058c81f0bbe04e405386bb0189018e40a8586807f02c407b80631882020463982b9056a0ac4153829d04021ac41308337068a2bc46048c6d04322dd42c4813f18e6177c09c80a7007e08ea09fcc6d0ade0bfc09f80db829a036a100c65d1812053406d881518d9036e637884d086502c603182b50562234c3fe88d90ff631b4058831902aa00043588815128a1972058cc6d0ff623643fe88d300c6020463982b505620a9c14e881f0156036c0e6814d05621cac05882f881b70a74158881f014e02ac2b7800507860ac4395893701630ba42d488150b89018e63582c518de23c43fb8c41010231cc15a82b10e560af4026868902760f0c00280630fee31040408c73056a0ac4153829d1082216442b87ed0bbe08dc1cf8c6d12a6019c05886b1061e000457885ea80c7239463687590eb61d842b886b100020cdc1fb84b5069a018c1688af11812046c53b8b1f01b60ba2073c9530516063c1f140cb8a9e02ec2a3408181ce052c10080e702720ae406580f7056a0ac4153829d03d2173c135826f046202ac07f823318da227c40a80810d620c142c48b9100b60b046384305860a2bc409c8c4106c60f3c39484ea860b31c417fc1cd0ade0b0619883448467052411940ff8f1a2a2c24540e78572080406582b101ee039c13988da81cf082463640cb8196080463782b90562173c17f8c6f106a23b407b82b9056a0ac407f8433029a19743588273000207542db40cb81ee0ae410082b50562) (ReplayFast.packedGroup 6 0x13f429986c507de425412190a90655002e15c800a872b245c56e839483af075c10d4469a19213f214cca27053102e66378c1501721a2a0cec4150339119e07184a088b725f42eb419d833a116a231c36701d511460778392835b2fac57887a903590ef65c78428818303041de43b984aa0ee2216d08d08a10bee84682fa8557157c1554423a00e00c601890b5216e14ac12383ef203609643a288090aaa00c40e490b7047a2cdc072807b08450e764af839c85f70bec31d84fd01ca10b411e41d78cf6075a217d08d203609643a2842f101242542aa86c5039240a41108a9d08bb03943cc870488630724218445b81ca0882018c24720360fbc12c8030831b040433d818c8063152c3a2803088a3425421743e78a6217cc1f783e6886310c4110444b95c218b418944498e0a039221cc349006110ce860823d086313f4072442fa11a0bec31d84fd01ca0884216c355085715541a4830d2141108e36284fd212a18ea20ed09505f510464ac863e87bb159485f42438486154a1edc243215d0d2637e855285f71bf48574259a04240da123d01f0a69091617d8512842f0bec28841c9a1ee13fa0ced0f70a09039687b8244801709640e4819d1d62088c4138eeb087e22243f788ff203e40d43a286fd215a3c043ee8fb31f92220c803901b20620d2484a90a921861054403800b0a221474191834f0a620fbc2aa8355042e03948904217842e18c4123429f8ae631b209fc13f18e108e61ee8c7282db09fc14f416382da08e2047c08f02c50ce61ed833884ff086c13f418f831e31aa207c4b104cb15dc132410f9722143205ec0bd021e0562129c1f9128d092e129824b094906360c6888688030d3c29941879f56061a127c24f0be10eae1d58c70877b031c234438d841a051a18acc6f1dee111c18a4207840e1e7c1de42658a9e0992198cfab18e23efc21a8902830f3ecc0c342a980720aa209ac6330e66100204dc711013604d2196c32d071a0cc2206cef718de1a3c35684e8881731c47868f0f012e22dc36b43399f7e31c448c840a813f189c19c40979e1e09bc7864023804600841c94095812a025c3d3409d813a027c3d3401b8032006c1c9440b886a23fa200c7af0c710fde7d588e7081a0cc21f3c745077343dc266414f9106053c3f483e7030613a20ddc27303750ce625983f684bb2fac50d8a6a83bf230c1dc4135813a04d2075c95f17222c9407581de80a70e043118052809731cc2e6855f067a11e41e383dd06de108c12e833900960eca1e6cc7315960cfc1e6866087ef0fe42e68642816b0cfc19e80b487d32b1c4ff89c687bb0cf42e6804087b724641dd438f9f660e3a184c82b06110f6619f848287ab0f240ac416b82d605a411a438f86520e3a1e8cb910e4d0f2e26187d8878f31cc19e85cd08590f16639833d0b9a10921dfca1b17c10ef63ce83510f4a1e6a1ddc8ff0d3a0cca1dcc3610fb90a7614e88e687633ed47e0868f1f92401c19890210a7e08a4222903487572e444a543a988c240f21d2c30f1dc6185a040cc6b050602021d1c63b09a10e7e4ad8a2f073b2b8403c43978aa211c21cacc3b171e1e0a1c9c7b30e5d0cbe491838d065d0e3e47f8333071b20747e4406398d60b3c0314389870215f449c4387849a14ea1c2c6cd05bd0dfe31284b90a8d0de635b88608437086c4138ea904450dce379834683ff07fc44142ab873a0aaa1b8c5e70bda0f6a1b6c8c30fba0c841a2c36106890dae71186ad09a90d961c289870fc50d6e43c867b05150d660b2891a86a716242be8b74822f1ba432441138226045c4e4434795c200f21a2cef710f10cee2758ce509cd0ce640084230d350c56780892e820304044138ea912090a8e13f887b05463a4a0e8c50f03a1063618a818c86673f9442343319fca2122197cfe50a590cb67f18848844f1d5411343298eaa3f3a191c73b044d084678c821086433c64425431d9e0a3c720e4c1c91ddd002e0e4800a81bf037c777431b81be3bc217dc0df00150a7e1ee84da85170f7426e427f87ba3bb210dc21b09b108ee10d85068203040426c404f8962013a0a8ca2102a101a60348c6e8473130c13f41cb98120a7a0cac2fb0471024e0498194837712cc0e54163909e06ea0a3c163028d01fe046807e82671e940994175944a05d2117c011051507f6244822e80eb30f403a416f801e07f2045c98502dd01be045806e8067023c019412b82ee04aa0d4c83903510746288823b03a10c464c98310862b040428343118d2e1d9a187cc6f1dee111c0cf4305912e039a0a3c14709590c0e565867f05a9093625f824c81872b2c06142ff915e1f0c39842ed87521aac11f424d92420932168c56d10b50aee3b2807a8573102c22590be856b15a440341f383e6184203fc09305d201fa158c6f315b229da153c1f9094902f605e848c819f1a2406742a38c5e31b214ec91d0dc2220a0a7c88310a2207427a40b7829e02dc3c3428f802a004c358428b802a0cd42f4417590a62172051cc7301460dca0a8cc3f0c3d011e1b8817d008d053e332874e82872e2c5bd8b788267053c0a1813302a21b240ba426f914a09bc63742839596068a134cfc118e2089c292858b0e75098e19c815684a33034495423b8c2e2222119c411081e08c2117c2d70c2a15840c242278a3e148c40e8fcc8087010c33742238436))))) (q (q (q (ReplayFast.packedGroup 6 0x1b140ac863700721a6484a85ad0232002c48782971d760c2475e412596d205f45aa8b67187e0e042be8c41186e2f2c1fc81f906fe12e420b85490a9a049442f82a105d60b22092c3f9082e07e42ef8c6b17062bc46048c6f0de62354009814d0fa60f8c08ec6890e2a1ac40008337069a01e41af8ae502261fd41e189c510ee10c425f843b0bb5004e5788c6f0de623546358c0905f212843ef85c3036e243c09283c30d6e1c5421882e30d9204740c7400f801e31c4009837d0d61004e1db8ef909b230fc5e4800f18823c8c81e8c2d186e03cc711908d1c1e08ec77184cb1f56211406f8e930436185c44482691ffe0d3c8098c711f821fbc356816d094a091c1f783610fba07e463983f90bbe31ac34490a10e2a03d407b86b10ada1b8c19b82c1069a092431c80791d522b9456a87170fea0fac34787ad0a96401c09b901b0726096429d87450a12202400943b798e2003c1db837d0d610ede61f903d18823c8c26c8bc9001e30b461b80f3211a383c11d8ee309963eac42280df1d26086c30b888904d23ffc1a7901318e23f043f78eeb1e02129412383ef21421ab4711828b0142401c80d82590e8a20242aa8361100a31cc1fc8c090e2a03d407b86b10ada0cdc2bf834d06be126456887f50d860edc54e8fd50f3214ec1ed4499a11a383c11d8ee309963eac42280df1d26086c30b888904d23ffc1a7901318e23f043f78eeb1e02129412383ef21421ab4711828b0142401c80d82590e8a20242aa83611d523a4c7078e230516201463590131f56423422184990a12409c4a78a93212a0fac45a44d998e2003c26c837d0d6113666378ea91dee30fc5e4800f18823c8c81e8c2d186e03cc71180f5211a383c11d8ee309963eac42280df1d26086c30b888904d23ffc1a7901318e23f043f78eeb1e02129412383ef21421ab414580a1200e406c12c87451012155463983f918d61c5407b86b10ada0cdc160834d0c7201e438b8ae515aa07743fa83eb07b71424009d0c1129e1862007ce0f04763b8c2658fab18e23104791884501be3a4c10d8617111209a47ff834f1f821fbc6358b83187e40f46168c3720261ab4850908d01e6388c0b684a5048e0fbc7498e0f1dc61ab463681f502ee03cc711816d0262003c0098c6b0d123c8c6048fab211a2f2c2b6812b0282254c1c9814d18de3bdc17c86f3051606dc48784a106421adc38a8fb305c63f241ed80fb1106152c03d84d881433f0419086350141136680385f3203622e2269c3370d6111d6163815888a3163c38a408198d62e0c13a8080888714ec228847c840f081c37f879a87d71e643cd88f9019d070e7868f0f088618dc45581c285b71abc0f7879884f30e4c1f5827905b5098e0b282cf0272157c165805e81bb31ac3fb88f1057a2b2c3448b8301ba0e6c131432798e6012c19e8479014615b2131c7ed11e5030e0c78acb17061a2406780c301020c9c5a88b5d0fda0bbc3ef42119dc6230c10840478c4a011a080c1011dd6383c78087dd0642025c23a405f859e04e42e781f90ada17a4385805f04c50cee3cc82b880bf04dc02f833a808f12e402344cf8abe173c19e800d118913361a882c711f224043cd44cb81be085a211d0a1211a0ce421140d795961b543c680d6898f1e641a8870b05c61c6a17dd08d06723ecc2f98fc90e8a0bec40490950aaa1b140e4901b047a401c072888309fa006c36344ad9f563ecc25644318d120c9449482c2885f406c217883d086112fe19f80ab14b6109a257c1f9068512b625688e688ef0b8c3f541c58aae3ff4639908d1c1e1b1484a90a90c76134485e83dd216a42dc59b852b166a247c0e2892708ed12b6356824c895742848468533202617cc1148745101215547fe8c731c1e1b141359095215218ec26890bd216a42dc59b8b350a5607141c3c91f070d077670781dc893f3c8c19c836d093d0f7e850908d217a0f741f9856300360f7c4848508830325440c082d2885f42848138073088a180c21743b9a0360ee2155c4b303f2173c09c82cf05550776771853b0046006c42a81dc842703f410944a591fe0eec011801b10aa1f720c8d08d048e14241f7894f0aaa42540c8863b2152158c2689027205201cc85e8a9d0f3111f67078e2308f9128e3318736893f0dac07941dd8d5a077224cd08d0d8a425431d90a909a242f41ee887d0ac600740ee850880930124635436b9c1e0daa249c5df0b0912368468c731ffa0ce4803824720360fbc12c8745085a2024362855508bb409c814807303922a9422e8220891718e44518386868b248c19783e10d250aae38582aa842324bc1a282108747189c12140db8d9a036a121c30d0aae09643a29013088a091c28486c50ac642541f7824284d742848469013088a091c1d1418984d60622244c55b057111fe5c1830a88fb1ab40ee4475838a0a2a239c78d103111c631383fa874714241f786c50ac6155484a825b07450fee07a80f711310f6e3cd8207158e1d2a121c2430ace0f6c43940498092021a051cc7307f6028a15dc097057506462aa819084a7189c12941879e02401c3ee818688df18ac325424f98e22b84127402f841600ba236cc6b11f6063a235c37b02b2255c3f24433946228bc3f685ea88631d1440483498a661b141f790950aaa42a4861843086570d2484a81c907b610ca15cc8092182) (ReplayFast.packedGroup 6 0x42847e0908d1e46222413487ef004218a40fc83fa80433ff41a7871501e603d407b858f1c4623440b683a904e6129409884c707cd005e0e0834080272b2c635868905be1b3436a820b0101003e63980090c5207e41fd40098c623eac3568fc118e231b4707823b1dc6132c06f8c3f188240f47918845001e1abc00481390c5e0b3c1ac80f31dee388c0cf8ea9031a22241b58eeb04d21fbc461836d06b60d147d980a1065a00dc08c90c9070208643b74009801e059c6368c6b00122b2c045801303da007c7fe801721922d9c5b480d10101005e0048fc11f5631c46208f231c1e08ec77180df1d26086c30b88890fde132c42282691dd6003c3578073187e40f4356834f024a004c0f680090116286c7e08c411e46383c11d8ee301be3a4c10d861711123bac6358b83001e01cc0108c3f207a05d404c820b03063aa400b8223093e077c09e8e2301e504f6707823b09963eac42280df0436185c4448269069e404c7e08c71095612b444241259df23c04252806d0516388c079411980e61abc0368ffd014e1edc0fc4037859e04e463980a70f6e07e200fcacb18d62e0c3448021003e00642ef8037002e0b8c1c2820a80db4234809853107de42842f98745101215547e08c7101422014803901b0d8a09ac84a853b215218ec7ea809507be134200bc021003e00642ef8189006e04ec38f401398da31c4004808b14363f047d58c411e46383c7718e9304363bac6358b830d12003c357807302ce008461f903d185a30dc60490130d5a42848468c6f1dee01b40ba80991e023aa447c820b0306088c43c80a1002e43240798b671c4611f42e8900920361b1484a801300163ff40924017a11a31c461f903d2026003c0398e0f04763b8c2658fab18823c8c42280df1d26086c30b888904d23f043f786af1dd63bdc78087dd068a14c41f790a11f6631bc754822318d600840048a1b0132060c43c80a1065a17cc3a288090aaa059c35680f31c4611f4804901b0d8a4254854863b09a242f41ee8351012a06ba009cfd50a861e9c43a8a0f08522f8c109400998e231ac5c1800f0042007c00c8c0918e6177c053800903da03d40c48037027604c438f83830fe61fe417480f70d62098419b8427087a0b42004cc6d18e2003c63980f31c46423461f903d202601cc707823b1dc63eac6208f2301be3a4c10d861711123ffc7e087ef1dd61abc0b386ad214231bc77b8f011d5212942f987451012004c86480090249004e846823b0996211406f8e930436185c4448269069e14c41f785551f823bac78087dd1f663f246358c71029e401c80d86c5212a42a431d84d1217a0f741a88563012a1ccc209400f9c1e08ec77184cb1f5631b46388c411e46211461f903d20261ab47e080df001e18bc1ac80f318de3bdc71186f31d52063426a8eeb0c2e0844461836d06b609a43f783451f6602841968247052e286c04c82c9050243241c082190edd003e6368c6b0d12003c565813d21922d9c5b4801301a20b7c36a8080802707e46368c71187e30dc6168c41001e04f48648b6716aa2da403682e3023231bc3798c6d02fa31c41c08a1b207a005c09881f5097a004c1bc83e30ad60e247fe81b7029a153411984170ed20a1c1734119a11a111481e90131f563c8c7498e0f1dc61ab40798e2302da3bdc14580a11f8231ac14186891706174463781c31d522014221900920361b1484a8a1b1596428438a858f026a228c0058ffd0bbe0462164cfab1e4631b43178ee31c1e1ab40c68eeb09aa230c1ad80a11f82401c8048ffd05920b3c0fc8acb1e463eac7e08c71103e02ac38a85b10b1e18dc45184f685933a5438b81dc852f0d6463786f3207a3ffc803828121920e0410c876e850342341f790a12026406c12c8745101215540b28c0917961e240f4877d050222a4137807b0f32178a143c2870bb504f6007844518823c8c7498c6b187e40f4809813d15963f047d58e0f04763b8c06f821b0c2e22243f784cb108a09a477586ad214231c4846871501e6163c71187f10f3204d445181df12463ecc2988fc907de220c2a5832d0be61d1440490c109a242f485490950d8a406c804853b1d52093209ec00f143611147498c6b18823c8c61f903d202631bc77b80991d523b8c707821b1dd63c045658fc11f5608ec06f861711121fbc265884504d21ab48508c71211a1c54079858f1c461e6409a88a30516040438b892301423ecc1fb81dd0a62204209bc2f303da022c5658c6b0d12057c00b817707ae0de42c7843105c61e3c08ec2df03e21b34326406d811631ac637817504161bcc5658b83185a30dc13a806d018601c442787d30e7e1dac17c400f98da31c46358b830d1231045788c0918e6177c00790c907022d545b4811d0246217c06880f70e3e1c5407a86b104c2117c09d8337069a1d1c4b18b250f1a1ca208ecc6d18e2003c8648b6916aa2d9c61f8c41001231cc2ef8fff207a30b461b801303f204666378b5516ce30fc6358b8315e205f41c08c0901ea03dc358826108be0cdc1a68417071215ac58d831f0a9a1f4c08e4013a0263eac7918e931c1e3b8c3568c6d01e6388c0b68ef705160284803901b18de3aa4379817d18e20e042be8c6b17062bc460490a11f8242340af81f5097a0f8c0a6813d16361f7c2e18013072625844ae80fd05ea0f5c03d86790ece)) (q (ReplayFast.packedGroup 6 0x3eac79188450012002c3568fc101be3a4c10d8617111209a43f780311f823eac7918e0f04763b8c06f8e930436185c44487ef099621141348c6d0016173c0048c7100f6022c8098c6b010a40f422286ad214242341a184b901e63ff40e582f71c461fc41a7800f02da14c46378ef7094a0fbc1ad85f301421d148038809203615543629095215218ec0ce83dd0ac61424754801c80634324018816d1c4603ca018cfab0e2a404c6358085207a11145658f230b1e00c41fd8ffc80630d3c8508fc118e24234252803107ce401c3cc83510d5e02540ff40858e2606aa03dc00b18e60082039cad9130e01cc51387d480e72b644c387d5145617aa005c00b004901b638887fd03260c1c06d400d971e128a005cc6d18e200241c8903d00e6022c707823b1dc6132c7d58f23108a286c2228acb0d5a42847e0908d01be173c0068ffd001604e4317805306b203cc16790c918de3bdc71182310e1605d4754818d09aa02ac38a8eeb0c2e08441b687b104d21fbc1a28339059214cc41e83ef0e8a20242aa802d1d2a02040e2400b801a3ff46368c71072240f4039808b1c1e08ec77184cb1f563c8c4228a1b088a30243568fc101be31ac74980f30436388c30b816d111209a43f7834f094a002c1b0800f219201b40048b830d12173c5788acb02ea082c2f5844f08b2262c3f68b8f05ea1e8c1df813b17ce2f8c33180230e2901b677c828b00d9002e8468c7100120e4481e800d1ffa383c11d8ee309963eac791884501be3a4c10d8617111209a41a78073088a3f043568c6b01e6388c0b687ef094a14cc1f78a1b214231bc77b828b1d52028400e90070aae20f412a86c5101242542aa863b20260264284856304b610541aa823d056a42d485b8b370a5214ac48f818305b6002a016caf1041617ac3de898b0fda202c17a87a28047058423b8736801f31ac3448acb01a20b7c38a86cd0daa0b1c32681f0801b173c0398c6d18e20024045839115e22b2c60483f9004604e4029800f11d20d640f482cf02ca00340db8c6f0f6e1bcc0ba80ab083e108420d871501ee16c439e88c50ada02142ac85db091e105c1b2837d0bd604b40a681b3093a16740168114804731b46388009072240f4039808b1e4611145658c091f561ab48508fc11c1e08ec77180df18d63a4c079821b1c461fc430b816d11121fbc03d8361003e030c3ee90c91f663aa47e48023065a02745c18af1159605d410585eb089e11644c58b8f05ea0efc5f38be314ba02ba04ecef906b62014221900908a220f43a28c710476132c42280df0436185c44482691f821fbc0b687dd068a42343cc81351146122203dc00918d62e0c039808b15e22b2c6048c6f02ea082c0648715211a42846368c7100120e4481e8073088a3f047d58f231c1e08ec77180df1d26086c30b88890fde1ab463580f31c4605b43f88ef706b60c847d980a1065a31bc754801d201220f43a288092026406c36290950c7642a42e783f90d1205f45c18af1011605d41058353070212e449c856b082e153403d80ad0e2901ee85e84150996211413483450a660fbc2aa8355047a0ad450d809915963024264893d00f606bc45187a7014e09d43e880fd05c60694411809c819317ac227845913162e3c17a83bf17ce2f8c52e80af8cc61c5439b409d92c2032203dc09707ea0f0c2ed843080e700948098fff18e600247d586ad21423f046388c6d211a383c11d8ee30996037c7918845072240f403d836106b231ac74980f30436388c30b816d11121f741348fb306720d3c7e480c321923aa40119007203609643a28809032201cc15c90b5216e2cd459b85290a56060c1c3407b98da31c40048391207a383c11d8ee309963eac7918845202631cc1fc85df1ffe1ab48508fc1211a037c77b8ea903ae3bac30b8f01111209a43f7834f094a027409c8053001e23a407982cf03d2003486482fd1c460dac385835b01ee02841c59007010a406c13c82590e8a20240c8853b100a025c3b281ef00f60cea04ed08d18da31c40048391207a3ffc707823b1dc6132c7d58f23108a037c6378ea903ae185c4448269069e404c7e08ef71dd63c043f784a5048e0fbc63983f90bbe1ab48508c6b1d261a2407987f11c460d6c00e80a12012155c2848259129e244c84a88090c7615540c890c902fa12e41c083890ad6105c2a680af04b610541aa823d056a02b438a40739f563f046389027205201cc21b8a9d0915008e441829d004602740c1871681870fe40be84b90702217c150856b05d6105c16940af9f563f046388ee30ac6409c8148073086e2a7431c88a3057606ba056d0b5216e149c26f8b35166e176c1e186b705c6258a00ecfab1f8231c4040801d01de18cc3998863123e13da040ce231f821efc0ee403fa00e10ba007c2e10aba11ec0c240098012003c16781f90c26173c09c870b03d231b43148021004a00de0b282cf03f2173c3c486a705fa03d407b80ad0ada02bc15383ff010a0792010c1f908e1005e4c2803e801f003c6358c6d18e200243148b830d1207e42e7808b002e31ac3448711119a238402688cb0185005e01090c916ce05f425c83810ba2004c2db82e301ee09cc201845706f204c40b7812b0282191400b40218012173c31481f918e2003c809844515963eac707823b1dc6132c06f8e930436185c28e8c6b0d5a) (q (ReplayFast.packedGroup 6 0x1d8451f8a7e801b00d43888c6b0fee000c4788581001a0fec639403598e2002401a903d001a31b4707823b1dc6037c749821b0c2e31ac00183e10d5a42847e0908d1e4603cc02381f907f607444448e23219231cc7fe90130a4a05b4222834f007e0a2c77b83610fba108c19c868f07ce42d485b8b350a52060c754824c807f42847e0908d0642108c19c868f07ce0b6c402403580060214638800918da31ac0018c7303f2011c2e783f90e8601ca006c02518d631b4638800915e2000c0fc803f05e6036c604800d143604dc01a836f008e2e0c17188f912021adc07a80f70d6205fc2b68335069a116422783bd06bd00d60248714801b31c40048c6b18da2bc40238003007e036c1c89013207a0f847e08e0f04763b8c06f8e9304363c8c0e885250c2e222435680f31c4605b41b087dd1232248c5c18ea906de4324850908d18e63ffc19e8479117e0ce40518239078a1b0c572871501ee15b405589530d620004160834d0c7209343479007203609643a2880903221ed477c80350c7e1f942f5820b1776249454d89a3089e0174006404998d62b2c2c7808b0d120b1c08e403f8e2a31c40048c6d000631ac5788c6f0722404c81e83e11f82383c11d8ee301be3a4c10d8f2303a2149430b88890d5a011c0fc80f31c4605b477b828b064224644918ea921924284846803f143605d4222808b041614c422c83ef171e029a01fcc6f0de6302c5788b830d12173c639847907f222fc1e28ae501561dd401a820b0bd6116422789a313161fb45c7873705be0bd404787d305c6240409d84a1046e22ac3314035946212a2001c03f18da00240fc80030e22233401a8139059e05942af861301560b6201ac03f0c52000c0fc88cd1a4630f461a85cf001f1c4463582c7159607ac3448b83009a0af419287bd031e02fc038813b0f261e44055800512ae250c1b487ad04621244148829b0242198c60081f1034a0bdc51f814d02f2125c142805a800707e463680090b9e000c09c82cf02ca157c11882cb006a03dc02f40038e2a00fc5658e931c1e3b8c3568c6d18e218a4007800901e6388c0b68003088a404c1f08fc10476037c791821b03a214940fc83fb1ffa0d3c81e8617111231ac02390c9214242342c780491dee0d843ee848d06721a3c1f383510e660152024ce931c1e3b8c35680f31c4605b4791804905160c82024cc6b007e2b2c2c78c71001218a4001800f088a404c1f08fc11c1e08ec77180df1e463a4c10d81d10a4a07e41fd8ffd069e40f430b888918da011c86485cf2142423424683390d1e0f9c3cc835100921abc39982c70b6e201443c82e3080a100c3f886b90a2901567548716801f00fc2229013156a2acc63587131582163c6368c71001218a461d8c3307c23f04707823b1dc6037c7918e930436074429286171112011c86481f900061ab4850908d07f63ff41a7800f06c203cc7118055040e02741a8405580aa31ac3898ac10b1e3a4c3568ee31c1e20141458ef9182a1dc4754871680ab05b43ee891906721a3c1d885f300d1003e809844518e200241f08fc11c1e08ec77180df1e463a4c10d81d10a4a0d3c2988c6b0e262b042c7861711123bac8508c6d211a31bc77b8c1507fa0d74780877112c22a140078055067217cc114854b0392088407284fd2182202412a901b200e1a3c0798ea90f7d01a680383b880ab3b8c707821b1dd631c43ee836d0d5e1d943f8849500a9001e3ee86af000d012685a84d7098d00fe0018c730c5207e41fd401fa11a091c1f790a1007d001e771836d0fba07bc09a400398da31c4004862917822f245e280f3187e30dc6168c41000602b438a84451c46383c77186ad1d2605b46358f230476037c636818d0c2e2224638800907c23f040e88525008e43240fc903d21424234565808b2026163c0248361026e1f7448c89230a620fbc0578007011631ac0ba820b06de007c09d82b7011e23e43f680f501ee1ac4253856d066a0d343e7401f98d61a2456581f90b9e1eb412481f309821ac2003cef9051620143478fb5065a17cc3a288090aaa3aa4061801f1ffa401c80d826b0192001a024d013088a3a4c81e8e2318e20f847e0908d18de3bdc04c8ea9020224644918867014d000e3148c4103f2011c61f836f185a30dc5e28bcb17922f042e78c73067a11e445f804907f2028c02086c3084a03e431080f715ca0c9c39e80ab0ada16a404180ef05e6254c3588001020e0d341058079019a2a0453b8a970dea01a40ab800302b217f413a88f90fda129c4a840ef891e2b9463786f30c7e24cc13d834d036e243c35c818106f1036e2d78953015d0326319873303e1030e0b687dd05162014347903d18e20f847e0908d026a1e643da90c1119e1152057c7ab0d6102b609c82cf02ca157c16580f501ee017a053c0990de6404c5658445207a388c8468c6b1d26163c49e87bf0d1e3ed419685f30e8a20242aa80a720262b2c3568fc118e2383c80d88cf200e001c7fe8637117e16c45728a5304f5029e3629095215218ec26890bd099a0d4456a809d950a04ca03dc5b102b10026313800903f100c60ba86891706005c01680ab0c25008609186b0801f1c4c85a90b7040e2cd459b83c312d50026004802480171cd4471400998da002c2e78009027200840f482cf0c261c2c01b400980f6383c11d8ee30996) (ReplayFast.packedGroup 6 0x6347758f010fba3ecc194832f007e4324391903d18de18bc01a908d1d520dac43c88050f160fdc01b8c0d12fa00bc00340379d2a11f4804824300763ff2009c62718da000c01a802118d61a24565897d006e001c5c1860d060227fc009890111f20b740178c6f10be1f2a017c60d0622286c0ba888b005e274c1b9402198da000c0108023007e25f40b282cf027200d4021897d17061f2a021c7cb06c6018c304403b896e0d8c3eb83370d610086001803518d6010c639802318da05f40108003006a00ec635402198de0bcc1548021096a13c2021c97d17061f2a01dcb91073a0e7c5788a31005d00d6636800300760d6463784410069002e09c809703de002a01fc4b708de1c1a01dcc6b0d1200d45658003143600ec01a8a1b00062b8463586891596008c63684b712fa30b423f8b830c1a004c1808a4d14b60fa447c82dd0e2a1ac439b84b512be13c43ab8a82807725f401b8c37185a116c5c1860d0026001c18083e911f210a416e82e517c6078424081f901561b34226820b04de03f424b403598da000c01d835918de00d201dcc6d004612dc0018c6b062235345c1803b021e1fcc3588001089500ee0018c6d004625f45708c73096e12c40be8b550076000c6358c6d00460c446398c0d0de62d545b484b11a9a2b842ef84b706261f4c0478653027614643a386b0807731bc17982a901ee00841308707066e0764241403597920e72011cc6d006a000c011862703f203d407b88d10ada09cc220895318dd00de4be82e3059e004c635893f08fd00d60118c7303f211c2014cc0b15c2257c50d81ce80172b2c4be83ed04fa10240e981db128626ec00581588047008c578800312fa2e4407980290e2202a4620888116da0f44570895f18120f3c075844b05d219ac03f82cd040626dc45e871a801b2b8400680310dce1c3c34b878d0f0d00c66058af112fa2e44570895f079e03ac37986f104fa27ec34b869505d2056408d8a828053008c578800312fa2e44636862715c2257c60483cf01d600a4637835918d61e545e4802b819a0b3413e869513f500a65708af112fa00341cf839d01121c3c34b8311179225240ca878918d5008e0018c6d004600b40118c6d000600a4388802b18d604e40b4855101ae2b846048b9115e203ac0298148805b12e431181f90882236c637840302461ac2015c1f702222b2c34488f10b2e07ac093832507360c1c14481550f261e442cc85fd04fa0f0c4aa894306d20c2c2488b87121900a6011800318da110463783590039002e3c7800a804f1e3c4494023804a31cc2578c6d02fa000c63980f315c22bc400e8359004e0b3c6378379073e1bc4379800d036e0f5c34b877e803b2e440f1862b18d61a241888b83001a31bc01080d100020bbc225400d95e20e7c378844a80171a540694005a14242343a288090aaa11741a4400398da000c0028c71096e03dc358827302510026637808b0016010a002c00318da12dc002825304e603da003c6890ba90016636800d18e20e440028067000612dc0048acb0b060094658800700521a2474a400d800631b4638858300122b2c25b800500ce31ac344800798e203d407b86b1070616541a5819700560fc422b83d911ad0016002800318da12dc129827301ed0016636800d02ca31ac5c1868902fe00245658007058a015c14d82af017e31bc05580051019001e7918c6d001a05940be90c918da31c470786ad01e6388c0038e93000612dc35884b51ffa32c41c8903d18d60072006c025001a008c016402998e2000c01490c901e600d2016cc6d18e20024042835918de000c01490c90e2a03cc65880351d2a0b3c0fc80308047189c7918c6d01e600340048a1b0e2a302401181ed05e61adc171804880470024042903d18de1bcc0048175000631c463684b70d6212d47fe80f501ee165460487151c1e1ab47118007143631ac3448b83002e3a4c56585cf03f2007408190c9067e0e243a0821511ae24c42708b6105ea191c0118093078500363188c3f01e60034864802d18d63a5401acc6d06b218bc81e8f2318e2000c25b80351ffa12d43584035a11a31c4707823b1dc6132c7d5884501be31b471186ad031a185c44482691f821fbc77587f106da0d147d9816d1dee21e4050832d001231bc001900704863aa4040402d8012286c0018c6d096e2b2c2e781f9176a00b409c82cf0c261c2c35886a1075d00b66368c711e4603cc00690c90d5a388c61f903d0c62000c25b8e0f1d26001c01684b50d6100b67fe801d9f82383c11d8ee301be31b471186ad031a185c444833918e2132c7d5884504d21fbc1a2816d000612dc004908d01ee06ec6378ef7051602848038ea9003a0e8a006cc6d18e2000c25b8009159600a45b38c6b0e820cfc08186b08013000c63684b718e631c425a86b0800f3b8c749821b1dd631ac0b68225000d000e0018009001a04e463682cf008a098c1474003806a00ec6388009001a000c5658c6d17061a2409c85cf008e07e416781e90c261c2c05582f105be200c47989850c4e0d6401b8c6f0e2a05d401640358012003401a403b801200346398035899e03da006c6270019003e2618952801b003401a871118d631b463887f7000623c42c082410b9e01d43888c6b11e20b1c3fb868917062b2c06e8325009a003c3de80bf00761d64138805d12ae)))) (q (q (ReplayFast.packedGroup 6 0x204a003c00700490026636862f1c1e08ec75481d710f603cc1b54007800231c40038c6d068600b463940078c4e0fec8098627000231c44be90c90006423479184351f7e3eac707823b18e63ff422280f31c461ab4152808515c23a5481e821b04fe0c6c21f82170a3a22242928331069e091c2f983ef0e8a10b45c88441027e1b142058ef9030e406a000c0190006001c0a58000800f000400180190dca23b4565800718d61a241cd8c6b0d1200cc5c1801702a9001e00c80010006001c0048627007e0fe4156808b0dca23b456586d9036a026c15f8398807f2b2c36c87b101161b944768acb0db206d404d83d5073100263138407007e12e41c083430b7e0f34004403f8dca09b41e4808b143a064c3f38739115a2e2c5c788ed15961b6438881b501361ee423288a102b21d643b0895705250066000800300320a9463540198002000c00c80070c4e1b6404581ad18da1c3c18186a680330004042801900a631b200cc62707f6432402090a11c1e3eac000844501e61ab400182a51d2a00fc77c903d0c4e404c8468e2304fe3c0411d821b0636085c21f851d1e4622241918acb0db23ff41a7853107de011420387b10e2a199c35987dd071e00641f38fc106a2257c021404581ea03dc468404395c2045a020c5ef000d00fe0038627007e101420181710b9e1f6c12584c311ed00fe07a80f711a100e600182a518d5001e0018001000e31bc5f58a1b0cd900d64a1825c803f058c1c1400982e6154405d837e800f001c0428000800f00040048627000d00260018009054a31aa004c05318d9001e00080030e2a432400386e50011001e7d58ef71c1e08ec0018c6f088e09142d38e9504360c6c1d2851d18d631b43178ea9044621ec18a8323088a40f48468f230e1203cc7d987bf06520cbc47383f7000e0fec7fe9013003d001e81e84b3061a203c8098ffd0be6401c3a28006800301041c88035070231cc1fc8623082e00d401f804118e6000c18c862318da15f41fc8003074212e402985ed0bce31ac01987ed05e605f41c48641004a1aa40308065007207343b3814502aa00043584041806a0d0c639403f98e60fe401a86230702000c079803f063231b40be857d00a60dfc63580330fda1c5463786f3107630340528af1170a042c18c8043158e1fd45728775041619a45bc81430ece2e3c2fa8041020a1282021c8fb0cce1f140678158807f00d41a18c72807725f43e54019a11a0e3c17d85f300321d141f98438806b00d4636403782b21b4c16f4035806e00943138c7307f21734001803f006a05942ff8043013e0bcc10486a701ea03dc35882d7072230245788383071615b419b8459082e17b42f388af069a162463f803b0d69010e012816501e6000c6378037181a20ec01f810b0c4e1c545788459171e2e2c0208788806b0c64578803480831bcc0db877d00ee17d201fc037004a31cc1fc85cd000605fc18c8391007e0bcc38a80f501ee1adc6048af10ada0b8c020862701ea0fe407b838b0bce17b42b6817f05e61adc04f85cd102a17fc16b86b107060cdc20b88af069a035463f803b0399010663580330d122e0c10584330fda000403f866b0d620cfc2b8814512c604ec0e683c3104204ba01fc003006e0c6401f862f1ffe00947918fab1c1e08ec0798e230d5a063418d8217108a0e944448323069e31bc3798037181a000c41d8ef7072240f431390c918e600bc8508af1014a3aa41b582a30e120e3c02086f10fe603847e08e95023e10343df87a72026401c29d901b0a1200a401581911226226a020c02501e6000c01b8c6f15e21c543798c0d10760c6408587ed01b201040db877d00ee01ac2fa40418c4e05fc3c4403f98d600cc3fc820b05d206f4001803718de0c6401987ed18d61a2447d86f3181a20ec63983f90b9a1c54052807f0cd60cfc028403b8a4205340d240378c4e31cc1fd403598d600cc5c180c4805f12d40a386b0800f406c003402b8aae087a014c4c504b1003e8098246800f14cc36283ef0655000e0fc8003000e31b4014844118de00ac201800f0d6100ae31385cf0b6e130c26086b08053189c63983fa8047173c31380db037d007619a84bb0195003607586f1076a02f2003c007000631b4006801d0052008c306806d059e25f43418235034212e41d68396804731b40018007001a0074014855f02720d64167816518de0b2c01182aa805325f42af813918e6177c19e84790926021c2718af702d62e440148683034e2b844af8c09047e0bb4075802b14660102014c97d18e6124c0b5808715ee04e42ef855f067a138c1ac82cf18de0b2c018816705d90076313801c80432b845178410803b31b40018c6b000e00345c1897d0f960ddc00e817d009d0036001800718da008462080f306b231bc0068493088231ca011c029006100860018c6d004231ac1888af7004612c400e402389662b844be823f1722008c4af8c0902be03ac174802a8043000c6358c6d000e35340108265096e0c44011cb83021e1fcc22580010d6100865708c6b17060c444be823f1722257c60480eb003a043c3f982e90055001e6368023000e004e25984b703f2189c46d84030d61001e00380248017094463740078c4e383c11d8ee309963eac791884518da000c00983591dee037c0108023059e0594005819f11120c8c35680f31c46) (q (ReplayFast.packedGroup 6 0x26f416a40099436026400a8714800b00141528c72800b31cc222903d1c1e08ec754802f0636085c6368ffd1e4600046358e950c5e088c00f8889045600ac1f0800b0c4e03cc71180090d5a0014014822711fe10040169013088217cc7e0874504ae0062016cc6d18d60d64637400b98e631b46358a1b17d6189c00086d9159606644de82df05c60754010800b0e2900ae0158c73182a31c44af8372805731b4635835918dd008e2e7855f07961ac2007c54115821c64007866880330064438886e8033423420e842b00460884072802b005a0c34850861a802b0c1447d801908e90046008801507c900be11d81d718d900b686184688057430423440299f6a0ca2011d0c90391007e43d843e803732c41fd4019907622540f3401386ea1ac2007c67d0b490016636823b1d52075c1518f23000a1c22000c00103f100266358c6d0c5e3aa474a8f2306b213ca003cc6b17061a24071864d062e02341ab40059e4606e41ac8e92800300940048007000200145e08bc50006003c003835918d9003e63588fb0d122e0c13a80e3062e31b45a9802316450026636800f0026000c002800117822f2401c817b02ee31cc2e6825f18d62e0c34488fb00660c643f687150d620cdc0048050802731b40028001001e31ac0018007054a31cc1fc85cd00660c643f68b830d1223ec5e08bc90e2a03dc07a80090ada0f0c40c89630da60cdc05a81590d62242c060400f800e0d64636400b833600b2003c001000a000c003800b17822f2c0098bcb0c52003a009cc6b11f61a246358c6f112a1bcc2508b8301c5003e0b980128017000c00080051792001c5e08b4916d22d9c00580050002001c5aa8b6717822f2c314800302e6006c127805318d9002e635846d11f61a24152800918e60f0c1fc85cd0e2a258c40c80b50da60f4a003c00718d62e0c344800311f631bc000800517822f2c379800b01f6119a005c003000a00040038bc918de140c63582a518e617341fc80330fda1bcc5c1868911f630dc0858bc1179600241e187151032258c3698337016a05640e380c1018e128409d846d029a062c45d4009822601f41af400781e6001c0b28c6c800f000c0008005179231bc2818bc1000e2d943f6808f0de621ac41b400780060004314800517962f0400d908d0d5a388c61f903d21923c8c7d58c6f088e383c11d8ef7048a21145e4800b214200843d38715005a0fe40188c6d1d5200246388fc10c5e06343848f010a4a0c6c7d9831d125e0ca47e489231106006400783ef000e007c0db8788803f03d463786f305f224cc0a6801f0fe9001e3d38ef718de3eac333835102b2001c2a58e950f7e14ec80480290e8a202486084d1217a42a484a802b1ffe1b641388034805b31cc0cc86d91596250c03d400b80060004314800517962f046378bc900161c5401b8d09005a31bc379810d15c231c40178c6c805b00b42fd81b70f1100b61fc85cd078600b40db82c318da0b8c1c684d312c500b624d802d18e100de00180010c5200145e48bcb1782002c00d8667006e31bc379810d15c231c4016403782b231b4017803e805b00bc636400b98de31cc36c8acb0e2a16c4300800b036e1e2200dc5c7036e1e2200bc6d308e5004e38e85fa800b0014009800318d60d0c1528c72802731b4002834318e600b400080050c5231c41c084b9043231b2002c00518d6000c1528c73000218a41fd40078d1223ec0d18036800b31b400280010c52000c009895f000e000431483fb000a1104639400798de1a9c10486b105c61c541fd8403098231cc15686d915960d1c2d883030b461bbc2318016800b0014000862907f50016002800318d60a946394005800218a41fd800506b231b2002c0030002001455d8ab518da31bc60a8c730db22b0c3d8870102ca15d437985dd01ce20dc243866f0fa20244477868a800b00141ac8c6c800b03cc00390c918da3c8c00280010c520fea002cfc11f56000c7078e230d5a31cc1528e9504fe1c2411d818d06360c3c4448ffd071e3bdc6378447048a2114191834f0fde18bc81e908d214200043148ea90f7e103422283b1200e20f43a280051012155c2aa853b0392006c04a822107e6112200ccef718de0ccc1fb8fff0f7e0a9474a40079f8231c48648f23000218a40018fab1c1e08ec6368ea9001218bc0eb80f30636388c10b843f0d5a211444483230fde42342598147101e31cc7fe9013088a0a941a785311d2a06e41dd85f30452001c7078f2303721034803901b04aa10b436289470751001e07b8276800300943138007000231c40018c6d0032010401d80f701ea0e9c011804907f20e8460b804c807700ec6364041803231b4313800118e2000c02086a905c61c54022897d0085013657880ea809331cc5658a1b054a12141cb8c6a807725f41798627007608d45c1817f0f1231aa022c9fd04fa0f0c058404398e2257c5c88266808331b400c8007000231c44be82f30c4e00ec11a817f0e2a0b0c17180b301fd0086637883b1816229c2d04019803200046388003000e0c6463786f315c230344be810b004205545c885e5106e0424146403f98de303444a883b0c4e31c418c86f309421df43e6803f0a360c440bf878918d500fe0108154803300046388c6d0c4e2b84188870f0d2e31ac0ca88e8802f31cc1388acb0db2121c0ac84070b7e) (ReplayFast.packedGroup 4 0x2e0c3c680ed08d5002e002800107f211e431380f7000e31c44af8ae10016005c009800108f20fe4638895f15c2005c5c886f3182a2bc418c800d013e00842208a7902b22a5c1e34013802600640ae81f911310066638895f172201bc60a8367001b003463840178de6305400c80008027173431383f9000207ec10e850b0021002e38a8026800f001c1c88c6f000a081400d4007800a31bc0038627000a0fe463782050b9a1d0c156809f00020cf423c80f718da0bcc0b281fd01e2075410482e30e2a03d40a9801300b20e2c00887e3002e179c2f68ae50016105c1e0829e801731c45c880eb0401001e63588fb013e1734000833d08f20fe407b82a5078e0f140558655134626e44d780f500161c542b6831900fe016400b8007041605641bd886d05fd006601e8a79153a0f1a005c2050035001663982a50c4e31cc0028a17001500561178022801731b4635816501e600140058015003231bc3898ad90de602e40db878880331c4c00080f706de05946398ac10db2075407880f508c2114c16b82d50d1a157c44e857b06e20eca00ac00518e6285c638800518d631b46398015088231ba00acc7318e22b6c56086d903da075423082e30dba0eac4af8757055a29da005cc6d18d631cc002865f0c4e054463781ed15821b64000872d0d4e))) (q (ReplayFast.packedGroup 3 0xd3455a82b0801f002c00480070e020a640078669000a0034619867d11f60e542e68001067a30543898479156a258c1e3835d0f222542006c0070012002c38082990cd2000433e820b001e00142a0876311f630541ca871308f20fe447983c7078a2e045be80ab0e92193c4a88aaf06b9002e0028c6b00020cf400a400981e6001400383f90c4e03dc00580f50ada16ac00083f908f2189c07b80f50e2a1db457285cd067a1bcc60a83190eea002400083f90c4e03dc07a856d0e2a1db4572878f016e1b7c348866918d62b2c0254009801215b42af83cb0096054c14a8010801331ac47d8669041619f40048963078e) (q (ReplayFast.packedGroup 2 0x31c4636800718de06a41828ae10031002e6398001067a00142a784790972259c11684188013001463680470001001e002812302fa18ac3588005003a0002002c003004a00141fc8009001a3124003800b0e020a64334800100de056c10580050b9a0cf42a08763182a003c2538af70e86083410781b10566) (ReplayFast.packedGroup 0 0xe900061c540028001000e103c63640078016001400083770012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080200000004000a000000000080020084000000820000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080200000004000a000000000080020084000000820000008000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080200000004000a000000000080020084000000820000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 53, 59, 86, 91, 101, 115, 157, 159, 174, 205, 215, 228, 231, 235] 0x8900080200000004000a000000000080020084000000820000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
