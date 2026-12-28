import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d454839)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21642a849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d236464889)) (.fork (leaf 0xce19431843) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0xc21742d855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544a855)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xde1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf617c2d81b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b819) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219431845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xee19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec598ab)) (.fork (leaf 0xae14c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ca1d436865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b855) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d855) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a804)) (.fork (leaf 0x17e2dc59837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239462865)) (.fork (leaf 0x11218f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469855)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f4588ad) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb7d68236)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c29817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4f01e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e29c4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635469893)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4d897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf616c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2c45788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0xce18c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e478881)) (.fork (leaf 0x10e1a1) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe15c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b61742d81b) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1b432845) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c428831) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5582f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631461883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x111197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x112a23)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ea2f45a895) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0x120810))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1942a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x1c62ac51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8d6a236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b817) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x14224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xf61bc3686b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xce19431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a632c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d452835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021842f821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219431825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a31461845)) (.fork (leaf 0xba1542681d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0xf21d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc5382f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f470881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec598ab)) (.fork (leaf 0xee17c2b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd219c32849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xda19422825) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2844f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4561234)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239452865)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x10218428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0x106605408))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb8569236)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xee15c29847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2581b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c436831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be3446784f)) (.fork (leaf 0xee1a433847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744c821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d2394628a5)) (.fork (leaf 0x10d18f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642b819) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc588af) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c31847) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11b806)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae17c2b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778e9)) (.fork (leaf 0x17a2844e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf617c2d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1622a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5563234)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224447889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d234464889)) (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19631c61883)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb155b2b4)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642a849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb956b236)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x241a16fc82b05bd0bc64ea82ef8766117a176cbb5161a1c2c0c388a510e2234a175c955030d0ba658782e717020dfa173c383161d0b8e0cd859c85c312a410a8b1285bf26fc33b869885bb0cf419b818485b7134c26d80810a160622153c349054d0b660c887090e010b5e390878a85a710ac2138188859f10a42c4841a859b00245418acf15d90b2e4858bcb121d0b1e5548b12858728145038186857f246c48a818a857b2b4c58942ad93ae279458f42ab931226340c542a786820612151c721140e1c02150c1310266062214fc29116ca0a32142c90d161d0a0e1de83bb03090a061c4838f031109fe7ec8fe883bf077c707427d83be383213dc1df1c1509e60ef8e0884df077c70341bb8376347a134c1bb1a39099e0dd8d1a84cb06ec68c42638376345a0e2c1c51a21097e0e28d0c84bb0714685425b838a342212cc1c51a0d071e0e38cec8497071c6754249838e33a2123c1c719cd08fe0e38ce4847b002c66e423b83ba321a11bc1dd190908c60ee8c82845b0774640422381fe31820e5c1cb18a1087e0e58c4e839b073462141e1839a31020decc3303c206f4612421783c2308210acad3112228fa108cb0501760836245812283f72b4c55041f9878606120fbcb0f0aa20c7c1bd41f58f321c3c3b241f38dbe1b8458f41f190f6294445141e9824e2c120f3ce271c5207964498321161d077e70180011c0900a65828123005204a201acb0d06c200d41b441db98b2029c62d41c799c2064467141c59a06341439341bf99de2d7467841bb9a26065468a41b78cf22c2a0d3cccd19962d546504101996a045c65b400b8016331c65a8cb70342002c0e081dd198e040463b8c871932002c0ee80ff198e04046648cad195e328464a8c8503ca31ca0d0cc8b16a63232080ccb7196a31a45a58c6a8017079c08081dd1912070463d81db18ce072c62b81b7034e06ec0df81c50342002c7f38fe517cd002e0058bf48343068460141c5838a30320dfc1bf183506ee0dd8c2a834f069c61d41b7838e3122080c1dd038203fc0e581cd193a327c6458c8d190e31dc63c8c6918d6318c6288c4303be06f40db8c23184a307c60981011821077e6198c2d185e04640ef41e783ba070407f8cb1196632840f18c99190e31e40f2cc6118b22d0c62d41e39942322c5a88c8c83c30784607818d182107860db8c1283bf1ad458241dd98fa064c63f41c181fe076c63240ff83ba077c0e081bd036e30d461b8c2f1846309460f8c1301fe30420efc1cd188907760e58c5283b7076c0e681c7188d076e0e58c54839b30f40018c3e8397312c0c78c4c838f069c0e08c38834f06ec0d38c28837706fc0dd8c18837f07140df8c0a838b07140e38fe51fc62f920e3c00b17e507160d08c008383069c0de8c26834f06ec0d38c16837706fc0dd8c08837f06fc0e08fe31fc22f8a0e0c00b17e106fe0d08bfe837b069c0db8c14834f06ec0d38c06837706ec0de8fe11fbe2f820dec00b17dd06ee0d08bfc836f069c60281b703763f747ed8bdc8377002c5f541b783422fe20d3c1a7036e3f7c7ee8bde836f002c5f641a797f606865808bf680172bf45f4400980122e6c005419d80122e64005419b80122e5c005419980122e54005419780122e3c005400780122ddc0054005800a2cbc0034195800a2cb40034193800a2cac0034003800a2ca4003400180022c9c001419180022c94001418f80022c8c001418d80022c84001418b96062bfc58d418996022bf458c418795fe2c0c58b418595fa2c0458a417f80162bec004417380162be4004415d80162bdc004415980162bcc004415780162bc400441559142001a0a9c89f000d054644d8006829f225c003414d912a001a0a5c865000505264318002825b2184001412190be000a08fc85b000504763968006822b198c003410f8cc2001a086c65f000d042e31a8002821318cc00141078c52001a082c627000d040e2ef80028203174c00140ff8ba2000a07ec0070b9e001207dc0070b9a001207cc0070b96001207bc0070b92001207ac0070b8e0012079c0070b8a0012078c0030b860002077c0030b820002076c0030b7e0002075c0030b7a0002074c0030b760002073c0030b720002072c0090b6e002a06fc0090b6a002a06ac0090b5e002a068c0090b56002a067c59b001103362cc8008819715b400440c989260022063c33500090316199800481870cbc00240c18656001205fc329000902b6193800481570c94002409f8646001204dc2f100010256177800081230bb4000408f85ce0002046c2e10011022e16f800881130b740044087833a0012042c19b0009020e0cc80048103065c002407f832a001203ec193000901ee0c8800480f3063c0024077831a001203ac157000101ce068800480e3033c002406f819a0012036c0cb000901a6064800480af031c002405381860012028c0c10009013605f8004809702440004045811e000201fc089000100ee042800480730204002403580fe0012018c07d000900be03d8004805b01e4002402b80ee0012014c0750009009e0398004804b00b40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x204458540db8492036c66a81a71996333466b86d9196e32ec65281cd191606dc64640db8aee08c465b8cb5034208c465a857701b607346538c8f045a14040ed821f03c214f410b8c1d166a307a0d0cca1194a06840e640db9916036c646440d9da2103476945999616204c5df8816886b2c2c41584348b2f10741698429084a083c1098b1c83a307445834355869a0d540c2459596262b5425b459381c603840c2435f8bea0d7a2c8cb0505aa018409145859ab21e846ad43f187660b4c1f84583894e0612094c129160915ee5888b890a5914f629e8c30846308c465f433186623eba2bcc3311f5915de1188cc083b7076c62e45018a0231b22b6c1a9035607e201dcb0d008e00ec1b143a385320a5c586818906060e8c1b4456b86862c422b4c0bb05aa0a1a2b3c8d51619159673e83911cfd13ce0c783bd09e5158e6d687f51b5d1586768898f1da515762fc88d88ab700a40c440c1961a0d8406083628aaf1ea4112818b0aab00140c4454d9bd207146f3453f9b7636f46d68daf1b422dd46cc43a19cfa247473f436586ca2c321c0c84710210ba63418810847b156c5448b0e846f0b4c111c3b308ce0fba0f1cab915662c7a0eecb0f0672122417441c7860e15f426941c59616212a0e0c7250f1506fe1c08b0e837706342f14113928a25040c341018852109458e40ff9cfa0e8473f400b837e14fc0dd81c5039634040e382370446002c07f81c103ba33746658cdf1916078c0808c8d199a1a2462d410198c231e40808c8d191633346658c6918d6044c3528b048203321c6398c85193632b40808cc28447088c64a823d034e32a211bc23d034e08dc6568cc50016337a29fc1ad1a5906fe6a18d410a7e34bc0df8d308a7f072c67e825f04d2092e0d68d2a8397092c29f8231198a072c11b8cae8a7f336c1188cbf196a32dc66c8ccd16ae332a118c1cb195632a40f181cd837a32420e5c1bd0446325a0dec2310a7e15340e581cd0a7a06f22a6c1db18bd14fe2808c6e8a7b14f45828c2f0c1e30b229ecc2d00d630ba29dcdf5000e37da298ce35000a38da294ce430a52390c1a38e448a532c342948e4306a63912294cb0f11563912293c527160a3c342478f0a8a4f3c2c1b68f0c8a4b3e042268f828a473f240ce8fca84773f440048fd2846f088c64d823b0a02070463b4223846e148c0ed82228a47140463941ad9a4206b46908b0b0e8a348a0d6cb071a4606b45884513893e0b6a282cb1305d62a82280cc69017a31aa27ccccb199a1bb4373818a89e7027404944f1831613be0c9818889db129417f84dc89bf2c344df8b0d0bea22b446944cf862e0d3417944cd8bde1d9a265ca63149113267b085171ec5131e4a4863f0c6d0ebe1d7891d16191316322818f129219241a444c387620e9c0c444c1961a011c1d88362897f01e425ec0b3031112ee0bd846c897308940e744b796262a845e98aa883f30f040fc42e9961e0a040c4805d05d102b620b80ad083912d63b08b0689671d1458544af960a1b1c08783a58da6062a1d1cb0d052a0a5c14d818907460e9458e44a3845208ac0c2449b961a0da401a84db09a6031424d449d957627ec555449b8102062224cc82f058a2c1a24bc0ab031111c623784710d3d12565a2825489272c1c0d28b0702d207fc0eb4491852e05a412b448d83020a1a1d2cb0d0a620e941b444878456024a241c539094a134a23ec50b0a1a062223cc5330a7e2c7223bcb0f07020e1459d836d160911ce49789370315043e58286c7021e1b0a236c297051d01e6143828d00f2119614c818888c71ba43758b1e88b3294c5278a4d14a2062c37186e5163d11467b08a551ec5113e3d28b1e889b14ec588444782d60bda035c06b0c262c3a21fc6ef0de22c7a21dc63f0d310bae4ab82ea886b2c2c3a08812806f22b40c34023806e2c1c011840a88670d9c52444119f62163c7d9440b961620ac205412788963b9a011c023004200bc208812b160a2d1c09343878aa20e1a208c037160e1044585882b081510be5858843102d10462428b04881f20ac409440d933226540c5440b96161cf43358847102910262be83e6880f295c52e8b1e866f0cdc586440586422a82200c2bf11a90dfe1bf8b0e87ff357c6ba43fd9b5a0a746d743f993d626ba1c3c31f070d0f5e39183d687ef2e94366412b82562c121facb0b0e7a206a1f9c891150e0bd21f2cb0d023e05244694325959a0c921f0c51d16390f5e56a82c307ab290c5e58a46878f1d043858700877f3e540cc8f9687733b442168ed2875b3d847b18a6314ca062a1d4cacd15a20c2a1c1cb05168e049a1becea51d710de678c81971e350dce7da837286eb2c3c2ac837e8337066c7df437383363ef21b8ca4f149a2c7a1b6c9f7091a2c3a16cc73b0e420b621b3cacf15922c7a1afc82b0cd61a6a1aecacf109a2bb21adca4117b629121a4c6670c6d0cf61f58b7d07d90cde0c582bf114a21a446b43358f361e7c58f43339ec2143c7b143319f5215fc7d5432f961a234c5e788d083373ee40cd8fba865b1c9451f4327960a1834193432b85862a82190c95306410ca6586891914e22352193cb05108e19ac361432595a22c7a178c9bf05e1042e085818686472c2c415873d10310c864a881868617245c48c8b1e85f32c1c3af8bbb0eb90bde26b8b7d09b10bd65878909179e)) (q (ReplayFast.packedGroup 6 0x1ae61478b4d052115fe2bf85a48b0712942c146b785f6175235ac16b03ad17ee58680410bf51ac617f85d48d5f07fc10182d28d572c1c2a2816f039e2d9c0e846a783fe080c0c445fb961a0c1c2a28360813302e404c85fa8d4b0b1421746958cf61672348c35706b20612346ca011406061a345ca01111617820a5c14b025a28fa344c3b91dbd1a06585873d104a16aa33ecb0b0e921a1c0d04391925e0e4458646799e7a3d4213ccf2d1e0209e2334ced71dd5199e1378ec68ccb3ab476346639d5a3b0230dce831d3118660f38e6c8c2f395c736453b9cae39ca294c53b0a5118566d98dc68c2736cc6e6461184c636722ffcd891b3917f66c48da284b309646ba4033806635422abcd351aa115360198d4a8a7b34d46a545318a4a186c77645258a46186476c452384de185c761426f84de1854757426f84b6184c74d425b843e1534742421f83ce14c473741e783ce087c12d826f1c31079e0f38e58843f140410f86111bbd140627885ff1b9113c616e85fd1b690b76131853d1b3d098e13185251b15098e12c85231aed09660d682631ac106b601982591a9900ce11f81ad1a6d0036007800d031a018c16e803287630ec44908929074e13c224bc7a3043a155a1ebcb0b0e92211c33f8810878f1d1c4ff81910e421c34380434992a618f40c7865506910efe07680e907ad097e0c88a03078d06f60de825e83c306f465d81e10a02334a11fc1bd047e125c65e4331877e0cc230fc3bf0c3d149e293861e8cc33d7c7b8465f9eba3dc232ecf5f1edd196e7ae8f6e8cb33cd47a546519e6a3d22324cef704f919067678ee48c773b3477246379d9e3b8a31acecd1dc518ce7528eba8c6339e4747462f9cf63a3a316ce7b1d2118ae1338e6283bf374c0ef46299baa077a313cdab1b7d18966d58dc08c4736046ca400b801635b2134c00b1ad5097e65d823e837b097c0de8c9284bf323c653423b9f8208ea125cfc11f89036e06d8d54842f036c6a9400b81b6002c6ab41cb842e34e206dc623049609a412f80db039633fa311c2171a7d188610b8d3a84773f0c11d419b9f6e066a198cfa70661187e7d283308af33e8c2bc461d9f4215e21dfcf7f077d149e7be83be891f3de4247444f9eea113a13ecf0904f909ee783827a86f33c141bc85271e250de61bc8f208c373b5430ccebf0c2f3aac30ace970c273a042a6ce6b0a63079c72a42679c46099a132ce1f04c9097670d825c8a53385c12d41e784de14a42988e1503ce38aa298c5311c7114a62948e4683bf37940ef42479bc6091a116cde1045914ee6ee821e84df1844137853b1bb615346f5453b8a7637e2308cdc50bff36c42fecd9b0a7b361c292cd730a473574131cd4904b306b4699423f99a207820d6c501035a098c12c8cf3199e08fa0d6c1ad1a49140665c8497991e328a0edcc1f03b509fe60e81da847709fc11d85231f9d08ee11d8fd684ff09fc24b85231f99125e11d8fd4877f0efc7c985251f110efe1df8f9c891f123c7c885251f0d123e1df8f9a889f113c7c785251f09113e1df8f9884fb09f42938f1684fb0de4792427b84f6149c78a427b86f23c8a13cc2790a4e3c4213cc3791e3d099e133827903ce38ca13cc5311c81099e2948e4e84cb099413381e71c61099e2988e3e84cb14a4726425d84ba09940f38e2e84cb14c471e425d8a52392a12dc25b04ba079c716425d8a6238ea12dc5291c91077e0ef825b0a9a37ca12dc53b1c01091e13e82470a9a37c2123c53b1bfd08b613d822d0a9a37ba116c53b1bf9087e13c821f0a9a37b210fc53b1bf5085e10b826701b633e412e4217835a34a20f0c1e104ca096c1238cf483c306b469341db845a14040ed821f03c2085c29e436d9f1608f47c6436986da123c58242f380022c341b48035092e0bca155c98b130e113c1554487831e02d4243415b832206bc0be815a8997221c26544cf800222c4446886685d32c2c42382e8899b000426744c7960e1e742664495831e131a248c29702d2125424844b9960e011c25c45fb831e121a24ec50d088d11b624e8b1288c705dc2364459949a293c2318458887719bc21d43f387e62c3a1aec18f06910b8624f82e0801300241ae41f583ea2c1a0f8c00503e10a8e0c882a28be7333436c8cca8bcf10745c1841e83ab10845a4841a833f1a6c5d586a082f30654286817903fe05ac0cf41d3960e074c5ac81d48bcb214c0048a8d13ea2bb21c1c38302550b6650382d881a7064c06945e38ece2c1a2f0c00110cd177e0cc8a968bbb001445145db920e2c3a2ecc8171615175e4098b0a859b27a416645d580020bca2e9c0030c55065e0cb89f88ba3236c58645cf91b22c32165c2cb161d17364848b0e8b9706440ad4093831e024a1b0c361161917260c680328b8f06540cf456f833215ba0ecc1d9160d17160e98b06839f073c58345c383aa2c1a0ebc1d7160d14b62968b108b83064438042e5800e0b922dfc36916190d8e1b18b0c8b7b1d9458345bb8ebe2c1a2dcc8d3161906760ce8ae88b6f235c5864385870a2c3a2dac37b161d16ce5528b128b632aa458945af80122bb22d6caa1162516ae40c8b0a8b532aac58945a7954e2c4a2d2caa3162504960928b048247048c58245a38d922c122cec18f0c6d166e3668b048aef1b0c582424990362c2a118c6c71609073640a8b0a8343) (q (ReplayFast.packedGroup 6 0x21042d54037915e00da425c06f04a120d6585883b10461762417cb0513d615da414cb0703b22cdc0eb4353961606845d885aa868f0d4c1a38b0f11562c32034c24f00d20952232c29708c9206e38d8a870f1a2efc3c846859296253c0c345359616061c34281a08a2715f418285128a5f14d4297481993f61b045234817961e06fc5bf837e8ffb0c5c1da86b0891b17a40dd43e18b1a12321b2cf611ec613241f04363961a0d945bc83628183147c0c48a630ff900ee060803b031120563e48f44902702ec20d4811905229cc0ce480f96f20faa20dc41d16fe106a406c0c30311103e58586c5081d1ffe07580e70ffe2c2a405c06706e920260f2831f100f29245db8a42900b02ec20e48039056058c5834801904e191c34c47ff904a1b142eb47fd8006062a3fdcb0d060e126a3fcca010ff11f3e58587cf0b550a3e1478b4705151fe645686c2896712cc29647f7961620942cc42c98592093a3f9c1c510821fca3faca8704291fbe3f78b0a8fe702ec14342df8bea0b7a3f6c9fb15a62ab224ccb0709321fb23f8c039005e170a3f7c8410d011fb60b18030829305ac28684dc8217028c1f541038206052408547e99cce2c3c7438e890742394c30b47e795aa16b23f2cd591ab6087411281888fc3122c3edc0bb082d0e9636883a48fb32c34183853706c101f60e8807d0b891f5630682308fa704d409b8b1c8fa30ed418e86b68c1314dc0e3424396262b5419542418486090426945ed8cfe1d0c30485ec8f9f0714420828e8eef06540c542ef97120bba3bac9c913a62c7a324cb0b0cee1662124c66b0491113e3ba864884f31ddc3ba827884ff09fc22743798eea0de2310c36d0c4114a6284852883cf0db428481db03ce39ca12ec50904b913c61b681db09e23732132c50904c918ae284862a842f0db410b41cb86da072a019c1db06da00ca06dc36d01b509be0ed850906da09bc760421f86da14240ed821e8c33076c1b685090c3118461b681db0c210b761b681db05b9148e0ed850906da148a12dc1db06da142412d8e988a9b076c1b6854c8a030db40ed85008f9b076c1b684f11b8d09661b681db04b106b61b681db035908fe1b681db047d069e1b681db034d098e1b681db04c6368a311c00b0c45199e1b6850903b6199a293c27f0a4d0cc613f83308c3f09fc30f448f84fe123a32cc7770cb119463bb865084f71dd413d427d8eea3be413e47cb8eee3cc23e4c7771e651f1e3378673030d1f164e9819c8f8706042e547c1830a07e418e84168063074401881d68f7f0c1c23383b307cd0e061c08b0a8f7b0ff46dd47b1960a03dc30084ae898f2c1c26385ef0f3a1ec23ddc18b0d82221c522471f911a1c7a3dcc9471292061a3dbcad50e9f2aec3a747b5960a036409445e3960e178c3d8cbb509690cf61d982d306790ec673e83b11cfd176e587860d150e176a21bc431086e2c7219fc33f068a06123d7cb1315ae16b23d6cccd0db2332a0f0cea9077207823d5c58d03060a223cfc6c113f60f523cdc1db06da06b41ff8584871b0e2c1c68b1c8f2f22cc3cac9e3135d1e4e2b2878f9ce21e2e7288e5a85df11ac17747859d0e3a242b28e510c2d1e0613f8f5b0e8a198430f848f0ee7066c30e83730ee51dc645288a9030d09a624083b3082d002e1b682690f0235143be877100151e0610b800a8efb1cd4697477796223c9c2548f2886db33bc0b88cf084ff0db458841db8eee076c2fb827e8eef2c1c3bb81db0bf209fa3bbcb0d04fe013c0ed47759dfa11d477d47739f8e08ea3b8c1cb01b51d9e2c28d3080b3016401185c88d6b07fc35a4765862a109c0ea476390d2220c2f0476180c600f42e4475f8daa1b5c58f475d8be21a7a3adcb050da219342cd4759960a062c30184ae8eaf2c14368864d0b45194e58685cf0ba217e422681d086bb194c1ae47139122292a17ccb0714ee1c4c17c45b985fe1d520a8c56702a216e23aac3190ba911d64ea847516191d4e04281888ea32c3415f818b10f617423a7c9fb0b651c3638685d08e1f0e5c0c441f5960e1e6438781f51742178a297c52f16391d363cc818a8e8b3dac7b683331e9a3d522b8c57105c5078675881bd9d8a3b6a0d3c1bd034e078239fce870e73396c73847379ab21ebc6ad47359ab2081c6ad44399da210e476942ab8a0e136a0cbc2ab032e2c7a399cf411ea91cc6582872f8176048a396cd590f52356a395cd851b191ca60b784d88e3f21bc2f0435186a20d2c0c247199ab21e8c6ad45099c220c2470945078a12141a381c7030b811c365d085ce8e0b183458247018b82061a37fcec91dbd0c6e18d85d4888311040c445078a0e2c7237ecd8d1b410fce30683f28df7166c5d682308df317c4369869e8def2c14368864f0b451bd658685f514ee16e2379c6550b391bc641586f08ad316340c1856880932c342a0804906c10a361458b6105191bc639e881c8ddf0c1421383ee8dc31d2c0d046df960e15040b786df0356074236fcb070a8205bc17e86c903a11b762f581ba8db712642ec46cd852e05dc35c46cb8e921d1c0c346c983520612363c0bd017615da362c7430e82061a2f6c5ed037503760e280bd0aed02661e180dd01311b0e43885e0841f163c2d642098412083c16946c194a2294c0c546bf838a176235ec30709a6136c04082368d772c1c101804703a5) (ReplayFast.packedGroup 6 0x35c46be495f9ae235e24aec8b71d41256e2c085a48b4716fc01a80c508c9080615d820103ad0fde1fb85a292b32244524405580aa1722481c71b14a6240a006c1850b260104006494f815e04920b2c1650b95252e02080e3001925160db85d88ee7010447446f785a204e4442446f82ea172a12dcb050cd627c437b875880932c342378048843f35c445b8915043e186c405825a8c3f104430f877289772c1c0b488290106095206ec17b052e12ec06e828a8c27184c116494196262af42d247d5960a27ac3ea48d582de2352405ce67075e39a229fcda70a7d082e4058b0e84130824105810092771b2c423881c92732c4c2c0857f17b6169a15cc69d173e1a8215ac2b9056a06223decd991b4a1ef21c8ce7d072239fa26bc4db16be135a49bc143024924d6023838f06c524c62428b04925b20547ac492b916222cc0c34929809e0d82364c1ab0d91095e24882568bef1854294404f8bee013c583454986760e3458e85490709021e03d80870d71095e23281890146095a0aac8870509054e20f8b4d084105360a68153100d053e0a78155100d249e5c4845e920b19dc48245e1830e1a142f04925878a2534233845e82b7059c0ad4923961e15641a785b4923f129c2c9491d922a2c1465a87ad03590a462328290847f08fc48acc8b036e3232489cd8f1b42233a488c60d13e2244a487c7b11ce91ca629c8728921b212454285ae921705bc4504909830a02e420b42b185020ac41c6490782da094211fc23f034e1eb465b490590560732481ca45179a291a3edc69f0d3a215402782c503a10b6e0c4830505b51b762c687da8ceb19d436e4901863e16343f048fd885602c42f348f99616209c2cc44c39cfa130c73f48f78176149247ac22d1b6e372a3bbce7d0eee39fa479c03900560492478c85b1e811496292841691df02ec73383ab0fc214965c684188a1301040c243ef83c2216a1bcc2d30eca1074058818886db0f9c03683ee83b71f241bc836d0a12076c2928ef0845b1f2411642678f92099a294c7c90a51091e3e482468c531f2431441df8f92077a10fc7c9043d18663e4861884b71f2412d48ed960a12141d980bb0bce00a416948eb8cda26fc4d7430d861a1752474c0e300c21722473cb0b0e8e0ba2472cb11093e238e29c852c91c317d458348df939a17d434c48dd962625342d648db8cd6209c40e48d982da143426c48d78ac23af2395cdbb0a7e158c39548d58afa093a254c4a91621234e30388b490cb181443247b39ab21ecc6ad48d19cfa24a473f48cf87fa36da466ca3f17ae2902464c4e51e9919e67b38f6908a23ce433c48c59ec23d8c53280c08e1f39f473f80ff0e1d020604084da8aef19542bb48c385360a5458e48c1852e05ec14741bf961e0e1459d81be917f207c41e85aa88e739f42398e7e8abf2c3c2af80670b691c8e39185c0917b0f142d646e98176121420b46e38dc61ba41d647c99bb20b146eb40db8f92036c45d8d4e81b7036c6b348bb9ab2356c5b78d44916f3a541e28e9281833d840608f62916b19cc36e48ab8d1a1c02451c66b16091f0e2c085b0895b08a425687c291430294160824f113f2dc4126489d847a1544523467f961621043a581a0861f0c3c2ea40d78356035a33dc67b0cfe061a44dcb0f00ce12242da4073840a080458e40578c7e1672026c18908ca028c02b8073009a034a44ccb05090a00a244acb0d08ce0c1c01a421d960e05a410e81d68c1f183444a406b8c1e01ac582462783761b743134897961a21c437a489590a20702449c255168a095a109c1950749082e105821305a520e66d682b51b5d0fb61f68b4507dd189e0278b0c8c4b189c3128dad1b5e36945ba8d988ffb26dc4a189ae822b1a6c08a86988fa3004400981f9062e120420b4659836e175a328ce7d1cfe159449a8b0c8ab72c140fc8485015a156a13ec27d0cb1097613e8650845b08b412e4217842e359a3e4c0db1ad119663e486588a631f247a3427986f23b5c778426784f214240ed836d0a610996132850904ce39923e5c2651cc11ec61328e5e86f30de43e5427b9dea09ea162c2c510722c1a1bdc3d5161e291c5218a8b03ca0dea2dcc355030a160c3fe434b86960eec2dc42499616211c12446b58d6a2c1a3b0c0f50f61035e06b87608e3f229438f474f8e9e2c4a3dbc7b716251a2e4a8868a8eab2c4c55d89fb15451ac6250831d0d6115762ae8b0c869b0d343aa44ab868212ac3e847779242130c49487768ff325543fc40c18a420302266c4a5076a0bfc266488b8e121d042e045578c42155a442cb05015e04a2441cad30b51220656b85a690ff12ac256818490ef21f4563896e90eb09340b78b0690e719dc437c8410de121b6589893d15a61d3a3aac4ab0ea921ae779827a90d317d42fb836090cf05440c548658f3a1e42095c0630255218e38a870290c32c140948b390255113e227865090bf394c72d439b87360e7c58e4053835a09641ff87351a890136026805304a5217676d885b8f963bbc1bc48599056175a42bc13d0db22c12039c06d00e6094a02bc05700de094a42ac69d173a1a7a3a6c79d0e99214e6668ccb027a1eb4582484b80ae212a1d5ce6906ee399a1cfce7d073e39fa1cdce7f1cfa0e6c1d5884f961e0e8458643af9cfa2e2c73f439f875e0e7c58746698cd209e2426cb0b0e7a)))) (q (q (ReplayFast.packedGroup 6 0x18ca2b1c5f70ac62572521c3a11ca528f62ab89b6800f1944003839a947726b40d04a39961e399c1d0879c946f1c3c0c984728bd72c344e685eb065d28d65878e690aca27424edc48505dd20be3e388f88e0b32dc10f467b8e0a20ba11dc53902de15f426e419b833608ea0a2c14519990fce58789f107e5176e587889113e2176a116c61313b608b22bbc8470e8e1b2c33d8576916b182c45a4a3183ca224437440f781ea03da1fcc68307f109ee76d827a945b25ec13d4a2b89f206b2514ca370f19277e3e58e748c0f277c23941c190821d2430381c08e031b2c380443f999a10fc66544ad835212b2513c99f148928967348b0f1cba26e47388e510aca26ca1e9c6cb030e182c42081c080932c341a1804887930f241e9841c92b32b4c4ac49639616209c32446178e3629021d3ce53161a26cc4b18e7d1cfe0e9c30b4801939a17ac4004a23904e092250fc1a70a79285e73a8a0d9d1624d24b0c0b501250c5672889b883ab0c540ea478f8f1e26ca1c8cd451a622c1c4d989b907220e5c4b049c59b0a36342fe89c494173b2c76f49ff817621822c8c5930b2108866ac82211ab526e629d89b312c60e84734861692c31ea416e85f684ff3d9c13f495d9b0a0b741fe85f685630ac4157838c864f0074057807885170a3c14580bd064d015e3378056892f125c6ac464d9ec229547b146298c9a2c12132c62904c9077e0ef82648c5718a4315424b83be18aa0cdc19b049518ce4ae863292bf257475b493592ba3ad210bc21712c1036e06d8960848f374412348d39aca257a2a4c549161d218e4dc8b0a8e7724d4586420184022c1a358c74911a519d6215858d07661204059831f0845144e00e80190a251856457867489431cec431434b89420d2a2f6c8a90bd90ed61da86b08a531854294496786ca18044a747d3840613ba30dc61b02451ed658287d30f691f3605a8184868b259c7b141e980ba050c0f441a3868a068a243c09d090d1dce3e685288347068c3b949f98a3614640c449e38146034a4cfc83110460dc24a7c99f1ec1244e52d8f6290af2c1442b894e8b5f2b642d746f79b6e184a300c6f7160913c64f1891281ef2c1407b8600845b13c411649f787fe17f24f9c5ff0f520ffa30ac61107fa18524f4c48f04fd06f60de827a92c73a244b149e590820d4a4f1c9db1b6d27861d9857988ce117a18ac31503110dce6668143199509fe198827f033615e412583730475051e26d8b5b09a905166658145028d277e0ca870e936326c458249db8ac636624eac9d50a5113be7b08f63075a148428f84ee93af13e430c498994a2221c5244805890a2012330c0fd01ee03ec3dd44119eb210443308f411e7211444c449218a623d621d3c921074e14a43d489d5932e1852468c719076122de73e8e7f11a222da3f4c963075e1fa24e8ce711365273e0db81a0938b0ff46db49c3876604042f349c19b9e091a4dec0a307e126e641385d881bb230406e49b79ac6257a484c1f91211125e24b8d5a93673a1c4b149b185aa08420f9c1f30d81269629e83fe93473ac476249a196e20a224cfc9851ec5094e1288b5904a526761ff8d8e93330a340568464932f0ffc2ff493387661d8616984208ca339f473f865112662c7a326c64d0ec1265672e8e70932717fc2fb49919d0e258c75843979cfa0e5c73f47598eb2258a4b7c645133e25ba3d4cd591ab61f940c987a8931f001427c498d8082074225eceb11e823b1442e44218842107418884bc9317372c11649899ed6123c30f4147828e2c724c3c0bb0b211cfe39f89628a03140429449858a3e14840c449838be2159a4bfc0bb11860b4414447f3838a21043f98b7101760a224bec6691e8525ee7598ec507723b6a30dc1c50341186630c821f0c3625c62b28e508f3b185c30d45af909216ba3c2c0af031110c6058813b0862034a38ec9710e3917be583879d0bde12d23abcd450f091c7638e875692f322644bbc0ad00f11cfe7348b0f161a394c2b2873e80af195c02b47858a9a1e124bac9f513c20dc23c2c3ff0ece014a3acce69161e397473887848e3b03dc07d871c8eaf1d5c3ac497381ee1d624b8c0f501f21c721aec63f06b9206e0b181848f471e8c40d446d8b1e11b24b6c1d70f531e8c3d4818a895b058c256496b960a211c12d476181f603e41d2859b174a1d5a15acdad056a36ba300c3a50ec218045d6859a8e3b1b0452483d5110e1c740c545cb82c6172a397c4850e5d21560c9818a8f9305ec2e3469f82de1f2202ac8550d3e17e40e84023804601524b4c6190c35259e52d8a61163d25967598ec4922b298c0c548b79242062a313c60b0c4d19e67a68f550cf1187630e83728f93160455d84d28f030b142eb40539ae2245402941db916e35c448a81da84cf22dc48a8d7104cd104620887808f3735c448a879a8c3722dc30d41e79ae224543e481e689e324546b884f08c6722dc319437d916e0df2019c915006509be45b89151ae21f241374619922a35c430c4611922a35c430842dd922a35c416e4523916e35c448a87c90a45153648a854c8a0324546b885008f9b24546b887cc84b324546b88258835b24540d641a7922a069a1ffcd7107fd098e6b8891504c5188e6b88622801735c40058d811b2d199e45b8d71122a1f24333419b8822066a1b9c41106e5258e45b8e9c92c3) (q (ReplayFast.packedGroup 6 0x19ac49889269253013c58642e38cd624c456d429b85360b8a28cc20f05d62c4a171c51905c51e6e28a810083ef2b740fb4757847e1d5a2dbc57d0b6d014e3cd8053160d215e583804100f91a8e3358645139a1b442fa882b0d450ffe586833b1251085e0748a128397085c6ac80db039634c46978b6d1ab5024604d8090845b08b41ff465381d227a215bc6d910ad098e15b865284b30964131472381d21c8a474c1af11d12a2e12c8ac093cb279458540ff81fe2c3a4e5c9cb161515de2bb8b04905f20bc58548bf845622fa4fecad3151527164e28b0e836306c45884875904e21d2361c9fd0d852a164158a8c904b209458546f18cd61bc2512ca25161522d63a488b49447288c5854a5d94ba2c3a2d7ca850b5d2aae58985b117aa169249fcaab162504c63a382a28143028409846b58d6a2c1a159ca790565056e253815a8e3f251c38f4057927e015a220c4411da117ee58684670bf5203e051880e9107220c589440581d603c45898ad308092bd600c80150fc9006e00f801b0fc910662c6841895e7128c148469d8602109c1f640558d3a0b1402a4987930e2c124ffc9ff16092bc658282d500952bbe175820e813f109c1f6809f083d01ce2c5858900e5094e358825294eb0b4c0a948bf817213ca3a9c4d90ea6075a325c8bf1615094e17588ea805b0e1401685b480972c1405d8898807f00fc02582528a0b2c4c56a8504838f05bc0e346398c72192a0e3c545038d0c5618a8b0c833b29d455a819c94bf297c5894aed93f6220a488c19508191d5e3ab891095d71c9c3dd48378c7e103a173c281161e0b9c59e83848e2b297c589419d906e0672383c30708111c0638a87070e012b9e2be8ae695d32c2c4174ae785fe1ff2509c72113d2284c5234ae58c022c72471c50f11c5246e04e822b049d174e48d85d295c711a42308072828f0c140a348d5852e07fc2e34179852e05e244fc16f0afa227c46a4575853215d2570c49f031211f4182823a88833b4c21c84408edf2af42d8475380621d4a3b4c76f0ed12b7e509871287cf0bec1f34add869e2c3a44dcb0f069e156444d4507893e141c17b45b7814609422bac0a30499110e5cf85b6821715d4221810a91c705c417b43638a820d8a26ac2ff09a90bce24488e281230bfc04882f295b706dc33b845e87d7028c21583ea9103220458944c7960e20ac39e84c6910322045ec87ae8b672af42d94a9995762a62092cb05091604920fbcb0f090207da158c28105622b6605182528c833b2c320844f0cb6149c0cd861d091e3dac7ac881510d62b361dc8ede958f16042d84477961e0da423b8b3d05cd1a860cf86a10d36029c23a83e695872c2c33588f8934b1d2c58549119a8a2c1c6978585134911fe5438910826f2c1409b847f02510c665878551063216d2466ca8711992b06131898a955b029c05282de955302ec1464aa7822a1d32552c02f004e0492461cb0b15420ba21c9c3931185140e281828e899f0b0c0c382eb099d035e1aa80d6954705dc1cb46b5834a1ad2550c74b0a59126e1b6849a836315640d847ed957a25343f64a9f96161b2c1744a9d857609524f4c7210e011ff60b784828cf33d347a18f550cf23db44f44071914e1ff2028c07100a21072407c80f07d11cae6c687bd1b4e1caa54dc01b002a02c4169841c826310ac058813101a51f26035860d03ed1ad629c86b489e3062423287c884c708fc3108d4f136e363c13184f107fd0c7618e86dc93cb1b2c4f2461f891e187a54ccb131286169254bc593090d07d6583873d03e9266e2fa8a770ed11d7e4cd875e845b0b7411647739b321dca1a2c3451ec123a60c2869111d12a564e6843a9527127c23e872894cf160c5334a399ca228e2325c64b0b391b0e44686c29523027404947e58fca2c1c2c24a8f904e15f40518875858a20ac43a47e796261f9a546cb07058a05bc0e847d9961a119c3ec4a8b8b1e02ec0564a8996262b4c46e407780ee020c1444a818a722c424e2c91915020a12137cd851b320ff413743ff847e18846a789b70a7a0ffc4e28d8505ba0ff430941dd802a005c00c81dc94d32c4c55d8a6894ff00dc4754a7d8c7e237a378c8470de129a634685a494b72c4c1618a6881030204269407b810a01ec0fe472385861c8a512c82b14b520b61be8634871304e458e42b187120e3c158470d82ee06221ccc4650732230a1cbc1a50d4e07f206bc0d703090ace416870c85630acc15840ff936628941cb80ff056a17da164c2c5059129ee39388cc94db0794448889a94d7120403380bb05aa164c0974a49962608c655f8a5e83e708c408781f290af2c1442b8a4884c30984138825494d32b4c25b415b8452056a533c1850946056a527c9cd0bea0cba4e5c82b13952206589888093971f1c2eb470d93961c32471c59308bd0b2644f82c88e1b2adc0ce41b1834a238a0d7c1b1035d0ade3868b0c85670adc1598188907720ec2d54a4d9ee6123a38bc065102d07ce5268a4f03e51c0e38b87029227244c7b04a5d80be0e3c40b41af835e0612412c82514b91c7e502871e94bf169c5ed85a494bb175c5d985aa94b719dc2eb4a59962627ec2ca42479b6e091a4fccccd1996050c42989f90289285e3d88a1694af01ac17a4a538be21b4c34d48018ce62002524c143031128f611f8a3c847b08f45884a459d16) (ReplayFast.packedGroup 6 0x39da310c7b10c5918466dc898a8397072c6c940db81b636422fec0db1b25002e06d800a80a7014c2fe45ff80a617fa2abc0531b1d08fe11f855684b308fc31041a7834e155a04ac2590c21024604a8090823b12a408e47db8fb62c4a410c677126108b612c822c8ca703c432947ff8ffe2c2a40ec73d107a208440e497394722c2a4b7ca071469238629b88e089cf25bc588409b8136023c27384da8b8b1714588481195da2c4a2aec55d16191dbe4b98b108e7f29d4589457395322c4a1acc76f16250a6e2b9829a85d32b1440840ff81de0d62072c2e91625037e2c78aa881ab03fc39f40d181be039406a80d112fd121e070848687ef0fdc582435d92920d72074ca0301d102a607180a8963712a42d648b5915222d2342c9e70d0a26ba3cac8a70f291ffe33987fe90af189442b41df9382077a42bc85703bd2bf60d386208e8336641fe813a8e1303b43a087090e452a9e06d800b1b26189254bc4ad0f8129ee4fd820291e72a9447981ce85af1d1c16b4a398e8e0e0216bc84705ad158e0db840e85bb0b742b1471394722c32243c3bd090d047624f811d05c1143e0988721146a05c438982e10a1d047608e8958946b1c843fa47738e42097a2b1c5630ee5155642983730aaa13e24ddc9bb10b51d4615f8afd0ea12386586844d0a722384197450f8a1e13621e9ca8707a50596364816493632c1403389b0945f0ecc34e4a2996161b2c51140718d0601c24ddcebd03c125be29c81a50af504562fa81148227044c4dd896e8fd328d43f489b293c70a6421589e28d87229c4aa86c28b8b154c2e249838e9615ea430cb050162014443048cd8e4a233246dc74711b525c65898953110116ce56985b288130274204435786ae2a5c348491193f62a6242ccb0b0cee21621dac3570769176e5178a28868f0d1c1a785da915f333466588530dce1dda21bcb05090a04a2037cb05110a02bc03743959cd22c3c316863112e21ec2099c227086d04461ca8392808704cc02181108d6318344c14375915e1ac2055cb0f11360d3c244806701560dd2447cd450b0a1c0242bc72b1381153e55384b48a8f151c2a78b1c81072c1c0b4808304a9108616987610b1e1082407c2d3101e06223abc7570bfd10ce42b8b10884310840a98b4d03ca0c4453d829086e30dc421945e1911e1782220c911088117a658385e90bc52bee29b8b108c5f25341e289008c5b18b4317880b1ce9048e1368275024511fe448847e8c1f2a1c307453d847e14f24c1c9f10d9d1d463a88b0c8ffb19dc47c4751857e260c3a8455d8ffa1572467c8cf13151c066a789b6896312c47b040e981d203b4078870086830d042ea4a7593f62a22173cb0f003a007c17349d1869e2c424c9c73d0e96239458343f9914e0fe24b9c1ab11c91e8611387a1160d10f6585884707e904ee6d28dba81a704ec21e80d2926f26e43ab899290ab2c3c73383a113a11ece3d9885491130ecc53a42e789020b9a3e2cd8507fa140233dc0f30cf51cee41887c48cf703d44b94261874a09820f9c1f3160915de39d87608407163c2d841f1960a279c4238b0f0bb619ec30688b3116219542bb82d7030d053e2c28b06829b22240a7814d03e107f602f820303f9020e03f808303ad172e57d8b1284c3209c49b41638b96058c130498993f62622309c7111335184630883fd0c251bee37d8b049267120449942e7961e0ce417347c38b1e1f0a58cc5810e2924de32182b880b72c1402d8936931f0f843e0473790a61cdc4c787e48de7254c3794b178b022aaa58ac30704452c261d986ee8fb70b0c57d446f8fb60154586416182c211ba581c0bd01762c1442386830cf526360c387711169215e586854106761cea3fecbc70acd171624f857a83ff2c1c2a081ff03a50ba64a18754854f01042dc403588962c2c174873d161a2c1c2a086830b320b143a58035008205bc0e84035845208ac22b85a10b3e2c3458582e90e7a2c1c2a086830b320b141eb88e705d61d2c1538185006a17143aa82fc806b2c3417d803507da0b4c17d83ed160e05a40eb821b0432040217ec2fd0ff91f062c687c08b8b160438a403b960e2c34020885700761712189cb070a82160c0b7898c8503211c0e28210837f007400f8b0f06760a041898551037d2c06582868313d6043a527ca4f1619250658989fb12810be658385f505f1185e532861680df01bc14448558e6e21543f24aff881a000c2204a69890a278224ec9eb114e23aa04bc09716250d66589894714d102a61ac8022812f1a3455e8aaa8127025c0548092828f12740a34afd978e173a4d0c6730cde1a3223dc47b08c2249a2b7c0ab0add05960c2858302c9120e17f84828fb3030c39447978b0216c215bcccd056e332a2afcb0f09160c7c2af43b180360ec2027c797009e182a3cbc74916151a1e1d983ea809f1e5c5868687116606ec0278b1106861f62143c9a1050d2bee56985ac8d0f1a1c5854af990b60ee476d47979616253434389bf0f2d278e05989e295ef0c7c2458422828f062423e814695bb01440c44a838dc60d122ddcb070d8a16ea35fc8270d7d24262c6890885af183454382d680132a0c004407193d601c2560c2d500ce07f2546c539093927d647382ea8ba32c341a18894801327d40044443961a110c2e84a1383ca22440a949e9961a0d0c3ec4931836e))) (q (ReplayFast.packedGroup 6 0x12320f0c16f0afa134a0d9c9b30a021fa2037c06f1585060e365838080df2c440378b0512c6036424282ee82ab39445868b0f1cce0e8450b40cf9cb62152037c0cf00de102a08fc5370b89033e5838b2302a9023623a8467112e2294586407f85aa2452037c1ef036e2c44582896300de0d0c534406f82aa2c140f081ef036e2c4424f855f090a01bc58685f5162619cc33782c302aa2c4456a8709048622f42d887c70ee2047c4108ab908ea173c19488e1122e17140d98353103e21140f1406f8b1a060c2d086bf017627fc578806f0f5611f404683b311da20842f380cf00fe11841e683cf0a5e13720f7c8270b3107860aa8b23160d05564138b1102aa0d0c1d9846705c616620aac1551016102a0aacb13161a1fbc4058b0501760b543ff888b07723af46e18ca104b207bc697823f03be394441989c10c423aa41be863512c6121465b85f50f0e3d34773882716222e247cf8f7309ce06dc33782f113fe08343218b0f1cce0e844878a0d1d923b7c435827d0822216c0f089b31ce2396c54881ad03aa07d416c8a8702a9139e413859882ab1dc40aa41ef96222c1424288af036e1cc44c381ef09ce121c2c148af904e1662445c5f5104e2afc54a86e10586222c10188ae90172b0c582848516222c1c4138599036e1cc44c381ef09ce121c2c147ef8fde209c405866b085d202e5888931036e2c142428b21130e202a498c8270b311e7e392879e90172c1c376cae714e905560aa8b0e84c319ac07c82608d133af434482a51d910aa675e83b90c690a963e5880b1261075666686ed1995033e06782a5055207520f9c97503e5164658280bb090a16420aac2bf02aa062a05bc0e1016d140665b85008763399c58783b1074225a257dce67161e277c592441b816610ac20d48a38672011c1c78467060e2bec1b546bf85aa228c35f42e786220b9a594c3c5149122be39382868a0322bc2804b279cba39c43f4483b948625a240fc81f107523c61d9848506f111ce0f088f0853b36bc14e8dac803b007c00e84c281fb03cc07a8472802f03ec07e8472802b005400b84c2964b283452187da96472c442a9849f09cd2c865898ad506b114ee72883150a7624c2427c84f10b50d5e0ad83568b672c4c4fd83210b652bf64fb8aec8e632c14242873084c303ec13044b594e212d23c3c06b0f0e06dc3358b05090a1cc23c3c787104e1762398cb0505aa1cc23cacd990f292a4611f8d990e6e2a42551caa303112b364ce897e952336845764a75890e299a51ece510fb5219e4d98930897b26cc25e45679392245c2b3402f8cee00ba01bc03710cd27560db85d69377277c3c947db9cb6190239bc99d0e6e155a3cac99d15f91e160ca84c28c831ec453a40979f3e3aa47588ecb159a19044358f3904fa104404b89ba8ea30c843ed46e196261ee452444bf8b2629a2231c2c30b290d8e72d886b0f622a421accb1313f60d62193c751161907662c78463097d073e00a8326836b26fc17583f8804f009c588402b914a1e12013cb0700562c140138b0b036e14e401886e1038a02ec552403986c62c32015cb11005622da017c94d0f2900ae0138b07036e269401581b5160a02ec47981c5034100ae58381d9039e2da45884027960e009c01581d9039e2da4588402b805600e41c14027804e00bc1c143b18bfe17dc7298b0d0f3a0ec410f495f9a8a257c2a68a3c8be7257c6a28cb519421eb42a685f28dd736641fe89d48dc71b8c1d686eb068924d64238cb68f2728343c9893495fb3684576c3fd11e92b66183836a8d2f12a4544442385a60ecc21141339ab2356c11081330fc9190e37386430d2d1cbe3978b0489e714f44cb85f71cce2c3c3ce88af043d10065868115080102de05b84f28f2b26fc3ca432d95aa0cb2466cad5119925ee2ff899710a6125a187c18505060c3a3c2c8710d150a463c2829087eb0fd458548b7960e14e401845f3960a32d42f98a3c8d772c1c0d285410d75213e75e897a8e1f2c4c190888088e711cc45b8b0d0aca2c3a261c70f0986213a2afcb0f069e157a3d7cb1312a21eba562ca45101618ca554c66b108e1b82447c23f111e34c247bc31f0b1a122c47b4907852e241a54cc29915b1257e6a2895e95233b7c7648a75941a24d4405c80b1ce1290658280bb0051146e08085890a3515c6582806304210ede05c83b71521146e152851b0ae104ae58280e3025528f64ce87670aad28e607680ef1395220e0e281cc89af14e40b784d709a212a42c08882837320ac58385391509031635381b9060a031426849298d4e24a40c44a35895206c2494c02f03a5245605d856916e21eaa2fcc5f91251234e5208617122908fe11f89b711a622ec29e4a1f93ee0ff447a48a1960a32d44504a038642220a450c7ad0a99104629884108b970c842e5401989020064188888886cf120419c89e083c7078c1b385b090b315f445043f590560fd21ccc85916150e4e1c9839d08c90e4e1c98398906717f43de42f990660be24c5c53d132d21663628858841b019c106497f9b320ff46d08246834f069c4db88d31176287a4afcafd1a9e234c4478d31143d215e5838d2f0b0a28f2311c62310ad077e00585fd0c4a1ef40ef491192222c4a10bc0f1042d00ce57e8032926b3a3449a49319d1a257a319ce8d0c651f2e745895e8c5b1f2c31647b18f96) (q (ReplayFast.packedGroup 6 0x20c42f28a8713f61c9456a81c30f1a292c0b78539110e25b22f2cad10bc91afe12c8d8501b61fbc39589c102aa1bfc311865d06fa18d4435827d1a8a14f438e85f70e26114433186bf09411c764cb87670bfd1bbe58286fb021e1b644f184968d7f25f430f464393f62a1c582885115aa1c722f7c4f90a9913ce6a285ef003613ca2f7ce67161e35143ce88d109e5145e29183f31ca5143630f84a18a62190a22acaed15fa1d9c029444d9cce2c3c41d821e881b15f455687be88131684057432d911a0b0c0f7ca87065901de5898077036e07bc5858599058a20ac58381c716220cc6583816f0afa14ac1de41ef962201dc58581b70b3220ac6a28ca11a6214f475482591b0a036c3f7872b1b8627040aa86230cba0df42be8f391b1a117422a84491dce0cc403b8b0b036e16644158b07161a034c03b8b0b036e16644158b071d52328412c8d8501b61fbc6e186230e56270432e837d1b1a07ba198cebd07721a1c37785e11ee61bfc3f2844f10d6287c19843db9d8a1afc2ce4345868a0a144e4869a80ef2c4403b83db00ee2c2c39e8a250de22c141a18a6887b72c1c0e38b0b0a560c1c233826b06260b142cc83b310410ef648d831286571cf4420835284d70ef4204407796262c447548b0f161a0e847338e51194209646c280db00161fbc395862b0c620df403b832b161e2c3458588b51e9a2b9c0b785390afa3ce47548dc31382055406983b70d9204e4582866b108e102c1ed413995ce0edc36485a11712167c58588b51e9a05bc29c857d1e7209ac24280bb07663ce4415873d081619242d58f731dce117c0e2861d08c2012c21b813906c909ae135866b108e0f6a135c48501762b9c1db86c9076616842cf816f0a7215f4182844b0c921bbc1f582c5150a00c40eb87530312095c2c1821904360084080872f04d610721edc2d70db606d47b9857500623b9c4a7861c860b121405d8ae7076e1b241d985a11712167c7a68f391dce117c23083050b063dcc05489670c390c160b785390afa1ca426983db079a227c509841d058a0aec2c785890b322c7433785170586201a09cc139129d034e58788b515ce05bc29c857d12de05b456983f306422c142d684870952281436484d30f8e0c142cc82c501a50cae5738539093e144c58583b70d920a5c58285a1015d0a5e0b7857d0cd6211c378829683df15f424f87290a72144c1998ae702de3ce42d0832b161a2c3c0178ee71d5205546e183fd1056102c4268b051b32121c6d08f730d9223d42bd80cf119207ba195c0af160a19ac4238aa9052f1b6c069c5750ea502be2cf85390a2612b4573816f0afa121c364818501522a4c23280af014615d415d80d30a0d07be758872280ef0ff45888b0f161a0e847338e51194209646c280db00161fbc395862b0c623ce46c68d45160e34bc2c2853d13ee091c48780771e9a2c2c415873d1ee61bc4582816d1b8619241a988f51dce0714329859f0b42121402583b31ec23d8c2648927129e14742308ae482db1cf445a896f15a60c8451c832a80ef3aa41fe8ca104b2361406d87ef0e563514697853d1b1a2c1c2c289f7048e05545888b0f161a0e847338e51001618ac318837d0afa2c2c45a882b0e7a370c205864911ea2c1477380cf1d620d4c4268a39038a1bac38986650be621ac1618077160e20ac3248ee70e7a0ccc24f8f39080a272c250840d0c6e21742278f410a6207bc30f874480ef23b42c680bb0a1a05ec14b816d00ee171a206c40d15fe17bc22688d88fdf096444747cb9d5219743e547e983961ef23e5cafb06fa1872198c0cf0661187675e83b90c391eae5898ad7064216b231dc65b0cc6149c13c819b124218ea3c3c6371366113c32d8eb10a4e282c3c343319d623b1442e8f410c3e1d14247859d0661187631a861c8f0f066c43586e28ca7394475e8b0f019e396c39b8ac50d12178432946258a4e189213fc92d1ed6123c31b885d089e3d042988f5504fd1c06380823e8efb006c26147378f961cdc1524743948a2b1439bc3a110bd1876227861c8e470ee4384c6371416194e12e86528c87149c32146258c4a066a198c33103351c063be87008dcb069c3be80328dc724b431d461d8dfe194a198c3310cbe18741998f4c8d7f21742478f410e8919767338b0f0c62290c31045cf8bc23b1422785cf0ca7196c4358527125a190e0cd863b9ed61896247859c83b7148c76e81da84f33b6c13c45318a62197230fc5311eb5187640a865c8be73b2c77045e19d9218ea2e7cec91dc1002e00586248a4f3e7c293459d9f3e18721c8c0a70b3907ce1c88854838707cc58240c58386031210bc0ed042d172e2f081868b2324a458341638452058a0c1c1831615118e2318b128af3280c589456f8b962c4a008c0110b21047e08f8b108acf159c586455f834e1cda1c9c539162104460888392803f24145854019803e00622abc84711b514be076865283c719cc0f142e785ce2c3a280c5f316090ede11583b680a70cfc02940ff81d603fa273c0ed0e4512364dd8afa867f08fc2ab430f867e0c3a019c033136d10462a28ad8819f2c3472880ce85eb2c3c4f882f4869334c40d38cb7069228a21cbc96f13190ca619c857885df32dc14e84f2850b2a0c37286e2841b01841cb40bf817e15ba0facb0f0b9a2f4414241ef9f3e3dcc30f41e38e86) (ReplayFast.packedGroup 6 0xe401d83b91d7a3aa412c80db0e5625fc57d86ff0016099432e837d0c6a11447a68b0f1a8a2c1c697858508160bbc7b981b30cc628b4758827d1d8a09e40f8410b81662c3c03b80390d862c2c45a864904be3dcc4df867701a2229c1d981b513f62a1c2338a2f021621240fd82eb15de26bc3f98a3113b21c9c51341fb80ee2c2c05980d1064e00e401d83b91d7a3aa46c28ca10fde363412c80db0e5625fc1fe8d991b42370c47a8afb0dfe002c132865d06fa18d47338b07196e34c46a2853d0c9a2c9c7588ec504f609f4587845113f62a1c7a680e90e42198427c87a9076218ea0f8c9210941042e58788b50c9220c441188a7137e27ec5438677059a0d4c3a382eb15de26bc51889d906e2267c4e2877b06b5032e4f588a704a500ee4a681fa80733aa465082591b0a036c3f7872b00163634193897f04ca19741be8d991b420ff40688b0b016619dc03b8e67161e35146e188f513be00e45828cb50c1a1eb442389eb081606d401a854d0faa2c045838d311ca6053c36c8e5b1d6200ec5858039016619dc0f8403b9d7a0aa434483b90b1a278c76280dd0986125c13d81db04ce09f47b9861e8073034458580b300ee2c3c2c68b0309560d0c2338a2f0b42121c1d9848508022c1c2a084ad0b3e1b242c981850152010423281d30432074c583802f00720d840658309007622c4345403b805e167c24283b309e21924162803b0146042c3008430843323c420e821b04320402218c43116391006415864887a3164c025432780ee2c2c05988410cfa0d4c3a382eb064727ec3f340d1961602cc33b80771d52399c5878d8519421fbc6c6825901b61cac0058d45161a39441d089bf114e00bc31586311ee63af41be83b90c6a05445838d310a7a370c4e081550dfe06d45828cb701a22c3c03b80b316162c3445a884106a61d1c4fd850481a336643268b031b421c4c5768663019e3ac45168ec506460ecc2c684ad090a1b7418e85e7084a10a42cf845b0b42121c364818501520b4c0bd80d10a8e11e427b852c864709f413c8f4d1242114425041b5916a06d4473424d89fa14920a8cb0d10561cf42fa8a77022a10040a8874d0c25089e074893b0d260c9a059cea9194209646c280db0fde1cac0058d8d016601dc585824d0766119c410822712fe099432e837d077236646d083fd1b8623d457d86370d3a11447a68ee71cce35141918ebd0dfe21ac13e865b1ee6149c0cd857d0b3a0fac24787e51ed6248442e8ec51d622c9c375853d1a6220ac2cc4323816601dc58789fb150e256450a8aaa844f01dc5878226849b328412c8d8501b6002c3f7872b1b1a01dc58580b31dce3aa47338b0f161a39441d0862b0c620df46e189c102aa0ee458680c91d7a1bfc31a886b04fa370c5878f7308a23d341138d9907fa368447a80cf1d623b1442e89210941089e4fd872515aa0f540c5ca150b6103265878a8713f6240c4ac8a51112225bc45a802b06420e5c3e3863903160afc30285cd13de27744cf859881673b9c58580771d52399c6c28ca10fde363412c80db0e5635142cf85a11b86188c4e0865d06fa093423383b907661a741e88ebd0c6a02cc1d9824d08ce2c2c4108b8900ee2c3c42083230cfe166458382c50a8203243068b07150e27ec3928ad50f1a2b1c0b78307043a12e411b40c9960e12ac5828a69095a164a059cd990d7e0ff46d08b05196a23d43d6840b15f615345838d310c9a2c9c7588f730e1611346ac8d5b04421f940998227021602cc4f18b1d0192179a1e8c3b3049a119c585882107723aa465082591b0a036c3f78dc30c461cac4e0865d06fa3b9c03b8e67161e36346a282a31b320ff46d088f515f618dc35f8b05196a18343d6884713e2102c37d854d0e3a193c5838d310db217dc377844d13c62c9c7b987771d62282c332886b10ba09f428b83d08e171bfc435827d0cc619a4762885d0c3d1afe1d98467104212ac5c48a690176038c2c984a3095a0f84583882b0e7a220a327c64f0da21ac21d3c7ad043d0bbe6a28ca11b32370c6c2858508160bba0a7ce671ca6396c73883fd1b322c3c6c28b27074e053c37542a391022544151461f9e86187c22884a087a319a47a1861f08a21282151c97113c909366e18ee700ee3aa46c28ca10fde36347b9824d1b320ff46d088f5019e3ac41dc82a31d7a3b1442e86bf1dce0ee41268dc305463af42c683b3161601dc5878b0d1ee612143b28a9b0fca0f4418e8d2f095a164c4938d31011a097a35fcb05196a1eb42058d310d7d0f4675483fd1b0a32843f78d8d1b32368447a80cf1d623b1442e80771a8a14f437587130cc60f42151cb0b00ee2c3c58688b500562a1c4fd8ad303f62aac4a983210d961c8456f82a283f727ec0fd464d87fa36646c28ca10dd617dc2f2c7190bfe25ec07d84f889e319ac42381830bb21954379868f0d610f4612c8d8501b61fbc39589c102aa36346d088f5019e3ac476285f30c4619741be85e110d609f43348f430c9a143212fc82b0e7a17d453b83531396097c3858768849b2c2c03b8b0f10820c8c1a98b07134a179403b8b0b161e2c3445a884106a61d1c38783b3134a0c8c58385a10b3e121447e858d095a02ec243831d0eca179c0c285930152249c478846507a20f3c0b4824d0576270c288821b09e11796582860d0cd61a94217875b106a))))) (q (q (q (ReplayFast.packedGroup 6 0x1be41d640699d7a3b140854005800a27ec01c8b0b00da2c1442380f2800b01b45828069161e01b45828039161605bc423866b0c1a2c443788aa90db620a43d180051632251c4a4818280d3102c58340058a6e074402085f9116e0d0c17e84a3010601a412a824f0312029c0028303074a13442378471139a168a0b1c9ef0b5d041e015898c820b2c1c69785851315034e29e8cb7015f102c698406d815e2c1c585873d105601b42cc8a390ce60b0a057c06d13f602bc03680ff0072034c49e8b11161605bc057806d06a61cf43a587470e9214e42548a0516320b0c3e382fd09a6063c36d83030dbe1d4c02084a300d1034e057806d01a603fe5858b0f161a22d401c8b1106a61d1c3dc84a90a721d2c39e816f140a2c643e3872909a61b6c06185750ea5034e05d80391616121458880af00da0d4c39e874b0e8e1d24068c7b90a7205bc2548a0505862c6438a87c7031e0bf426986db01a21b7c0b18508815f01b44fd8b1101a6168405740d396162c4407f8b0d01a601b45038b0b140a1f1c01c8b0f01fe2c3445a82c3092a02f431f87b91e9a361465087ef1b1a36646d083fd1622370c47a8e511cb62734067853902de3ce44238cb7177e21240e28e6704b2036c395897f13be002c132865d0e863dcc6a28ebd05521a24242825d0e2a272c3c08ab71a6223cc29e864d0e2628b4496865f0a4e066c2ce848f1ed60a143ae84ee81ff01b425481c681831b243a9406d80da00e458580c101e72aec1a980ff01e61692060c06d01822c1c585873d06a503060608b11161e00e45858539093e01b40838b110a72127c1a183530e8e1d240824107961a22d45c483530e8e041655087b909ca256c39440c180720304585806d01eb03fc3aa835301e7252436540c18072030456984b681833af479c8b0f1e9a01b465082591b0a036c3f7872b001636344bf82650cba36646d083fd1ee62c4401c8b0b1cce351425b81fb159e01e45838d3102de14e429e8dc306a6167c2d088f50e961d1c3a489df0e861ee438a895b156e03cc01c8b0b162201e458383530e8e1d243dc87151b8634c405d84851ee60bf4068866b0cee32dc77380c081e72c3472880cf139a1c7c1548e5b0d121b2c3e3825d0c7e125402a86a9050a32dc32d864d0a4e1c4c0cd8a2d0dc503461a9874b160e14e40b785990db606e445b8041094612ec0348189015a0c0c1e183130d3d03067338d8519421fbc6c6825901b61cac4bf8d991b420ff447a89df0016099432e8b0f0e86351429e8ebd1e723d343268e5d164e1cdc34485e104ba21ac496865f0a4e066c2ce848f1ed61d147b08f6309923d0428f89f914c60ee442e87a901a101e6415873d0b5501b6585803900da2aec03c858d0fe606040f8407980da00e44368b0f150e02ec58584851576211c5df81c51622080c2d280ff0fe60f1439380ad14620d6c52a89491576080c05d8485141e286450d85c111561f1c0c685eb0a6e103c2eb8b07058a05bc4798079094615f4276406d9616071401c80bb03f60a1c25b80c1030207c42c08ad3038a02ec1438b11090a211c079849f058a20ac583816f0e52009c285847d09d6119420c806d10e903ce0bd8bbf108e07142eb81b711d9030605d848501823ce458781c5007207ec14387270fea3d345858ca104b2361406d87ef0e56002c6c6897f04ca19746cc8da107fa3dcc6e188f501ea0b144158b07076603cc44f40f59cce277c5df8847038a175c32481b71dce012c27786530ad62782079c3d9083903065878a871b862c3c7338d8519421fbc6c6825901b61cac4bf83fd1b3236845858847196e07543ab86f713be03f43968d450a9a1bac72e8e7113661cdc00582650cba1d0c302800301e603d441e8bbf109207147b98b110072121405d81fb050e12dc39388650f222c1c69881050f4e041c1c983b10182127c0c081f10b022ac455b872915262c7c27181cf138e15ec11581ab0f8226040cb40c19d663ce45878f4d042a3af434485e11d8a28b412e892d0cbe149c0cd859d091e3dac3a28f6301823d04519843910ba07d477342198b1e0a220fdc58f096d07c642381c5155616941e2848501761fcc18e80ad02f6164c0258add086d076e05d83e107a106ce392845907a9053e7a0850c821717cc43585cf11ae09fa068c44d12c902ce14c85b680ef2c3443e8a77149d00e65898039162100ee65085e5132d00e658580771d52399c5878d8519421fbc6c6825901b61cac0058d45016619dc06883271b3225fc1fe8da104ca19741be80391e9a114401d8ebd077218d46e188f515f61bfc0858b05196a18343d68847081606d42a687d516022c1c6988e53029e1b6475889e31d8a125c3bb827b03b6099c13e853112423dcc33c410b83e201dc58580b301a20ecc2338a2f0686042c72981b30a8227ec5878a870c920b140fd860d006a0b5c24882eb15de15fc518880f098207d20fdc077161602cc0688327007200ec1dc8ebd1d52361465087ef1b1a096406d872b12fe0ff46cc8da11b8623d457d86ff0016099432e837d0c6a042c6a28649105634c429e814f1d623b1413d827d1ca606cc2288f4d196e1934279866304f224847b984a083e3042c72981b3161602cc58786770e9222cc31389e88367399c19383fd1b0a32843f78d8d1b3236846e188f51cb639c403b80b301a2) (q (ReplayFast.packedGroup 6 0x3d3479c800504b63d847b1852114ca298c28f8aff146e1ea431b86eb089e39741c983b11d620d1418a8a870239096e5858f73177e351465080eb1a6214f4569857d1d52055c5888f4d04b2361406d87ef0e56370c4e08f39000a0c243918eb1068a2a1c448811d1ca2396c4dc864d0dd632dc6ad872d0cd6193c3b588d304b50f6e588857d076e2c1424383d18afa14e40b786970db6030626980c301810ede394869687633ce4505866510d621744968f41074f197c3a28624872713e40758d3102ae2c2c58883fd1b8600146c28d4519420d847348a87023a394410f8cb70cd6193c1d282bf0d6211fc32a877086c30ff430c879d06b732d472882e1890e0bba12dc2e10e51047656981c7060e119c254811d09ae09ac26582ef04b50d166cc83fd1b8600146c28e690eb217dc375806d00361c642438a3705de1e3a184cea91b0a1f6c320848d1ca2397473481c70dd62a1c170876b1ab505b61908243061219bc1c886db113d03ae585873d147205b40758673081d05b67548ca104b2361406d87ef1b86188c39589c1000a2c2c588815708162c1424382ef1ca218841be83fd1b1a20ac4268d991b4223d43ed873d144a3b9c51c8f73196e16142cf85a11e9a3ce46a282c302da0b0c72d8d991b0a3514650824f13721fd44b78397114a1bac38d83210ec617ba0b6ceb10e463d8426489f90a9a1bac0b6415796162c1c39e8a2502ae3af465082591b0a036c3f7872b1b8627043118d8d1a8a34bc29e8b070b0a2bf43168b0b105621343758e5d0f622b141dc86351b322c447b9840b196e2c1439e859f0b423d341fe8f39000a3b9c2278345194209646c280db0fde1cac4e08e5d0f62001429d83670cb10d1630e86ff1ec23d8c264886b0a4229944fc892d146e079c32f89b30a4e066c2ce848f0e8a3d04427821f1ca219641b34157960e2c2c39e8a3902ae03ac339840e82af2c2c0ab8b070e7a28e452d4157994209646c280db0fde1cac6e189c10c4636346a28d2f0a7a2c1c2c28afd0c5a2c2c415884d0dd639743d88ac51b322c447b9840b196e2c1439e859f0b423d341fe8f39000a3aa43208a251dce0d6c5858b070e7a3ce47a68d8519421fbc6c68d451a5e14f46e1858515fa3dcc415884d0dd6096406d872b1382188c3168e5d0f622b147548641144a3b9c1b08b0b160e20ac39e85f5116a19cc3ac81cd1d62212441e8723068a3d8c0ab8b070bea3d84489834514c61dd453c854e86c300145858b070e7a28947738d8519421fbc6c68d451a5e14f46e1858515fa096406d872b138220ac42686eb1cba3aa432086230c5a1ec45628a391e720b0c0b6435b9d7a18741dc85e10dfe3d847b184c9089e21ac2908a6513f224b451b81e70cbe26cc2938eb107b6066a0b6cad308162c142448f73161620ac39e8b110b3e16841a78f4d02da166432c88bd0eb22b6c75884610e460d947b08f630c02261402e813f07050c9e7a68f391d7a0ee431a844f0dfe21ac496865f1b8600146c28d45194218742938f611ec6066c28f8a630a4229942ce87a909f228dc24781e7097a1d120f0c57d160e14e4585867710820bf44f286db0952063c06087d903c10306583853902de2b9c2ba80c0824f0ee42be827b125a197c293819b0b3a123c7b58745118a3d04343812710b90c26190865704850c0e2a888e4829f396c37f8e7110d626cc4d1814e83d3119c135413d876e16e208ac13d03d2062201bc5f5161620ac4df8a39086a045401b4125960a01740a1812485fb2c2c42087e70cfa06843a382ea85df2b9c36481c71296160a09ecb05027a2212166c7cd005108566c28ca10f3a085400b81951072275a15ace5b049d0a663388a7c849f39a4738824e850b0a1430341f5866a12d458f401d9b0a0c544d9801d002e07d2142c0f909f108566c2879d003a005426182b5042906e66a281b884ff28343c9801d002a0ad447a414182822c72082cd45020901b6650806c821735146508b071a6214f408542539942094a133c0470821094e5828cb5074d053e31b885d089e053a127cd85194226cc06a80170eae13e44298784842b214c10f41f58f521baa0f8cca11141073e6668ccb10a61b9c30341c1948a2b142b2878a83731e7400e8015002e1ea415a8619199a332c42986e70c0d065e2c98570800b0014589410b932e1d9c01d40ff803a005c4f940d187fa370c47a4083803a005c3d4406d960a32d43d6875680af07144238b05090a02ec2c9897880730ff41234005961e2c2c002806d160e00e402b882b161a27342fa843b116a118a036c0391616001442080f500ae2c2c01c8005108203fc2ca4057800a01b456b80391616015c4208353096e1d24161406d8072001452c8b0f150e00e4585800500da0d740e0846280db2c2c0028083160a2c4401c8b0b000a01b2041c32b160d01b605d848515aa21041958353096e1d2c3a3874901a101a665b8a1f08aa333466588530dce125a002c005161a01b458283f300da2c14585810b1cce361465087ef1b1a096406d872b12fe0ff46cc8da100da2c143d68cb50eae1bdc4ef8005019e002c132865d161e1d0c01c8b0b161a1cdc4238f731622370c2fb87131d6601a407a849f0a72144c554829680d301c477389cd116a211c3358f4d05ae1c7c07a81871e7218fc262808300d1042e58386f08107) (ReplayFast.packedGroup 6 0x1f9406983af03f6049c29d82a50bee1bac4d9806d0a7a39c42c986e91a620eac1408078824f2c2c1d98b110a7205bc2cf85a11e9a3ce430e894f118a19140938b0b116a2c44205873d10560b7c58286590609049e01882c5057616641b2846105c5034e7288e5b1cd239c46cc8ca104b2361406d87ef0e56370c4e086230c5a1ec45628005003235143f281270a760a9437580d30569049e7b9852b1e720ee475e8635089e0ff46e18d850dfe1874435894f125a00541d389b31e82213c3ce85f700da121c0548582823b2c2c588815702de15f41d980410a72134c1f183dd113e2084162859881f70b1441581d681f315f4162882b077903ae20d81fa8183010456980c1095212da066c38f04cd030658881570a7201042be816f09a60f2c1f183dd113e0b1458588210b31010658881570a7205bc2cf85a1000a0d3c2be8ae701d63b9c225845d117e1b2409c80c1038e0c1c58a83130b06134406682bb008103067b98f4d1e7203041dc8ebd1d52328412c8d8501b61fbc3958dc31382188c5858b1102ae05bc2be8005003201a4316837d0c6a16842cf80eb1dce04746a281391a6214f40b686ff04ba112c34387e50dd6397418a8eb11d8a09ec496865f1ca236641fe83a70a4e049c7a0819b01f203ec13c859d09f2198c247821f1ed632dc4a781b5002a39a41b0404180820e341b5413996161cf4512411d961621cc585867705fa28140f040eb9622055c0b7857d000a030400c80691d52167c2d08ca104b2361406d87ef0e56370c4e08d45023a03ac3ed816d1ca20b840f840eb9ee62c2c58881571d520594758811d02de15f400280c1003201a46a28ca1027234c429e834504b2361406d87ef0e56370c4e08f4d0c4618b41be80eb1b322b9c1a783fd1e7218747b18a630f521bac72e8315064e071c65b8cb5094e0b5c06584be81d715f429c816f1ee603aa09cc11d1b323aa40b28eb1194209646c280db0fde1cac6e189c10c462c440ab816f0afa0014060801900d218b41be85390b3e16847a683fd1e72102c5828cb71ee6121c075861d05de132472889f91cb624da08ecb0b1622055c0b7857d000a030400c806907663aa465082591b0a036c3f7872b1b862704420832b023a2c2c65082591b0a036c3f7872b1b8627047a68b1102ae05bc29c8ea90afa0304002801900d2188c316837d1ee603ac1958d3102ca3ac41d98f391a8a18747b18a6514c614843d484f9146e26cc0ba818d1622063c4d28ae70a7232dc65a8297123e04e20c6c95d1cba0c54451880e82eb39a43ac8e7105ba0d6c72d40eb9e723d8426880eb0c39059679c80c107723af47548ca104b2361406d87ef0e56370c4e086231622055c0b7857d000a0064034862d06fa18d4227859f0b423d346a28ec510ba3d040b283b307723d345858f3910823dcc19583a7125a21ac08e86fe82cb05d45888f3908162c147b98487074e0bbc0b2892c82eb34c429e816d0dfe21ac4968f73074d05b62be8ea91b0a1f6c3208e511cba2c5409986ea82cb39441b1411d8fb639440e384670662208436d40eb860e28f2034c3fd1616370c6c28ca10fde36346a288f51b4236641958d310a7a01a457e866b0d4a15d43f240c196162c440ab8ae70afa3aa429c816f1e9a328412c8d8501b61fbc3958dc31382188c6c68d4501d634c429e80c1031a22d43a484a31cd20e540c7837d1b32368406883451d623dcc08e8ee708ba114c30a837500d62c141c1848710961b242c18165030a1fc439484d302ea203208ecca104b2361406d87ef0e56370c4e08ea91b1a36646d080d1091a0f4412d40c181d63aa40ab816d0182055c5858b111b0a32843f78d8d02da063c6cc8da101d634c46a2853d01a2370c002834512de0c841848a87060e119c08e826b108e0bbc58243099ca2396c4dc864d196e19ac1c040c19d620c2477383e1161619dc4df8393162215f41db8677108e2c1424380c0876f1ca434b439387b614d4456868486130edc5858b1102ae3dcc6c28ca10fde36340b6818f1b3236840758d311a8a14f40688ea91e9a096406d872b1b86270400283d11cd22a1c4b7832106121f6c3208e511cba047449a864c86133d345858b1102ae03ac698816d031e3dcc1db83d11cd225bc1908ad311222a1c30b8005075e3aa465082591b0a036c3f7872b1b8627043118d8d1b3236846a2853d01a218b41be83fd1e721c8c1848f6314c6147c27c87a912d61bac1c9848705de211c728870487c3281c54440c18afa14e40b786970f0203021e8cea9194209646c280db0fde1cac6e189c10c4636346cc8da11a8a14f4068862d06fa3ce4002848d0e460c247b18a6514c6147c29084f90f5228dc3758360876f3aa465082591b0a036c3f7872b1b862704311815716162c446c6816d031e36646d080eb1a62351429e80d10c5a0df4569857d0a7205bc7a6872909a20c1c72887db04b63ac41a2896f06422c6a184cea91e721c8c7b18a650a422bfc31b844f0761096e79c8f611ee61c8a0c7c84106a505b665080eb0afa3aa40ab8b0b162209646c280db0fde1cac6e189c10c4636343a38bbf064205b46cc8da101a218b41be825b1dce19dc1db83db13ce29fc0c783d084b7370c65082591b0a036c3f7872b13822c2c58881571a8a03ac698853d1b1a36646d080d106123dcc5df87471d52))) (q (ReplayFast.packedGroup 6 0x208413580e30b42167c212820905aa1a842c186bd0c1209041b9814300b6059c12282e5018a100c2dc803880a32c1c415840d05321c7c1cc403986ca1f2a001c003003e2c8c583840b0006007c5918b0b160e007c4158003160a01fc426400380062c42018c66b00e5000e5898e51194209646c2806d01b6007c02887ad00c232d4372872b0c56363403280311616043458387351a62247401c862102de19ac58681a50a7201540388ee700123d3479c8f731b86287c72d87b1158a030c375853b000639446c2801f194201443d68061196a1b946c6806500622c2c0868b070e6a34c448e8dc3143e396c12c80db0e5600e43d88f730a7205bc3358b0d034a015406186eb0a7626e45c4806d0c56188456280711dce3d3479c88910ac2027451a8a870e260bd47598603075a1c2204ecad3096d000e2be861d02de05d400183ad01f6081c04e410d80122c3438f89cd0bea20ac2f686a305660d7c21d82c3030e1b5c36a86c50e060afc1d2888710f2101c52785dd14e21d7a04ec6d3030500c60188b1280e7210c31440039ec23d8c5328a63074a2984489866b013a1a6c15c8003021a1dd2018c3b907662c2c7548e51194209646c2806d01b6007c02887ad00c232d4372872b0c5636347a68b0d1e723dcc6e189c10c420df40d3816f0e6a069429c859f171216840188051081500c66988201123a287c72d87db0c6e06342d0859f0a7206940b7866b0afa10bc35280fb0aea1ad401886af0d4e05942308ae300e60a6a0c6c6eb13723ac4505825d031a01445868065036906367738709076206340d88712821b20fc1fb810d0759069e0288b07081506664ab849c80c32c4403041838c06174a097c66b1056237c41b4061971202ec2428051003e2c2c335815b05aa2c34243819902de069429c8ae70dda164c474806105e217e409786d908de060c34d419980a22c1c2054183814e0b1444f40c380a219ac5898b0d00ca1c7c1ae8182810b150c26984d9018614540c4405196262c44582801f02b6014458380110dd90146582801f16162c342fa808510562a54032815b05aa1c7c0cc8051003e2c2c5868065010a1c7c2fa882b152a2c342b18a5b1152078c035873080a3121405d801103f2069c0db867313fe0b0c0fd8051050e05dc2ad41a7961617d44158a95081d066658685f510562a5438f84630ac622a40f1806b0e610216582801f010a2b9c0ad801114e9063626483650962040423083ec810b394465082591b0a01b406d8d2f047e1cac3158d8d161a2c1400f8b0b160e3dcc41585f50afa3aa47a68f39090a0ecc0428b070afa2c1400f8b0b00ca06340db86730cde056c008848715e229d42c1800105fe1b140c380a3077e139c4c2817109a902164bf82d50176056c008848706ae18840428a750b060df40aa82ff0baa0c3405181a70096016c0cc41a78afa253c0c48177050e104c1fd861d07d22ab47734199836e1a820c6cb0b160e21ba0bac5f90bea17c43e985c281ab0e9c0678472802f39a472880d31cb639c465b8d851942035400b88530bfd005e6c28ca1047e36346d08e51161a2c3c09f89b30bfe005c142411f962206bc08f414f891a053a09ccca1047e102c69840c59b0a34bc02983fd11e9030614a8a9c813b13bc4a7813914a5017e2d08b0f00be055a032c01f018a019458880c1161619ac04e82c50b3105b656988dc82cb0ecc2be83eb16120622062c0c1081502760ad857d02de120c0d28539161e156448d81d703a215d45338355018a1c5a032cb070182102a02fc15b099a15f4032805f14ce04f404e8449120e0cf20abcb0f069e12042ac8923102e10542098111051905063f286ea827f39a4308873901a9028e2be80a308560ecc1f44139939a11d434341278f3a1df4129411d89860e6c1578a9c81d73d847b184c9129e147409f814081a7361465b80d2807336144fb803881a7069c6c68da1053a23d2060c01f160a2c3c588815b090e021600885b880831224194401f9622010400f800508162c1c586833900f32c342a2816f060e15f423381c70bf601e426885a3007e160a040c67f06062c4203ccb0d038e17ec45f8582803f007c588406d81b6002a010c56d12962a5a00fc041000a2c1400f8b0d0a6e0cec266846700d2129c25f401f961601040028b05089611745868537067627a4243806905de160c58380210e7a0a0400f4069961a15f418388950ff602044de4059887e06640a240419626010402c849f16210166020800500b22c442a8806d08162c1c29c806880db23dc5824069961619ac4c1838080b301040028b0b1622154402c866b068e264c1c04059808200145888b0508122c145858ad3160e1cf44158a390b56166432c834b090e071433982c30b5a0c840c88571030901564e686450da20152020c04116162c440ab853902de00141a7857d15ce01a4773845d08ae19dc02c8697161619dc2be8b110a7205bc26983e3113e0b142cc4059803222fc3648059161619dc1f1889f058a166202cc4d309a212a42c180eb00b2062404280fb0b3101a65858b1102ae05bc1d98069038e119c295882101f21662034cca104b2361406d87ef0e56370c4e0862316162c440ab816f0afa0014060801900d218b41d98ae700820d3c7a683fd1a8a394472d87b1158a0474254852b094e16547b98d9901d6) (q (ReplayFast.packedGroup 6 0x2b1415480bb1dce2c2c58683b300323dcc06480b91cd239c400e868910d609f40c6884f02de00ec3ce80b3028103de0028b130ad2033c75e8ee71e9a394472d87b10d1221ac56282a904fa11447b9818d07de27ec16a86cd0b422c1c0d280bb090a0ecc2cf80f3096e07ec42389fd03b2165c552853903a502e65898abb13f602e44a485a481930ee472882a91cb6361475e8ea90fb61bfc435827d031a05bc1f780b302820c5205ccb1313f622d438f818701ea07ec0c887d100ad02b67288ca104b20484698823f0bfa002c419862b1b0a36344bf86211b3236841fe802b160e3b9c5868b05196a1eb42ff86f71cb61ec456282a91b8617dc4dc868910d609f405c8e5107fa366465081211a6208fc6c28d8d1b4232d458287ad0bfe1bdc72d802b04b220cc4bf87b1161a370c2fb89b90d1217f4005862b0c422b141548ee710d609f45858ebd1626211c0648b890aa204840158b07095a02b2064cf4d08a23dcc0c683ef01e902e60028713109e3dcc2288b231e9a0632056c31f0b1a120429280b90399017e059818880bb05dc056402b840e328412c81211a6208fc2fe800b1ca2370c125859f0b422c2c5838ee716262c346cc8833138218840158f4d08a227ec569819d06b23aa46c2837d07fa36346d088f51cb61f6c0588107029a03247b98e69090239c402e80bb00be019c0ab405f9a8a14f400e8eb1018621ac13e818d018a00ec3ce86eb15ea006c10a846102c90176728802b16162c4c569835907fa370c6cc8ca1024234c411f8d851b1a368447a8e5b161a041c7348e711ee609642fe800b049620cc4e08621033a3aa41be87db016211447a6859f160e3b9c65a891d0c9a007475880c310d609f402f816f031a35140598127018900ee2be816f018202cc1cf84c30a360472015cb0b03c200ac2b4805d000900ae7288b0b03c20ff46e18d9919420484698823f1b0a36346d088f51cb6096441989c10f6217f4005824b0c422b1448e8b07196a193429d8b050cd6211c07b8b89161a2c4c0158b0f0aa2120418f802d088218dc0fb806b0df61b4401d813f1cd21eb47738675092e181c3ce8eb3018605e44358d4504fa199c42e819d1d523dcc29186690c3d017618f858d118202ec242859f0b422e241d9842315ee01742128429070e0e740888b1d05a20a7a10acd591ab62bd400d82210f521e8458e83110b12108a0abc5a102ad02ae5878d31160e14f40d68d4510a60dcc2ac806701560b545514209895a121c348420785462c4a0fcc3c70b6507865898abd1556268447c4107962627ec5698051150e041c098872115be2aaa0e6c34b0ede0612015c02b09e105e60b7817901662b820cecb1315a627ec55d893d127d04865858b13161a17d44158a770e7a07842428121040e2c3c1d98b89031e067451c825f01e2023405d882108be073444180e101c6263c0fc4207869e048475e81e1090a2c2c39e8b0d14ee17d47738b131ca2328412c83b90766370c2058cb7031e366405d89011e9a11443b98f73040e06dc56d87c713620bc404683e51a8a1fbc73489410fd2077c6c289c107fa3634310890f1b4223d472d82b503821a2431a886b04fa06341f7846d0791081e585882b0b3107e641e884913f62c345438771131a159c438888d06e224642214121961a2c2c58981f916161cf4589818f14722c340f0834f090a081c0db867305e2097c34680f10056225c0f4812115a615e450a8806840f2c2c415859883f32c3c015825e83d302ec1a78485063e15442c6802d1182108a0f1c34f0f1215643c18a6d147d07862058b04807320ac58685f5036e19bc33982f10071074613c818c839f2c3453b887109bd071e5ec85a6837b0eec1a6419d93a60672039c0730326130a0d3c86b07de069a0d8c84f035f21ac0d3c27d031b248425040839ca22c346508a0d039e096411f85fd067e14fc4e087db141a020c5454175867e368208fce71023d050e1e783cd09b504be57a801b1111047e5068786821b3af41dc81bc81fb26941a940fb99421fbc4af899d199a332c42986e7092d03e66d088ce816b0be45834093960a02d4049802905b503163328af881870ee450540b1877218da056c16911a902762fc855c81370ff437b40799b860852039c48b01fa181c36080b10856202420f40718f321c4439e899a80d32c143d68cb519423634372850080cb34c419f8d8508a900e65868b0714ee0cbc17688710b75007e5898b11003e000c01c834300f1007e00f8b070815007e5888065160a007c25284a7002229d2032cb11000600e41a1853708ce01a201ccb1100e200e400f800300ca05bc585866b034a03e42cc40718006071c032cb070072102a030c30703d1015638f812e80732c4400f8b05000600e40d186ec80732c4400f80030072127c5858b07160a01541a185370aa612cc51c882b00fe175c339846280ab2c1c24f83430a6e154c259882b0afa0c1c233860909b609ac08f83bb0d6e0f9c04d84eb048208d43e7405192a616b201cc01f00062c1c0328b0b1ee63d34028882b0bea2c142428dc300722a5438f86c505aa056c2eb81b70ce6118c1618a5b01762bc44c381fb03f22184056870d050d00e665082591b0a036c697823f0e5627043118b05090a3b9c00183430a6e2c1c4158cb7003e3ce42be830708ce29a41d987bf162a) (ReplayFast.packedGroup 6 0x3260fd83c8812b03245898ad3161e224429c8a87116a127c47c866f058615bc39080950a5d03265898b0f116a25bc2b78a05105d02564718a4a8077006c5878ca100ae1fbc6a28b0b161a22d400480031e723b9c58385850de2024c025832b1d522c3458783a11cce394465082590bfa002c65b8b071a5e14f42af853f0c5618c41be8ebd077218d42278f731b322b340aa86ff10d600ec1dc8ebd0666053c6e1879480773d3430e892d00760352025c8b502c6012a040c485104e02ec2c680811082251442080fd0a72127c1d985250af6179c49384e1028502062c680bb0b42121429c849f151a0ecc1da88f10bce10945c4859f158623e456d81db079e0f3416882aa80af2c2c586801b161e22d45898009000601bc0b1804b00ae069429c85c480af25bc2b78a05105d012e5898827160e17d439e82d90ade0c8450282c30e2a1f1c31e8ab91566207434c89c903e900ee6978b0719423d847b1851f14ca298c27c87b3012900c6004800316162c143358827108e176200dc009161a2c2c001801b0062200405b818e8063328412c800900062c2c00d804b1626122402b8539010201bc3f785fd0016351442080fd104e25141a78f391dce39447548031099a0ecc6e1868106a623e42d0859f1ee632dc23d824b1a621d1c3a4866f0a7a2ba407d853f138218841be80ad1e9a0cb456a87250586090c734814b025a243c11e8807010615ec30e84a71ec20d9428f85210c020b4401d8188816f1d1c37040ad8aa2264a040c84116260d4c3a3874915d228143d5405786562c1a025c01b161600240018827160a19ac42185d8806319ac421886280372c2c0048003161a006c01888011626012c589893d1491012e05d8b290dc2281c0c8874703f60d4c3e8805680632c2c0048003003600c40408f4d0912370c7548d991e723b9c7288ca104b223e456181b7196e16842cf8f7300962c4c5858009000623e4339866f05862aac2b787e30261012e03783b31a8a1fbc23d87e903be2704310837d0096328412c84891b8601bc3f781df1a8a1fa44e0862106fa00645618cb711f206dc0408f4d0a723ce42c28681015a07143ed85710f2a15346668115010e05ac17b84a70279012e698853d01f6368446787db0c3a0d9430082d10096253a049cb1305b21b82040c539069e12244138551093e0d2c4c98a8d144627541a981c511ca1dbc0d486c90506258417983df012500ee05482cc8063006c6e18ea9161600240018f391ca2328412c8b071a5e215c2c2883303be2704310837d1ee600c47a680811a8a14f43ca87db015a2c1c585800900062c4c16c873d007502b61d980bb08163b9c3fb86810c3a06dc0e28f611ec613242d0859f009610dc23d851d07122612040cb13160e0b6439e806f00772c4c3ff8a390ea100c658580090006006c583873d11ee00ae58987ff14720b643a8401b961600240018827160a19ac42385d880132c4c01d808115aa27ec0048b0f0e4a062c1ea40098242002405b8485162600ec0408ad513f62c2c583834f10821c9407e818b06f6227429c80630b0614b2004cb13007600ac585803b160a210c3358b1301022b544fd8b0d00b2006c587803100121c94306879f03660f5405681c280572b541ac401b9ca2328412c81211a6208fc2fe800b196a2c143d6833f0a7e18ac585803b10862474589808115aa27ec2288f4d07660ee40158ebd160e3b9c58684811b86270403286211cb61ec40e086351ee6006c0598d4512ba14ec4dc86ff035e03cc1f7401b93f62bd400d82d302a60c444048a510f5102ce3928b1315aa27ec0c7818b0efe291a040c121010200ac58380b70b3e12141d988fd0b1a12b405d85a1063a082454b8765100a164c3648023031211940bd816905260b44080821b0a22171a040cb05161600ec040866b1086209c2ec408182422c1c0598121161600ec0408b0681672c8c0024081960a19ac1a7808080b32ad4539873a80770ecc1dc80b316262c34585802b007601bc02c8b0f1ee6399c7288ca104b20484698823f0bfa002c419862b074218c445a8d450a7a3af45838ee71b8627044878a450c6a032424383b3017612142c684ad063a1f0446086c901520de2064cf4d08a227ec1e380b91cb6033c344886b04fa06341f789cd0c8e1ee443b874f085a163c40240b9950e370c4138d99119e1e546d08d5b0e5a1c6407d8cb704c209243b587ba81672c2c01d8827160a19ac42385d8815b17c43d2818280b339446508259024234c411f85fd001620cc3158b0b1b862704310803b005601bc05688f7078e2c4c2288f4d00320ecc1dc8481069e351429e8abd1b323af45838ee7161a167c2d0835914f61c5447c8ac315d22b245678813036e19bc3398cb7128e10a409982f11d521e54174837d0fb6396c31a8f73012e0c5402c8528815b2c2c01d8827160a19ac42385d8807739446508259024234c411f85fd001620cc3158d9900562c2c6c283fd1b1a25fc6d08621015a370c47a80f7005604846988b07015a23dc2d0859f007602b42cf85a116260484583802b13f60d3c24280b3090e0b5436683b30ab2069447b8485150e108405481fd02fa16e2059c89b0416044406f8809031500ee6508d450a7a11447a6823f04b220cc6c28d8d12fe0ff46cc8da11b8623d47288e5b0f6217f4005862b0c42)))) (q (q (ReplayFast.packedGroup 6 0x14f44cb8d5b0e5a1c643f283530ed6064c3dd4067996e1d5c0858ccd199607542fa882b14ee1b9c038833704bd00e6585801f00122c4400380bb000608a41a784850766156403382d50072069402682110b260c5c3e8815304e21abc560404d834a00245858019000608a45b8866b108e102c2ec86db0a72133454786b50b2229aa01ccb0d160e00e42fa882b0e7a0fd43bc85e2800f2c4c5858b050cd600241d98057003e000c00388cd0c8607941b482770099001e00483b91d7a3aa458683a1000e399c7288ca104b2361403680db160a1eb465a80050dca1cac315863106fa18d46c6801f00ae11447a68ee71b3225fc1fe8da102aa370c47a86ff019e0fbc7b981ae800f2c4c65082591b0a01b47288b0b0012007c02b8b0d1b86092c582866b0f5a32d41dc8ea908a23d347738ebd01b6102c7b98b071a6201a448e80530a7e2bb44e08e5b0fb618843d88ac50bc21bfc039864d000d01ce46688fb0c85015e588800900ae12145858003076623f403980050aa601fc05d832b0bce2c1c21382d504e60c7410684a280e7002447b805780ae2c1c0398057160e2c145858aa91712154447240739646001202bcb0b160a19ac415843c809b09d420b4009803e1cfc004403b9b0a26cc07f813e80132c4c004801f05450026586801f161600240838b0e80132c447b98ca104b236140368e511b86092c06d8741138218846cc8b0d1616007c58980591dce00ec02b89fb033a2b4c754837d00e63d3403c8e69121e01342028aab00a234c455786cb047e0d4c6c68847109220f46d08cb7002e194413f80ab0c9a3ac4058879d0186002203cc107161901ce02b8003045208ac58886910aa2073202bcb0b003e2c34583804d962627ec202825e80772c145898b0b108e007c4fd8ad306a6101402886ca806f2c4c0e385ac80130314004400380062c42004c451035d001e4dc81a680072c2c0048677000e000c47c40278c9a1e72003cb0b0012001c33b88f8802b0c8c589400780122c2c58980070cee27ec17e4007800e32dc65082591b0a01b406d8057006e2c2c004867716262c344df8e511b321d043158dc31382188401d8e51194209646c2806d01b61d04315803700ae370c4e086211b32001c65b8b131616002458680271cd201347a6845113f63dcc39f80e50c923af400c8ea9058a20ac1dc83b306fa124469880ab0c6a005c069864d00361e740dc801500e60b540ec403b961e399c00283a1114e00bc48782d5148a05447b986cd1a62121405d856901a63d3406782a908a20394754859f07720ecc00d87130c9a06b41b9803b0b122662035c79d0035013602b81e9004f2c2c0048677161a2c4c02b848b006e001c4df88a7005e22d40a888f713f62a1c32482c50922009c2c78a7b042e1462013c0bb0766121c3e887610d9202a440d8026800f00245858007162619dc4fd82fc800f2c345858009162600dc02b81b51cd239441fe8dc31b323614650840b1a6208fc6c68da111ea396c7388b0f04b201b406d87410c562704310890f03820d3c02c859f000e121c2cf81b5161e0d3c33b848b108e18bc47b85a10aa212b44f388eb115a2a7c55486db0c92163437986550d1e1b3c035837f0b6a0c640888593030a224c14785c909ea072446140079e9a11444fd8f7302da0aa405d801907720ecc00383b3003202ec58989fb090e102c423867712ae00c455486db0c9215fc40287d10922013421484250152061440184990b42030423c4007953e03c445689550ff21d8c53f81e50f5227b404a87e1059e35142c7858b08da14f42d48ea9003a1bac557801b000e1e7202bcb0b00122c1402b8b0d162619dc1ba80bf162603b403c40bf8d1a0bf2016c58d0aa20c7c016876080f327ec2824057961a2c2c0048b0506ea2c4c02b8abd0aae0bac52f405796162c340048f7300ae22b4589895514021d8c228873f194209646c280db1b320ff409d806912fe073c6988da101a2394458280f101962c3c036862b0c4239a448781c10552396c0778a7f06d21fe40f2887108b63af442383750f5a32d433b859f07720ecc0978153085602047a680951a8a1f1403c89b91d66006c3448ec5021a3aa413e818d1576044c13c86071b8609ba00dceb31d7a1f6c37f801a812b0da458785a108ee248c08881ed03d61ae2040cb0f160a16342a887c904d200b405e89330426166a02bc009160a2a7c5868b0b001200dc39f8ca104b2361406d8d9907fa04ec034897f160a2c4c3788d31123a36840688e5100da18ac3108e5b0f622b141548677108e1b6c22d8ebd196a255c0cc8e691ce2015c7a684510e2a03947b985811d522a6424883b90fb6130c37f89b31d623b14086827d031a09e4331879d1b86193202bcb0f0902154418f802d0922222201bcb0d1616002433b8b07098e20ac53b80710e7a00da01dc4850b42214c1b9814511120624102854b0a6602fa018c0ed01ce2bba00dca2d0cc6199413e81d08013015c5868b0b0012000c00d8031007602545898b0f116a020447c866f065a279202bcb0d00362c3c1d08e671ca2328412c80570fde17f40058d450fd218ac3188b0b0012000c018803b012a02047a68b130176121445a8f391dce0ecc6e18ac311f227040db866f1042243c23d82c308d229140648ea902aa16847b9861d06ca18041688a41129d) (q (ReplayFast.packedGroup 6 0x8e0a381710c02141a00ec0171dce002479c8ea9000e39446508259076612045858dc3104e01bc6a287ef0bfa002c1258f730b42167c2cc8ac3036e20845828cb708c223dc05d8f4d003a001c58580031586209c2cc81b7099a1a040e2857109450076698853d00362c1c07d853f138218841be801d160a23dc7a680bb196e3aa40018e5104ee09b40918a9b11de00a44a7890f0106187200ec61d1b3203e43ed401b960a0d9430082d101d604a200bc00712c50026004800712c50026003834f00062c341198239016a167c5858827078e07842d08359158616641d9894115d2163c58281b7020600044388481102602ec178847b04561b2425186f5085204ac054857101120b4c23c8b1d0436075a003cb130012001c00f80e480132c2c0048841002e2c3c58688b5003e001c02c8677114e00144df883506a61d1c3bf876d05d626bc4ec8b0d006e0c941d48a6f0bbe110c5048a110b4900260038b0d002e2c3c4538b0b001219dc4df8003003e007424283b91d7a3aa41d08e671ca2328412c8d8500da036c0a88d31047e1cac315863106fa18d46c68005160e1cd47b988b50766366403f897f16e20ff405d82d51b423d346e181b511ea11445438cb7019e00b400d858f13fa1c4c14486eb02ee07ac15b81ac803b19dc58688a7137e2c1442383f90c1a27ac06581990faa043c4aa8226802f001c00f801712861d5200bc0331cd239446e183fd1b0a328458580070cee000c2cc882b1a6208fc6c68039003e27ec17e8d991b4223d472d8e71161a2c44114822b06aa3dcc004801d017611447a683b91d7a3aa412c806d0496036c39589c10c420df431a8b07104601641d98019002e163c5678ac90fa2106c32886c90b26128c3f289b300c6008c00d81890f3a1bac29e8d450ab20b5403d805c802f370c1fe8d8519422c2c00386770b3220ac698823f1b1a00e400f89fb05fa36646d088f5161a3dcc2288f4d00120ee475e8ea904b201b4728824b01b61cac4e0862106fa18d45838823006639a402c8b11003a0b1c01b8aaf12aa255c4d38a9f121a32dc00b86510156009c00d403980122c4447b801c8067001c5858677161a007c588801d137e002400188a702a20ecc5838599104623dc54389d101762c3445a88a700b22c444df822b045200b42c78acf15921ba43e8830b06ee1b242c984a3013a1722016c9fb058e00dc10b82ea803b394465082591b0a01b406d800716162c143788b0700d214fc315801f001234c448e8cb50f5a370c4e08621161a06d4734890f00ca396c5628ebd1d521f6c2f08e710cda0dd44b982eb069e12042cc88231ee6211c36d8aa900b20ee401b858f003a0ecc582866d161a26fc18f8551005a1f24040838504d205a4363887b125e26a4131401d9e9a114400a8acf1592193400e865100d5001e0038b12802332845828cb50f5a17fa003c01f16162c440088abb13f6001c5878009000608a401980bb01e6080c0e288470fa2065c2514033803e2c2c588801113f62c1442380f2802300241d98007161e007c4fd80030066004456a82770dd2062c40440118012001c5878ca104b236140368e511b86092c1dc8ea91cd2007c02b84511e9a3b9c75e80db1b321d041fe89c10c42243c1be8635002235143f78d8d1b4223d413f8e5b0dfe39c47b981af07de04fc1278105196e00ec057853c8023001c5878003045200cc44d831709460044205804d160d00ce65082591b0a01b472880071b86092c7548e6901b62c1465a87ad081634c4034891d00a614fc57689c11cb61f6c310890f158a00241dc8ebd0dfe17840038e691ce236146508f73160e2c2c6e1801f00ae11447a68ee71ca22c340d783ef003a02cc1fe81f2800f2c4c00f800714b2007c0038077160e2c2c01c80050e6a2c341d08e51194209646c2806d01b634c411f872b0c56399c3188057150e22d44fd8d8d1e9a3b9c0048d9912fe36844878a45006603cc3aa88470f061ee465b866101d228aa01cc0090006007c585800700ce2c1405d822916220d3c24089fb15760ecc01c406793f6211c079403994f603243e882f280673944733890f08a236641fe89971b8623d42fb8f731cb6033c15487130d1206c2003cb130006002400f8057000e12141d980bb006623340f28277082d00ce5868b0b003e3dcc02b8a87000e002405d83b91d7a3aa41d080391cce328412c8d8500da39440018dc3049618c41be8635000a11447a68ee701b636643a0806716e20ff416a89c11176055437f81af07de033c47a8da11b1a08fc09c8d31196e20ac01980710aaa13e40bb82191311019e00483b91d7a3aa458683a10072399c7288ca104b2361403680db000a1c04395862b0c620df431a8d8d003e015c2288f4d1dce36644bf83fd1b4205546e188f50dfe033c1f78f73035d00e602b801f0012001c24283b3000600e405d88cd03ca09dc20b4039994209646c2806d1ca22c2c004801f00ae2c346e1824b07723aa42288f4d1dce3af406d8d990e820ff44e0862106fa18d47b980390fde36346d088f51cb61f6c37f81af07de0c542fb8067194200e46c28d9907fa2c2c004801f00ae370c72887ef1b1a368447a8e5b1d7a3b9c7b983b91d520964036824b01b61d044e0862106fa18d42288f4d0fb61bfc0d783ef062a17dc6a28a87003227ec423840b1a62) (ReplayFast.packedGroup 6 0x2c1c0d18b110d7602ec242802b161601bc00f8b1307662b544fd834314b216c42c08467090e008c1718a9700ba014c52a87eb07a901460158b0b160a19ac421805110561762028c05100562c2c5828843162619ac023806f003e0ecc56a89fb00a72c440018b070a821aec2338ac70db6124c011405180562c2c589804700de007c56a89fb096d00ae0348b0b008e01440308b11090e000c1a18a6901c60ecc23382e3105600ac2668a668057121c05d848505aa000c23383b316220d0c29b83070afa1c1c53385830446028c4348341014e0fec3508699050e05dc0b2809100b600ac45c86b30d5a0b2a028c047161601bc00f806105aa2c4c00180bb157601c458883430766119c1718069086a20ac53480e3090e121429b83070afa299c2c188690682067c0298003162214dc589811700a2278c048405380a6016c4de809080d3011c5888b07034a000c2a086bb0b3e168402a80031616011c0378b110d76018458980bb05aa0ecc00f89fb157601c4169880503f50186582840b0006011c58885a1160e1aec2a081a50b3e0154585804700de2c4c582801f108e03d202acb0708ce0c1c2be816f02ca088c100879b00b9014e585882b16261c7c2fa8a950f8e103a028c0551615011e0348b1100062c4c585805110820d0c1d9846705c60fd458385410e4a2b544fd8053090a02ec03180050cfe1b6c47b88cd07aa079447f85db083e011c0304053962627ec588800316160144420834300a60ecc23382e307ea2c1c2a0872515aa2a1c582860f0c1a1d2c02b878c80d3018c00f4061843a0b4a02bc047160e119c1d986a5158e0874011405396262b540298a07096d014e5858b1300a61edc524801e80a725244a383d280a30144031801f16262aec4fd800308ce0ecc2be8307162214dc1a18063000a120426685a10b3e014c5858b13108e03d2029cb0505e601d40b382290ba216fc1d1836f04a20f640a9405180060184588834307662c2c23382e30afa0c1c29b8063000a133402880bb05e6059c11484a709ba014c583882b0e7a102c03588830d42021c092816480a30ee475e8ea91b8632843f7825903be351402887bd13820ff46cc80631b0a1bf447a862d105a000c0028565060e028c2338a2f0fca01847738b11160a32d40f887ad08161bac5838d3100ae01a45068991002e3b14086885d04fa00ea029cb11094e13340018467060e0d0c06686c902c208da01dc0531e9a1544256803a80eb2c2c589800301762c441a188b50b4a1ee40fd81910fa212fa039cb130b1e16345438989160a27ac336860d021e19ec40c871b095d019e183858304750166762885d00a7248432f805300b2066a031cb1100062c2c4b18ac3104e2c142cc8343036e29a202cc59d00b2018c0338732808f2c1c023822503a5019e2288f3880a3019c0e5404d9d7a0ee4026856500a101c60bb828714f501b618d8806805700ac001404d9cce2c3c026805114861ce2035c00308ce0ce44344069845a0b7472e81e6804305640bf802080cf096438087ee80c73db452640599ed6293202bce5d0f61014e7b9852680a3291431a404d8c6618d2025c33f0a7d011630c844c80770d440e6403986020c3a019c051162500ae46588c70d3100a65898aaf159616a2013c6c9001b121c0064023945e203a010c2ad136a26ba00ec2fb0379006e37287ee801724041e1848b01760082004c31f09022422003c4930311000e5888009161e2a1c5858b0d116a000c0038827162607e4569804b1502166433782c30ade2c5c2874003800e2c2c0378003160e00245878b0d16220e847338e51194209643f785fd001616146a28d2f0a7a267429f862b0c6202d479c873d116a3af441383b9076616842cf8659031e2e246e18a2312c61fdc56682e30f2a3dcc5828ee7121e111423080bb148a006c0498ea9029d000e5858b13000e01bc0018ac3160a02ec4b18485161a002458788b5104e166433782c3036e2c442cf85a10742399c65082590fde17f40058e511b86092c3188ee71a8a3af41dc83b308f6208400e80071616209c2cc8b11076620845618b05017612140db8b8911fa179c21383cf079a14e424f8149031222640e28353132613ec126401d9e9a032400e8ea90fd20df44e0863502aa006c01180091d52370c65087ef1a8a1fa44e08155161a2c3c1d08e6704b217f40058e51049618c41be8f4d161622d45898007104e166433782c312c63b9c1e38f73030e025c04680cf1a6214f405c40239e723dcc30e401d84ee28c40f74009801200740038b13127a292200ec00716162c34004880100062c4c47c8ac3036e19bc58280bb016e0b0c1a981fb038a1f442b884a28013002458840179d7a0ee437f400996263aa40038e51161a328412c80091e72005c773801d1616370c41385a10b3e166456181b70cde19cc5828cb70912009c0038b0b003a0d3c056802b1616000c1a78009015a0d4c0e28b130696127c2a8800715862c1424488270b3219cc33781b70b3e168400e80170a7223943b780750d920a0c022847b00522b4c161856f0f2e008c098402b80562c1a013cf4d15a60b0c202856f117a3dcc55589e50d960e5c16c813108f62ae45598d9906a6192c73480ab160e0d243eb884903c603ec41981df1b5e19446d089c10c6223d41dc80bb121e0df472d801b023d))) (q (ReplayFast.packedGroup 6 0x150425685930072007417d800506da1aec003400b802a0024005884106a6007c15e80330f5e1b2a005c0031622009c587801d006a2c141d984670686005400f8009057a00f401a8b051622000c01381bf03ba002c23285a108ce0ecc1a18b0f09122b6c00e8551002a002400784ad030208a4583828f007620ac39e84e90b0e16d41c2802f071601042cf8883002e15241488581006d00f617988dc807700d458284ff0a0500de0af85c701160952017c035160a046c08c8af2804f00240138891002a007c01e8aaa804f000c01a8b05161e12245888343002a007c00482bd005e00ec01f8037117a2aac01380e109460bec2c18a1500d900fe585801100062c3c588802f002a007c00482bd0066119c01a8b0509120d0c01b88bd004a009c56d86cb01c21e0401d800308ce2c441a1800b060e05bc066803f07da031c12b403f9622019c001403b806a2c14588803b000500be5858015160e20ac017859900121f1c012403d802a007c00482bd142a201a01dc1ab129500d65858847002a007c00482bd06a6009401986ca801b00340db88f8801b00345618b04801b002c58889db00022c1c3fb8b0716161cf44128b05162206dc005800d13b500c62de85e91442172a010c15d02e60082009c013151100960128404805f1dcc589402d809e2c4a015c4cf1625009e4928b12804b2814589401f93f62c4a00dcab51625004e5038b12802300240ce8014801b19dc585400196160004012871480032c4c00d802701b2003408489ad078a02f44a18955129a1b2c23584850b42167c0d0801f0b3207144208437026e04d4012809f00020a840088012804f2c1400f8b12801b00345828b13003e006c0068b05004e00ac2d2802d0b02242a016c6830b4a1f7c2cc402b97b62c4a013c8470d062c4c2d385ad0b02281c502867d0b32061c01383910fba05bc16440118b12080c53d87b508f212a428a8446801b02ec01284850036036458982c10002003423583b30b3e02942d08043005625544a68957135a007c365809f0b3228ec23281c51082028421b8011031204d40b480130b12080c53d857d0f6a12a4042402b804a1c52009c0d9058211ac0528043090a16841d980990d9202ec4bb8805094610a401e8479105601f2006cb1312861c52000c3c10026000400d80990176121406c8b1315ce29ec38a894d12ae269c4d6801f0a4a003436581e5011e2c3c30d8049150e295a013c695153d009600d858112c6242a011c16f10b1007e423867d13e9005e00b8b128037002400a873e803325345894017929a2042002c00b0009005600f800b802a000c00b800b16220d0c0db8a68802f0054582866b1615005658588270b31002e0058b0b002e2c3c0048b1100062c4c01783430896115c00a40179616209c00180170b3206dc1b340178ffa2c2a00acb0d0fda253418385370d2e24e424d4011817604da006c7e1062e035a005cb13128608c2004cb0b0012002c415864880170024585873d1056002c0018b0f06ce1962004cb0700c605bc0058b0f1622133400480030676119c2438019004e03343648229094e058402f4009960a102c006800912c6007a004c00d160e2c4400481a500162c3c2ac8003067629742a0859f0b420154488400d9622002c58780090ab2000c19d8a5d160e0d9c1738b0b0b421194037857d007e00340ad82a6801b000c183857d08ce2c1c588859f034a002c5878559067629740ff84110d560fc411782b08013000c0058b0f09022c14006885116262b546a287ad196a328412c801b0bfa34c4025891d16222c1c2a08aa7067615947348b0b1b862b0c33589c11b0a007c03280150cfe03d44b983d704ca0e544fd89df009a3aa402b82eb1ab63b9c4f082dd001226547a68022801b2c1c0068d991a6236140088cb519422c143d681750136000c12c801b0bfa012c55383fd048e099400583951cd2277c026891d1b8619345878565132a219c00b83b91a8a3af458883b308ce0064015800d004a2c4c00f89fb0ae500ae75489911d8a043413e857d060e09ac1f587e5008a198c13c803a804b002c73483fd160a1eb465a8ca104b2006c2fe8d31009636640ba8247001a2c1c6c280110136277c00f8aa704ca0e5448e800316222c3c19d856516263b9c24089e1009a2c2c6e188470c9a26540048f4d00463aa407a400980162c3c5888003095607dc25680250011008e1dc8ebd10ce005c435827d13220162006cb051585002e589802b0016258c00f801512ae25544f2400b9616002c415802b0c91002e0068b0700162c440d280030d7615042d0859f00a900360158963003e0392005cb07006a002c0158963003e0392005c00308ce2c44589802b12c60014583800b16162c0c5438541003e27ec33b8599058a00342488229004e000417d87d10b1e083c018802d13561b2c30588b5008d00365858b13005619dc2cc84870766000c5888963000a2c1c005848116062a1c2a0801f004622d4016858f0fa21d8436484990019008e001846707662c4c0158963000a1204588833b0a82007c4fd84330aee1f0c011404787fe06ea013c4871622009c0014035950e2c4c0158963000a007c4fd8b0b0cee2c4458281b513d600d4423860d0cf6043c0398019086624cc232819501ba2bac145402b80562c2c023882b1099011e001804700a2) (q (ReplayFast.packedGroup 2 0x2c2c5888001160e1cf451240039616002c00a801f00120af4588803302c6000c00c80010cee005c009802d125600a4583801b00560084415873d143a0cd401840038012009401a8b05090a2c440018343076600d4582801108ce005400f8009057a1e5c0198487004e2b6c22f8599081e038c1628b0710fe) (ReplayFast.packedGroup 1 0x40068003000e2c444ed8b05000a2c1c20540079616001c39e800d000a2c1a003c003161603645828847139d001601180028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004800000000000048000200000000804002008a0000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004800000000000048000200000000804002008a0000004a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004800000000000048000200000000804002008a0000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 85, 87, 91, 101, 114, 123, 157, 175, 178, 231, 234, 250] 0x40004800000000000048000200000000804002008a0000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j7.mp hpred)
