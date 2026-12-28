import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14f8ee)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1d61bc3686b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x13623445883) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1d439855) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x87)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15687c)) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac2782f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4c821) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b8d3)) (.fork (leaf 0x12223c46889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2c45782f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x17627c4d88b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1606b9296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1528f4)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17e27c4781f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2744680d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de344678c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x11d80a))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722a452889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b22644a889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x63e)) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1cc29833) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1c629c51883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c66851)) (.fork (leaf 0x20220438841) (leaf 0xcd593242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422744a88d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x720dc1a833)) (.fork (leaf 0x1822fc5b89f) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(finish h)⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x173ee02a0)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ec35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14227c4b88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744688b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e1b1) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x103175) (leaf 0xb956b236))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1a232462889)) (.fork (leaf 0x108a0f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1c22844e891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1a228448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f47d8f5)) (.fork (leaf 0x17e2e45b837) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b86f) (leaf 0x120890))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c6789f)) (.fork (leaf 0x13a26c4a88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x15a29416825)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1548f8)) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11e88c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xda1341680d)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023e470881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344668c9)) (.fork (leaf 0x10ea1b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e6394718c3)) (.fork (leaf 0x17a2744a88d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x150870)) (leaf 0x1a631461883)) (.fork (leaf 0x1d61bc35863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11b806))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x5a034)) (.fork (leaf 0x1822e45b839) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15787e)) (leaf 0x19231c62889)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1822844e899) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be3646b897)) (.fork (leaf 0x14224446889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021f43a86d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2fc578a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1538f6)) (leaf 0x1ca354648c5)) (.fork (leaf 0x10216d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de3a473867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e2444788b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be3446788f)) (.fork (leaf 0x1021e43b875) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22e454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x15222414809)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c234467891)) (.fork (leaf 0x18622c41803) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc56891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422744681d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20230440841)) (.fork (leaf 0x17e2ec5b83f) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x176ee65ca)) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba354698c5)) (.fork (leaf 0x19a2744888d) (leaf 0x12581a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39837) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1622a453889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644b889) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2b9)) (leaf 0x1d234464889)) (.fork (leaf 0xea1cc31833) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14e29451883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13625449883) (leaf 0x128820))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2cc53897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a26c4681d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x620bc1682b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1646c1580)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(prev h 56 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1558fa)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f89d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19e27c4780f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2d452895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738af)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13a2540e815)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6584b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0x15226444809) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e22c457891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2dc5783f) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16fed829e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61ec3686b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e63ac71863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae35469853)) (.fork (leaf 0x19623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x5602c)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1887092ac)) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f891) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x16224447889) (leaf 0x12789e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c6784f)) (.fork (leaf 0x102a03) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c678af)) (.fork (leaf 0x1622bc4782f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 54 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 61 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17aeee2a4)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea35469855)) (.fork (leaf 0x13e2444788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1a233c6384f)) (.fork (leaf 0x106a0b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da394668ad)) (.fork (leaf 0x1722c454889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12222408809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xf61cc31833) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63b4758e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a626c49883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x12622c41803) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc568a9) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639c728e3)) (.fork (leaf 0x17a2844e88d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1518f2)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d2394628a5)) (.fork (leaf 0x14227c4781f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44688b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc39837) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b5)) (leaf 0x1d232462889)) (.fork (leaf 0xf61d439833) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a472869)) (.fork (leaf 0x1822844e821) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee35c698c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722dc4b837) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc3785f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d44e83d) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 2 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x181efc2a8)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xde13c1780f)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b899)) (.fork (leaf 0x16a2744c895) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023c470881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233464851)) (.fork (leaf 0x15224444809) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822c457891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc5789f) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x172ede2a0)) (leaf 0x19631c61883)) (.fork (leaf 0x1d61bc3584b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15a2444688b) (leaf 0x124898))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e22c456831) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1d42a835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x73066)) (.fork (leaf 0x1722dc54839) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18bf102ae)) (leaf 0x1b232463889)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744c821) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee3646b897)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2e45b897) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021f43685d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x14227c1081f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e6f52a6)) (leaf 0x1ca33462845)) (.fork (leaf 0xe21bc35867) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239c53867)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235462895)) (.fork (leaf 0x19e27c4888f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17a2b45288d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d88b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x10815f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e234467851)) (.fork (leaf 0x18624c41803) (leaf 0x122894))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56831) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d6394718c3)) (.fork (leaf 0x17a2844e81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xde19c27847)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e75cc)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17e27c4b88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d22a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422644a889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2bd)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61dc39833) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1c629451883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a625449883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ee2dc59837) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x2022043c871) (leaf 0x121812))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc69873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2744d81d) (leaf 0x130830))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1622b41882d)) (.fork (leaf 0x1822fc5d89f) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(start h 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1857032aa)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f899) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x1762744d81b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822f45d8ad) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21d439855) (leaf 0xb4561234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d452825) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2744a815) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x85)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0x123896))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c457831) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2744681d) (leaf 0x106605262))) (.fork (.fork (leaf 0x102169) (leaf 0x20238440861)) (.fork (leaf 0x2023045f8b1) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16f6d729e)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61b435863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae35469893)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622b454831) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1d439835) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x4f01e)) (.fork (leaf 0x1722dc5a839) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1568fc)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f891) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c698c7)) (.fork (leaf 0x14224447889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1f61ec3585b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1de2c45788f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a6ed2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1be27c4781f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35469895)) (.fork (leaf 0x19a2b44680d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c6388f)) (.fork (leaf 0x104177) (leaf 0x11d88a))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1d22a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1722844c889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e61dc39833) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1c62cc51883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16626c49883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c2344678c9)) (.fork (leaf 0x20220430841) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1422744a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x151872)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be2844f88f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744688b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b839) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b3)) (leaf 0x1b232462889)) (.fork (leaf 0x1021c436869) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227448821) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722dc53897) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ba2744d895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1816fb2a8)) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e27c4788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1e62ec59893) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3986b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e23bc678af)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c658c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023e460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344668c9)) (.fork (leaf 0x13224444809) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1622bc54831) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2544681d) (leaf 0x131832))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1508f0)) (leaf 0x1c631461883)) (.fork (leaf 0x1d61ec3786b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea394718c5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c698c3)) (.fork (leaf 0x13a2444688b) (leaf 0x124818))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b448831) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6a054)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1578fe)) (leaf 0x1a232463889)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c22844e899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16224446889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021f43a85d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d88d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1422741081d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17def42a6)) (leaf 0x1ca354668c5)) (.fork (leaf 0x10616d) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3a473867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be3446784f)) (.fork (leaf 0x1021e43b859) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10615f) (leaf 0x19222424809)) (.fork (leaf 0x1f62ec5989b) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xe618c29833) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2644a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c234467851)) (.fork (leaf 0x14624c41803) (leaf 0x122814))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xba15426845)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1776e72a2)) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b43584d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1be27c4d81f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1cc33837) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1722a453889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0x12c828))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bb)) (leaf 0x1d236464889)) (.fork (leaf 0x1e61d439833) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x16629451883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee35c63897)) (.fork (leaf 0x16625449883) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x2022043f871) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822fc5d8af) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x184f022aa)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1de1bc35867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822f45d8b5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2b452825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233448851)) (.fork (leaf 0x19226444809) (leaf 0x123816))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc48831) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x17a2744681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1706d929e)) (leaf 0x18e31461883)) (.fork (leaf 0x1d61b43584b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d2394718c5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c456831) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ea1d439855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5702e)) (.fork (leaf 0x1822e45b899) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x188f0a2ac)) (leaf 0x1ce35c63847)) (.fork (leaf 0xde19c2782f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c48821) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1a224447889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x104a07) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 61 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x153876)) (leaf 0x1ca334648c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x15e2444788b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de37c688cf)) (.fork (leaf 0x10c177) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22c454889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1322240c809)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xf61cc29833) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1a62cc49883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778df)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x14622c41803) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822c4578ad) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x176ee62a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c69853)) (.fork (leaf 0x15a2744888d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15229c52889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2b7)) (leaf 0x1b234464889)) (.fork (leaf 0xea1cc31853) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1c22844e821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ee2e45b837) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2744d88d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 56 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15587a)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f89d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722d452895) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x104147) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x1762744d88b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744c895) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2023c460881)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x19224444809) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457831) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x17a2744a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xba16c2a853)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1736df2a0)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x14227c4d897) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2444688b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1d232463889)) (.fork (leaf 0x10616f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844e891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be35c698c7)) (.fork (leaf 0x16228448889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x120810))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1de2fc5788f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d81d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d45689d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x154878)) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c53867)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62dc59893) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e43a839) (leaf 0x11e80c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x17627c4e89b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a2340e80d)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744a893) (leaf 0x129822))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c48851)) (.fork (leaf 0x18628c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822c4578a9) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ba2844e81d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2ec5783f) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x152874)) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e25c4781f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x15a2744680d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xfe1dc33837) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1622a452889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1722644a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2bf)) (leaf 0x19e334658c3)) (.fork (leaf 0xee1cc31853) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239454869)) (.fork (leaf 0x16629c51883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2dc53897) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a233c66891)) (.fork (leaf 0x20220438861) (leaf 0x121892))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x202384688a1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822fc5b8af) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x185703604)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f899) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10d18f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3585b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc5388f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17627c4d893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822f45d89d) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d439835) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x11e23445883) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10a169) (leaf 0xde1ac33863)) (.fork (leaf 0x2023045e8b1) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 60 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x47408f828687631214243873e864b0ca41928282875f0b5417c43ad865e0cb414143a186260c641434397a0a24182176c2ed1d1d0e3e1768e8c87170bb4745438785da3a221bec2ed1d0d0ace1598da686d70acc6d243698566368a1b3c2b31b410d6e1598d9e856f0adc6cc434f856e365a1a3c2b71b290d0e15b8d9286830adc6c842b9857235ea19ec2b91af10cee15c8d7686730ae46ba4337857235ca191c00b1ad50c761698d14861b0b4c689430b85a63442183c2d31a1d0c1609f8cf2858b0b146714303858a3382163c2c719a90b8e1638cd28577331417182bb196d0c061718cb285ff2e0429e429996f60a62052cb7f0149028e5bf80a285fb2e3458b82fb908628c217cc38106dd0bde37286730d6d0bd6321864517350bce4138a431441019e033806100ca18943fa8b8685e3209c521885c85db3a0c0008e8485b31dec3be877f0f020a4c47b88f917350b3e0d58b8682cb2dfc0b181648587021c03e42c1970a1adc60686b4857b33ac67680978afa2e2404b8b8a857335bc14d8d70856f36346c781638d262e1c0b1869517190ad66be8bd11afd0ace6cd82a11b3903fe6ad8d59179634ba07acd4301ea3512005c00b1aaa350c6a2814300160afc1698d5501fe341468a8d2700160b4c09f8d5501fe355c69d8d3d1a5e348c68982ed1a05050e68c8bc91a3503fe6a28d4319f62efc67e400b85e203fc1698d17057e34241678cf9058a33a40a182b5056e0ae415e82b30016417c82e8c788017002c64342b38566325215ec2c1193d0ae615e8cac856f0ae465e42b5856a33320a1c2c319b503fe16982bf027e0b141638d2b1a5a346468d8d151a0a341c67d8cfd19ea338c66a80ff05760adc65a8cb7196232940a18ca281ff331465f8cc101fe0b62178c2d3057e04fc69f8d411a5e0ba46938d151a0e0bb66798ceb177233b2174cd2f1a322f1468d42e385c6328414a8ca285c70adc65242d98c322e0a169cd0b053e343215fc13f059e33da09fc2d305b20afc15d82b7198e33246608cb5196e32c4652813f19450b661638cd685a70b1467242cf859e0b1c1618cd8859f0b1467342c7999e000c66842c599ba0a5c66f42c3856a0afc66542b585720ad465d42b9857a0ae465542bd85820af464e42c185820b0c82e905b18ed0b0e0058c8485830acc64942bf856a0aec65c42b585720ad465442b9857a0ae464d42bd857a0afc82d905918e90afe0058c82857b0acc64842bb856a0adc65342b585720ad464c42b985720aec82c905718e50aee0058c8085730acc64742b7856a325c15b82b920aa414c63742b9801631f215bc2b319150ad615a82b720ae415463842b7801631fa15acc8d05672dfc644400b96f631ea004c0091816002a158c0091812002a155c009180e002a152c009180a002a151c00917fa002a003c00917d2002a002c0051756001a150c0051752001a14fc005174e001a001c005174a001a000c0011746000a14dc0011742000a14bc001173e000a14ac001173a000a149cb8116fa2e5a143cb7f16f62e52142cb7d17022e4a141cb7b16fe2e42140c00b16f2002213fc00b16ea002213ec00b16e2002213dc00b16de002213bc00b16da0022135c00b16d60022134cb670015099e5b0800a84cb2d74005425f965e002a12cc85b000d094642c8006849f215c003423b90aa001a11bc853000d08b642880068457213c0034227909a001a10ec84b000d0856424800684232054001420f9022000a106c80b0005082e40480028413200c00542079002002a101c6a9000d07fe353800683fb1a9400341f98d46001a0fbc6a1000d07c634f800683df1a7400341d38d36001a0e4c699000d070e34b8006834f197400141a58b4e001a0d0c5a5000d067e2d1800683171684003417b8b3e001a0bcc59d000d05de2cd800682eb166400341738b2e001a0b8c595000d05be2ae800282db155c001416b8aa6001a0b4c551000d057e2a7800682ab153400341538a96001a0a7c547000d05362a280068297150c00341438a02000a09fc4ff000504f600384fd000904ee00384fb000904e600384f9000904de00384f7000904d600384f5000904ce00384f3000904c600184ed000104be00184eb000104b600184e90001046e00184e70001044e00184e50001042e00484e30015042600484e10015040e00484df0015040600484dd001503ee00484db001503de26b800881db135400440eb89a60022071c4cd00110386264800881bf12b400440dd8956002206dc3b5001103661d9800881af0b1c00240d58586001205ec2c1000902ee15f800481730af400240b78576001205ac2b9000902ce142800081630a0c00040af85020002056c27d000102760b98004812b05ac0024091827e0002040c13d000101ee09d800080f304e40004077817a001203ac0bb000901c605c800480df02dc002406d81660012031c0af0009016e056800480af01ec000405580f20002022c077000100de03a8000806b01c4002403380de0012018c06d000900be01b8000805b00cc000402b80620002014c02f0001009e0168000804b00ac000402380520002010c0270001007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2e0c2e187eb0c4911a64f689ef0509119e3598b8488c32c3457d8b8909122e3a22fcb830c5210a422dc6350525012e1d98287009603c222bc1db00f9113e4398877050911360628b8280d714ec0358b86888b0f1c1e28282886710742108b98885f276c5c14429970618a40b98624846b08d414343e38c9e19445cd43ab948a290451f8a43052619243258b9a84733f4c5238fd4841f1b5c5c3403d8e121c145cd4019803200f45c784c0841b26044bd829280832f4c0d8403f8f1e2e6a01ec019169500ee4fc89f7050900c64358890804f0fbc44940239bc637e2010ce2d047238ba00cc03b0082008c01080310032083408b8027007e111401e8b850f922a6c5c58223003a083a1d4cc150c5d045e08b8b82841b00f401f803b0082000c0138023052a2d1c5c28b8f153610ec3e4843d075208340b684328753180c2d98432861f210c5628436841f21842d888930c0a18cc1f7420b8416083c44842ff833e05ec30042fd970e06d45ea8400855728d46268a3884e7114c44942718cde199211bc68d1461089680482a5201504665c18263023107c608c8b82803307c401e80230076010400c8b85007e009c54d8445170a1f2400e8b8b07c6088e1b88bf706d9086e78b8f2a842f3e2c1518f8c815340ac05441f18046009c01d8041007a00645c2842906da0dc45fb8b8a82cf2fe423b410b855640d2054c2ab2065006605489db00322d3a082ca41147e2e6a00cc0a90b22041c230801881db11e45f1846e814f28dc5c64033806618aa052c215043a223a019cc130c5900965c287c9003b2e1435981f10d61006608280a9020e164401e803f0066010401280270042008c00d800d014a029c00c83ab089e00745a38b8f087603b207bc18b021503b65c28a9b13b6218c44980ed170a2a6c3e485af0fe6109c31586b303e20bfa076cb87036a1004076830f15862f541d48103089900760138025007e00f45c28023004200cc0548107001a006c2c880a5014e00641d58237171e2a6c21d8273020a010414a80f70039042e217829281ef276c08385910b5e1fcc312821b01ee2e1c1d4810b04e208941118217036210e40b3421b917222c444941c383862e1200ec027004a00fc01e8b850046008401980a90b2208dc5c78a9b0876276c5c3810500820a540da84010872007410d822902cd08de14a89db0b220bf43e485af0fe611a2082c0a9020a041c2c889db08c1041601e80a9006600940108105090e115a082c0a9007a2e1401d8041004e008c0828b46834f270c4d6836e820b2e3c21d845e815300f401f8041004e008c00182950b262d1c5c780a9020a08dc22d8b4e820b02a45a38b8f170604142c9803d007e00cc0208025004e00840118295170e06d42008bd5171a0074114821b034e2e1c0da840117aa2e3c4eb84bf171e2e1414a8a9b0876059a0d3cabb169e2e1454d843b0f92109c35981f1034d116e21d8b8515361f2421386b303e22b040d34237971e12fc5c7843b041b2e1454d87c9087a1acc0f889d7091608dc106843288a312140ee8474885f08dc127888e87c716ec430860511260bfe0bc83ee841b15ac0b78293106a25920d3c8630916224c54183ef034e08342b5828484131c6c3324167970a1f245c68843171e059c2b78b8917160f8c0b24167970a10cc2174165890a11d2054cb47171e00f45c2803f008200ec0138023052a02a40b28041007e008c013803b171e00f45c284bf08762a6c14a8b850f92180c21e85b30865059654d886315822a0c5a78b85153610ec245820d08b502a65c189d7168e2e3c082803d170a00fc01d80330082009401380210046000c14a8b87036a10045ea830f171a1014421843705fe14fc278871108ae218c21d84670411028e591847e803b007400d800f001a028c0b280a908a2059a11bc18b046d123e5c384410801110e5418c6c87eb235460b88d285fb2e1c0da84010886058c21c82fd07ea2e34635891510862572245c89118a2223a155d02f055640c2231c4631705121e5c287c90b5e121c3f98468890f2e3c26041c3838607243574461970614dc230447f8d221db222ac91508a911b65c185db0bd618aa234cc430f6d119e46e8aa11125118e3128c250c4d11865c187eb0b5e189222fc7c90b5e180a22ec5b50c05115e5c38401036a2b0c0b18bd508ae13045c7445b970a1f242138603034e16cc1424209970a2a6c3e484270c021acc0f882090e1d115e5c689f505f910ee4d6843a88ab244c14241b5836a2e1a0fbc19f03ee0a4a229c8db11ba2e6a222c9c3135a0dc221fc1a1052510f63588b848877270c5c5832706dd08de11b8292886f233462888ca88531f242144435985e10ce337828510be2084448442f8d622e121facb8d07ea0bf2216c20f0509109e5c287c9084d10ae2398b8e885326b42dd8602884f2e1428e8a9b0d61107e5c3816108720b3a20dc95d044e258a20bcb1b0ed910460b083dc881f1a3c142440d970e1a3436b440b92ca313c4b143ff87fe2012202cac5158e10060d78b8687ff1e5c1fec79507dd0fee4678c4d11a50fd64fe89ff05090fbe46f88d905250f9e43c8ab711950f8e195832712ba0f5658b8b8e842308444f4828487a3146c46f8894879f0ee41e5c49b08dd0ef61c4836f076f0cc4199828281130224042873e876b126c24e87728767)) (q (ReplayFast.packedGroup 6 0x3bdc272cee109bf134476643699d3e0da21b3ce9d06cd0d1e74d834689bb3a5c1a144d186fa137426f8e9509a23a9226fc4df1d65137626e8ec085db399417643399cc60ce2183ce61060d138672e830286fb154c1be84e11cb6139473544e189c239e22a9ce450aa338c42a7ce1b0a9b381c271cdf709af3784269cdcd06b70cdc6dc43419abe0b8a19bc4cb09a60d6c1a08d811aba0cda269cda91b55132e6a384ab9a3a34c215eccb105790e5e65782bc863b0e5c18e84d3208d0c7618e904e872f0e5c25584d3208912ae18e904c844b089480384d71ff90896112901088ef11dc80284d71ff511de112900e871f0e3c26d8f88871f085c7cb438b8716136c7c3438b842e3e521c3c38709b63e0a1c3c2171f210da61b4838709a23ab21c3c4df1d750da626e8ec886cf0d9c1b484d11d550da626f8eb886cf13747634347868e0d9c2688ea886cf137c75b434789ba3b121a1c343068e1344753434789be3ad21a1c4dd1d850bb6176834309ca39ca1a1c4e11d010ce61c7833909ca39c219cc4e11cfd0c1e1c5830709ca39ba183c4e11cf90c0e1c3830309ca39b2181c4e11cf50c061808369018e36141a343019b5236ba171c2e306ce0d0c19c8d8285c736a46d642bd860e132c15e830305c60c04271413f8cfa04fc5c4445793e619c4390850c842b0fbc1498897042a23421ffc44f050a14cc2554007800e0ffa217c297013e115a0a0c29b030e056c0a0407d852e021403e43a588ee0e94217447793160dca1f1c2970182027c03e4271853609c21d5ca3f14820f8c1d543cf9396275c4ea844d06e90bde17b8b8485e300141784199879e2e3a0cbcb85032e2f3c0cc4473971e11dc5fd8472817f0a7c05f454b8db62e1a2a4c477171d11be2378b8e88f311e45c743dd87ba2e322a3c743171115163a08b888a871d1c5c44541800e201229fc6df170d14f635c8b84868b0d145c5453b8002205a152c2a5159d14e65198b8c8a6328ec5c64527946a2e32292c00510b9148e5188b8c899f28e45c642b18562133a050c59316fe0282144c00105110a8e15189e08a3f0a6c0a0420184022e221a4c34917150d361a68b8a86970d2c5c54517852e01f201cc295007106c60d88b8687bf0f7c5c643e587ca2e320d6c1ad170d06760ce8b848a23065c5c24073800601ca0c9c1931709143e0cc8b848337066c5c2450d8536199213cc00704f108161028b888a131adc5c245078d622e12282cae5171d140e39f8b88822304445c1410f821e2e0a238c471171d13ce3158b8289b30a5c2b443f18c5e2e0a1f5c62517050cee3168b828617189c5c142c78c522e0a004c00909b1050e1f583f11731014602885231709031e19d80c71ac603fc6ac8d5b1aca18ec6a28d491a660b1c68c85bd1a35031e279830b1a8a350c0a1830b1a8613cc06382c71a6a347418384cb057a0c0c17184e3060232bc5d78cb0828734bc6998143058d031e68c80c71a3514067a1820d1e8906560ca8b8489ff033c066828289fb2e1c0c3815b059d13ee5c1826300be043a27ccddd0dda377a08ac115170513de14a88650a6a1422271c4e319850c2e1858d4c89ab135481244f589aa408a279c30b1a9d0af615e8cee8997132c67f44f197121dfc3a144ef9ffe2aec800431b9de60c6c77a44ed9c5a1e0c71744eb97121df4339874689d338b43c48e2e89cf1bec0eb8293000a0a1a272ce6904de399a20bce3b1c5a2f9c71743e19de6238477a43cb86da2f0c1bb432382c20f92035c06b0a722e0a0d9c1b3170d0c360ae87e3170d0c161b98bef06d90ba61e58b8e85a7163c20b42bf8882060420c426f857e09bc3f78b86857f1fcc5c142b98b1e1892076c0ed171d083e5c38691041d0ade5c2813f04a6065215ac35917150ace1f08b8c82930a54284413f829219ec5c240f590c62a4c44c40f397121d1c618874280170ad427282b3056e0b146c582b9061a0c14005813f057e0b4c6b58d591ada346417480f31a36356c2e48cec81e733cc68380f51a3634646ad8d5919f633f4079860f170503d668a8d031a2634a469d80f51aa10c161828d23064603fc69b430d864603fc1868d3b1aa6002c6b644e59b5236ca15acdc71b8a13946da82b51b6d13961628d87069e0dac19ecda91b610b1619e84e50616354c162830d1a7913966b4830b1a9a350c6a28d671ab62f346ac430b858a34e469b82e9058f0aec68f42c585760c1469242bb8616139427382c5058e138c15d44e7857a33c2272c4cb1a01138e2718b83197e14e466044e3997e01ac66044e19cea001c73b44df9d5e001475844dd9d7a219c75f44db89b62e0c7be83a51efd136e7be89db1efd135e7fb8aa71fe913568108461203d134e82082b120850c76824800920950c361828d29063a132c15f8d04860b0c3426982bd0609134e2658d0289a33a844228ea2899b2e1c0de80590801092e716824b1c5d132e67d859319f906be6ac8d5b0ca6193414941ab971a22bc4528a3a812b2e1c0d58095035d13262308ad108f113163bf877d07dd12f65568a8f150512e62ba874889631d145c444af8cf21d12256ca95150512ae2d685110a1112a64318a93150512965c185830c4e067c3b9449f970e1b6c244816b05251276243879708a5124639e8b8889132e1c10781c90db5121e3cc879d07dd11d623a8b8e88ff) (q (ReplayFast.packedGroup 6 0x193c36f42bd857a14841cb470f9ede270c7b6470d858a031a384c4f91b6d129652f8a5d0525103e5c18583094a1db4299840e845708ac267470780be27445c146598cb22e1a381cb1b165211e237ec04300711bd6279814b07d51bce14985d5104e094444c46f1812e0d2a311c6350a32188c60c86048ddf18dc31c8b9a8a8b1b7460c85448ddb2e0c149852d08bd127e5c38ac10a6e127a375cb830c66160c27946e7971204d409c86770baa080c25846e1887210620cac8971132148455381948dbf2b045c3454597121df42a246dd97121df433b84b08db7210c51e443d970a2a9433c843c88931b645c3816111a623540358449059d1b665608537119508b6449822d11211b5e1568288849f093c10e896088c72e0c2c78462845708ac291463f8c7e18f45cd465d87de197414946d387de0a4c41388988d271a4c44c42f7970a1b9433982f7182214f204dc09b00fd1b3e0ba819f06151b2637282928d87163c4ae417182f205c418546bd9f8e3f6a0e5cddd0396377a35cce2d0f1a38ba35bc4f91b961342171cf231e6e3d3215dc5890ed903fe15d80ff05c51ad602283448d673b4c77346b19bba1c0c6ef46af9fa6297c7ea46ad9bba07046ef464191be190234acb87041e1a4434a46ab9bba1bec6ef46a99c0a383229fcb870d0a14fc0fe87768d4f2e1c342877503fa14fa352ce2d0f2238ba0e9c77303a61db2351c449170d1a8617082db05051a7e50685028d3b233c62588d08d373c6c79146999bba1bcc6ef46979d2220b474942d39636163c16981d30ee51a560a6853e8cfb1dec33e46939822225a2f9c77d0be51a360fc84b08cff11a4254467d8f022e6a33dcf3b1ea101fe03f85168ccf16341424665873e2e0a331c0650b610abe15782888cc30fbc149883511a9197e1c2836e8cbb209c44a465b8ce20a120a9c50702a614221e8caa507a1196655c820e8caf3f2c7ef465590862adc46a42b5856a0a1a327cfff08924002325c5650ac6042c27a833d01520c72324c77f0525191e1b98bf106dd190e7068e208c83190462586428c8b2a6c44946438a5e2b0446846418a5e2b04467443f8a6e0c3a20dcb830b1e258c20d843f09e503d61f78293104e03d2317c835052518b63bf85870ee518265c189d51706163c29b83ea82d31464449815502d23064304462b8ade13620b5c51b112605ac23346298d0a1df43ba4627840607bc3ba462585d22e32311c5190c6a182230eca9313c6183a30dcb830c6616142794619890a11c230bc51d154a224230ac6910b1e2c8c3b6415582d2055430246138a0605ec258461191da23ac5cd460f8b721752306c7c10f6d17f606480cb050517de06480cb0b5117d60f281e30ab917ce34487748ab30fbc3c585588be307840ef855c8bd7144c0a445e783060a0a155c2ab1719127e46588cf043a127a2f0c51502910f0e5028b8f078627ec5c645dd828a057428f45db828a05f428f45d982ea067c27945d785260fbc41b88d48bab289451188270cee0a4a11dca23047628722a2c6770a89173e4f389e90509171e410853a8b8b1ddc61b87728b73290c522829280832e1c02084008b6b0a3c14445b18086032c0bf80388b5b2e3c24281e108e911462288b8e8b5707940f182828b530f041df82828327064c5ec81948b4f06742b0c1b9037a0a1a2afcb8504a605140ca455d85ca0b9c141455b93e227cc142455988a61e141f7455793e220ec29d45559f5a3f0a1c3cf9f1ee60e1a2a9cf491eb9154678f8f388a9f3c7c799454d9df23c3a273c3031dc513967678ee289c33b3c77444dd89c21372271ce331c8d137e7198e4c89b7382470e44d79c12388a251c4a31bf10cde19b8dd489ab36ec6ea44d3866e373a268cdbb1b9d0df6268837d0ac23e82268c4db1f5d0df61be83870abe3dd21bec3430aba3d7a1a1c3430ab63d2a1a1c3430ab23cd21a1c3430aae3c821a1c3430aaa3c421a1c34309ca3bea1a1c30309be3b92181c4d106060d0c1be8e9889a31344768430389a60c0c2a98e5e89a7132c2a88e488997131c2a78e34898f12ac2a68e1e895712ac2718e0a8957128c26b8dfa89470d6c2698de486b70cdc1ad8dd085870a5c00983ad05850cde1a083371b7909d637981cf09cd08264f4829b0d1a19c410440ab84ea02aa1a7c4c709450aee15d834e85c70aec6a482e3099635821a0c2bb068212ac6a54225844a13522b2c56509a916967e88fe48b473f3c7f245a19fa23f8a2cfcfcf1fc516767d38fba8b373e9c7dc45999ed20e3a2cbcf411ead165679f8f568b233d047aa45819e7e3d522bfcf171e5915f67778f048af73bc478245799de23c1a2bbc3691db50bb672982ec8ae7395417645719c5638fa2b6ce291c7d15ae7158e408ad3380470a400b801637c21b5c00b1bdd0d3e6a4834085770d3c15d8d20869f347469a431da06e0c7219ed0372079031e0638dd88603031c6eb400b818e002c6ed42c5860236fa063c569067a0dac1a780c7058a36222b4c3011b85159e1808dc0863b40ec18e410ba05a042a26ad01b09a913d680b84f4844b3fcc11245659fe2089223bcfef08ed158e7f6847689b715847ce438f9ef60e3a1c5cf790715085e7bb821709b63e1210bc2171f2515862af85611ee2136c7c04561842e3e3a2afcf5b0abb3d1c2adcf310ab33c742abcf0d0aab) (ReplayFast.packedGroup 6 0x1d342b948158e9a0bb2273c74d09cd204e3f5854a9023033c02f8038901f11f424087ec901b120415844578d16115a1f4c16107d1202e28e8b848e1b27bc3d046a99c76105c27686a887ef0fdc38682868a7f14fc61186a68e1737743858dde89132e1c29b87eb0911202677988ef1de91e167d48fb08a131c343c241ff82a607fc28446098c121fd45c1448389060ac229ccb8d0a46318c29c453d8a7a30442844807800a0a4a3c2c3f70f09162e2c583ea900b1a3c2864803971a111c208474d9cb2095c72b40c78e9a031c4008dd2818f031c6f548019bba377c6e58bdf1b911a8e3518ab7171917ae2db85ea8fff12fc3fec3270cbd1fe650d8c6314391fde2d78b8281af163c37a40b7816a02dc1a540d581ae03541a547f385520a22208cb8d093610423f8ca1f188e288a3f7c5bf0b820a123f6c1bf03762e623f4c9d713960dda05fc99910ce0dba036c06d00e2016c05f47df9e4e3f7c79d8fcb1ea21ec43ca47db9b6e13545c28de71bd21ab43ebcdc909a11f561cf86a104451f2e16587ca8f472e1c29b87a28fa71f942d784f2875f245c1d746e395721b2437147d1971a1a4455c85228403024c10047cb87020dda3e3c8210c2d1e8e5c387f5041d16762cd87a288c72e0c4ea84628ae338b41228e2e8ad715c42b58e2d1c5e38945f38e188b3718140bc8602871f0e3c2ce4347871e166a183c307068d0c061808dea8e9b031c6f6459d8e9a16721b4c74d1f6d0d9e1b3869706d23b723d7c3671db11eb61b38ed687173d9c1c546a395961a8a12bc7ad04ae1f545c447ad8fae2e123a4c4690f5d1cfe00a87ac8a17142c5c442fb85f62e32387c7eb0e1d18de09a87488bbb061c39f45458a8a2e22148c28f05222a4c44c42c78b5e1f7431b82c68aaf244c2ab43bb82fa1772191cb8d09360c8a161c00d05850b7616e83ba8dfb017c37e4123877e048a27bc51509ed1cee39d8b868f7b13042308ad308e913562b384d48f732a6c11647b5971e111423847b38a32225a1ddc3bb0dad1ec67b2838a884b109415847af850a1a2c38a87a08f5b16a436b47a79536147444847a3845a0a4a3d0c6710a19142e334877d0a8513a65c484e90a05052628581488e9f0e7c1bc4117970604545d981168b3316642cd46fd818605fc37e435f86b6128c01186ad1b91018e1af8b8a80b7016c0318204853320b414c46e99e9a085e3a78f61042d01de52a8fd480e301bc03b820480db01b403882048d931ba4364479f8e4e1c9414241ff83fe0a4a1afcf4306be3d12093cd5b1ab2049c3998b828f3b1f945c1479b9de62fd477a45538aa60e1a1f3c84307cd1cbe5c2819d1762066a38bc77318661dc2275c7170b1a18aa17dcab705f513a661c849088e738642768e211c6d08d65c2851d0e5d08ce119823487cb0c9c242847a81730f7405c83e4865b2e243e784ea85932e3c24d81dd08e5050e7168e2f09d21e4c5cd4123865a0a3c16486d68243048409181430765105e71e84171c3238823ccc5b9099d00ce0198b828e8f1ae4352829283ab38b43a38e2e83a307440ea8b988f2f3d447ef8f651f960e2c3cac74d1f691e4622082ce8f1f024c1a4478b971a10e41ee43f787ee291c5c64111821e2f040884789971a14c461a85268f0b129400182868a7720fc29d478193960c3a3bdcb8703622ecc0d9476b9712051412982008ec71d8c30947698c261292190c32117311bce54986f28ecf098c1674765827e143a3b1c7c10f8e14423b0c4bf075d075e1f08efc839f37746ef81cf03ae0a1a22dc63308b50276100809d04091d7e29b82c68b5b04840918b988a932e3c2a483c70b5a11122a4cb8f090a152423c81df075916b61d685ac8ebb0c9432f475b8b8214cc2f04759890a0d123abc5bd0f6d1cc62de87b68c9726dc4e08b9a8b4b2acc46e869c872f0e5c7e685a50e62192a387c5af0f6d0b162778dcb170e2e146db86ad058a374c6f3464f872e192a1bec70f0c9e13bc15e869706fa3f0a2ccc70f0b310e1e327870f070d085e38782168acf13bc2b344dd8d2e1372181c4ef0d2e0af41818ee8868f1a5c1a344cb89de0af42658e4c86cf1a5c1b345778d2e15da180c4ef06011d5627782c4866f0af42778336818f13bc06344e7857a13bc34b84e6898f13bc15e84c689a70af427784d28ea70af427784cb1c8d128e27782bd09450d6e27782bd06b50d0627782bd068103fe27782bd01fd12ae27782bd0956388a2b4c00b0ad115961cb8564844b0e5c1124477872e11da2b1c3970ac51676327859c8b37193c2cd438b8e1e0e2a1c7c70f1ed60e3a3a7c64f1f451d363278fa48e9716cc2db82848e932e0c09b852b08bd1d1e3cf879b05251d165c487130e871dfc0794741971a0a4c2dc8837014d1cfe21c815d059d1cf65c2853d185e119a39dc1ad17b606d239cc537158a232a39bce2d049238ba39ac2d105ae0a0a399cd5b0c763562398cfdf1fc208e47df8fc68e5f1f3c283472d9fa612947ea4317857a13bc1ad8023094613e46e54315862a0c5c5cc472986363b9c7658ed28e471dbc61c876c85771f9439382ba8e43217c43282848e3313045a38b8e8e23218c541470d948e0fe45c6436b93ae272c111400b89de0dac3888dc90dbe1c3400547118602002a36fc6ad1b69193e7cc83c31f3513be6be813f1afd0e5e2778b8d2002)))) (q (q (ReplayFast.packedGroup 6 0x20541b345778ae615da19ec8150aed042e085833c8aff21cc2bf487990e63ca242ec8731e4d0c06180887a818f031c43d48179ca2205a425cde910f11f7e2de884a849316ec12447d38fa62e0a39fc0110e7d1a0e4f486828e2b1c5442e47078fbe2e32014c02913ae00ac38382228eb721943ad45dd8bba2e1a163c2c717051a3e39289e90d1e09c248dc049023e06f402c80728cb32e1c29a87e30cb1246639a83bc922b0c9c40f49138e4e16343f180a2922302141f1490f864e0e14323479d818a1e743db42a391ee0a8a153c2a70511215616b8854885f022c217490d971a1a3c2a5490983c6079439a455f970a05f42af490797061f94427475382fe05f414144dd8ea61372419c2cb071220cc5fd837090ab05fc42a48fd8f9a1efc08248b39c86226a287cb230fc6143a3cbcf2f1e6d014e5c38b830fd6014a31bcf2f0f2d132e5c181370c6d0be619382f8860f132c183474d8e2623f237acf5111651bae5c1858f171a2c8c37584f30dea16e43ef85310d1220e422d445f9706116c3a6845e8caf167c32b49058046135a3e5c3270f9520fe5c68b23107e27dc3e8450f8d221c8a0cdc19b175a143a162c2c510f11f6e3ed887890fb3bfc43e49039da623aa1d0c4ed1c6d0c261d0830885c71ec477e838f05c60d0a095cd5b02563562480c7dd0f6d23fe1f788d091fb1f0c3db48fb9526206247acd2f1b6e2e145c18d430e660caa477cb8d148620dc2984741827a04dc09d874085c721f417182168d330da47e546838e2a1a0a12ccd2f1b6e1a64011800504b10e1e7798ef510120e1a476c83d0e710e2e7e5838b0f29230e6db8b85170e372c35688c283af075c43e48eb9dce231a426c84d004238da474cf3711cb1ba41a148e39c9e205a467c5a9059123366f388788e8f1aac3a346999a5e36dc5c2802306561a640d7427584ea377a463cefd10f9231617a85b89187134401148c183be0784141425d84ba09e245fc147033922ee028804f112122e654989e315051cbe2b0872e916f165c7a8859911671ec444747978b3e3cec3cb48af8046383a455c7dd170522a601184da914f213471b80230e6e073a1f8c58307e1229677e887d1e45228e2dc80a691431e140028746909b383c42647978f2e193a44fc005035d22761838e0f1c96213670c84731c42213244dce4b060d120e12a8482911f167c3ca86578cae193a446c9e30951222628c8892910f278c55b84a8910b0f0c25447a19fa60fdc7ea46838d1e1e82334c6fd076d121e33486830a190ff624383fc910715342a7458b876e0db2029cb83170e014c29b89d50b151536272854c822304445c14881970627542c784f28c233bcc3088ef490ff2e1428e8a9b003913a633c84e88df330dc37c454b8a962e3242ec68b0e19215e12b87b6909716bc2dd885c9083058c09f851e8df304dc09d86f88ddb1bac376482597061fac42743f1827604e422d83f1182a1baa3c2ce2d048a38ba31bc45b0c6e14ac3a6cc2107e10526294814905091be65c685b90a620aac41b86978d120a4a029c44f00a518660a2851e8a972c8c17d414b8296057c2a544f5971e0c9c30c4053970e14dc4ea8429093d006600c805289cf139c2a642a58df20a92277c6490eed0e5e42b8b8c870f239c149435f90862c8c01d87d0815313d40544259908209621a1c84b06d21e141cb432b908220941af42bd86562094420874d070e1a5c15e84ef06863d72176c32b10960bb218bc841104a0c5a327c84b0c9d0df6195882510821d341be454d86561532181c841104a1d3418144cb904a2104265457f865615fa10dc32b04350cde412833689cf209442084e6898f209442084c689a720942694753904a21043a944a3904a2104251435b904a0d6a07fc82501fd008e42080228957210441284aa8ad321042b4400b9082002c7008e168217212c08540a9909602a243ec32b1e2521ee4208dfe90f321046fe487386563c521d4c3a909e521be1f7869c89d71d2c275449d971a2c8c4f188430a610ff624e83fd08a5014e029803890d72e3c23c8be508e121765c1839f06d9216e1b78bc706ed21665c68687148a1f7a324c77d0c91215e59187d090ab011c4084853827e1242428c4ff06d9213e5c185af13aa186c37644a5804238621fbc3f7053e1292409c81b0c191bee5c3852b0df6204a426ce391c0a136a26fc4df060d1e6e3cd8ede9097409c594902886573c245c5832b1e15105e713841690932e2446c88df07de211e2ba868d83ee182a332cb8f168d182e3038c0f0c1509262de85af0cca088a101c2030d1909161248245050d07de28181f70a8d21066f9872b1be90ce67e38f4d067120ce1c4882a8bcf1e547e54185830a179a271c4e309b920c62a78552843b0874128878884b3209427c8b85039e049c1af4227844e09643c4482f86ea2fcc1b94371873e03141b8482b873e03141ba4829935a270c1bb43418682209668c85bd1a35208e3d68eea903f0e140628372903b21ac438828490371c6c38e8284847f0e8411f831486830d0407f87331a89206655c89e315051f7e0538c4f099d18563fa8614869b0c1c71b8e4a8673085c7d8406f868a01bc1a643078e9a0c1a176c74d0ad6389c1768e3b0aee393c2be833904361eb42c08eeb0b323c042cf8f150fbe193a26ec74d09b9205e3a683388ae7) (q (ReplayFast.packedGroup 6 0xafe16682be84b70e5412d431d863a2e3a0b2c165171d24464918b8e8e831d045c7423f847e2e3a0b3cb8f02ce11ba197c32f133501fe060807e8eef1ddc3ba430b86162e0a331c2e10cc5076e0ed89108ae70efc2b943a593860e9215ac2b51e851b3e25f82d50e8d156e00f801b03890f7621486cf0f4a1eac2a340b3816202cc1ee42038ab6080c3f8419383262e12264cb29099126fe2308344851f0a3c5c549bd8e562ca456c846e8d872c8c36149bb85421402036c06d171526e65c788c109e901b65c4848503ba2e2c5c48093068a0d2404e80bd00d926d62ae87fe804b2e1454d851d00490cee09d833a93670e0c1bd87ec889b275c4ea844d105d26c64168344856b3d1403182b4935f164c4af433b9706116c1498585067508de11b8b8c851f0a3c1a244f189e22e22336c787007d12de5c2866d046906365c3818105061e2c02f818d05f90ac625b82b090df2b0443749ab97160e14043834493530fbc431888901e9188e31182928fe70a343f949a7981e22520e3c1bb038e0b02278c57509e1269643885ea93472e2c242832706890496130812504f1055e02081b300ba055a4d0c247133f2f640d646078f86181430385190aea16e2415c385105526760b182ce85730ae43ed471f971e2d22282c71f15f214124cdc08707c5265e7ef8fcb0f2a1ec44c9c7971ea526362308af910d508de4fc8ab9046d25de4bb897f173514ee410853a931726b431142bd857a3c6a29ccb8d158a14e2145c28b0fe526261d0889a930f1cdc0e249859e9e085a4c0c0970f922602100cb8904a608020accb870ac20a1c0ac877a93070584131822e9303024c28141d183a201ca03fc09900fd23ce2b0877a91e3184c101829289fb2e1c220806909f90b6647988f105b10ae62b38b871b96374c15c497d9c1a389c35446d7971a2b1436b44e997121f3c2744875939621d442188ca92f7219c436822292f316f41b644ab93ae273c1b943a18682159c6e988cd1c1e12ac1d0830692eb13fc21749738a3a2a9435d474f870a1d3a4b8cb87036602e42b042d38fca0b4a377cb830dde1f4a3d9c8df0f6517160b985c49263131c498419b83362e124b7c3a307361fb23c5c2830aba20423c3c7870ab11536765854c8a830894054895d02150e2e7a6838a89c320f42e341cf87721e2a0e5c00d075a022c28b41c59bba377c0e78b8509f22e1c0e581c489bf218c55b884313aa232a252c2df049105ee0bc817b0a810c1e1a085671ba62334268802309c238145c484c7060e129426f496d93ae0e7c30d48739f7e3ecc7e38fe1044a042c054847710e63f724b5c18508461062479c67d11e60b62233c51d08cd25a64e1885a84e7218c139424784de091a189c1dd1c3108f6189831904790c86136800882af055c143431f830215840db424b9c5a38bc125878504820c7c19042438bfa0dba11ec243047913f613184fc92cf058c29c423383fe288a036c23300da0a1a185c33b18520c2a0e2c1c5050d1dc6131841e8d971c4c3f287b6830f06240c3424782c61b2c1674243848e090c14343bb83be0eea15cc2b90dbe23323b7c76f187e1dc203bc0771fa525960f0807c918b19d45228a20811b1cac3db406d811a01b235bca3f148223121f4c49b07d10afe21182be8573135446686b7109502ee3f282b8816b02d405d831090a30e7c4284187830e0a0a4b1c069073e238418849299c0638344948b8892bb13045a38b8e92b738dc40b44b99faa1cb4504877f0971256646f87a0814f14c461b80a690fb1eb443e49559c1a383c70288c30fc61d324a9ca9310c62a0a37ccb8d13c61be24a8c5190c6a18124a5c5af0e99250e3ec877480e301c4143493f9e0215fa375c6eb170524f627184ed062924ee268862684571db411587748a9b3b7c1f0854c845705d411542758d4a1cdc13a49398712216a49bc74b0e99221600286488e4b0f0c254437f86fe0e6c1b9466b910a11ba239ce0d08e5189e7028b891c32212c321866a864b0c94392457385b615ca115c4cf0456189c14949358f8616ec493468587de1a12314c7e30e2618a2375c9d50dd524ce1428671096116262c483ea887f275421f47399086275439c493189da137a29ac5350bd5132e09a84ca8e9f03143a7480d8f5e3baa1f1c1e507c51a1629788d084b7096c40646298d0a1df4314420f841e2e1a497c3ef0cc214bc34e477798461dda496cb1716520592495c4ff0e9d24a626b83a0841f083c142474183c6066218ec1e50331083e29a87e3041d042e085831c8daf2e3434886d68df32e3437c8740924f1c4c3f187b68297052c14946298eee308c314492588e6226a491c4f518020592490cc0108e1247e07f8d45123b1f0c38748a781fe134243eceeb109b3c0442e48099e5e153a3a3c3270e4b0e0442d4681813e145a0b2c32702c919ae42688a71c6e008c00287468cd30314334836e8a1b1214049820489cb27bc392866b0d0214320eac8c710fa202427281d509c521ee5c185370fea118a439cfa90aa9137676584dc8daf2e3459188430a7113867028e0d1712135c42644dd89c20f8446343159c0a131c5c484e3094a137211fc485059108f611f823d062909d613a8ddc86730ce47ed45099fa614247ea457386621b5a0a4c5b7022605221f8c3f11705121e4fc871b090d0d9e2b98366902b) (ReplayFast.packedGroup 6 0x3e40588669098103e62d582950dfa0d8c1b2867f131a1bb2070c0e501ce0e8c0b08439034614444c48aa709360384431881881c30acc09084b501c2218c221886a8173098c0ee82210e562e2448e8111018a275c11688450232098c0b081e303ca126c08e80f901ca06dc2b082a90172061c4464119823201ac21b41158e5607745c48b4d123a078c6db811509f603a42d583b7042a02c41ba42158e5607745c4891d03c636dc087811509f601ac0d480e9076e104443a84c106e507e669783171ab63564093864d0ca61f8c3a684c10b6e16cc2e585cd0b921d5c0fc81dd17121f0c39587e30eae247411082630352043c0ee8b89042a20d430f85ab00021c5210ac72b03ba2e246ad8d590ca61f8c3a685c90f8613045a381e3035e07dc2858461126e21ac41d861f076d07e610a80f9036e158400280b9035e19243488b230076150c0fc86da842b07745c4874d04c6078c395810f09f601ac03485ab076e00044bc8305126e219c28582148e2b1f8c38a89368c3f1cac5c489d7088e10e43e18295086e1b443db85b30cfd08b639581dd17122d34131891d018a078c0f2822d00d606a42518410845b07c407483a308220fa409084b50cd2278c2ae8928822301a41cf8110821b043456082c510fe230c07f8d45068216bc3f28d2f0fae005c00a872b1c861d3441c889b171238143e687bf0bfe17b42fd81dd1c1a38647108e371c5a38bc35c86a50f262d344ae8a6114e203142c78919045909a61f78892845b08b4449829311ee23e40a78b9b04d218c2235c58f0c61119648f87da821b043402f8ac1170d04365608b85058a21fc46180ff068235140868d2e88930fbc44486d2821b2e1c331858f170e1bf4433800f001a27542248b4d0e6a2e2c193810d098102465c283c30122119423589f9001a27145c382c502fe21fc46180ff068235146a18d2f00be1bf44338a01169a157435089d5110e254c5c6810d0b1e1122277cb8702c21d9a224c5af0e561f9431885ed0f6d04363518a930e5614b4310861f115a22f43ce88271716207c08684cd059e11244fb816309dd28065c28b870dfa003439a49c5938a2e341dc83c3125127fe4338a9315822a0a47ac4ff0bfa23d2494c863125127f64138a4313a127164e283b90dad271643188fa8f671ecc46f8519138927ee41089d093f3218c4fc80ff1a8a1cac4fd83b9078a2e342d587d70c2a0b124fdc9f3077e221c5c649f98fb621fc3eb88c3078a0efc47d8b8c93ef2e2470281dd1c1a390c70c8e211136228471b49f58756181a4f9c72b11821f5c5c487db123e0b12459c55d0795169e5c28e2d0e6e079c2d347d793e622ca27dcd4509f603fc3eb49f3918216ac23949f19ba623322c4cb830fde1624142492995262b0454148eb8e6a0e24121489d9c86238a43fc87f03ba390c44e487f9252390c44d482b8d4220aa436c7eb0f6d1ee628e87b890731f943db416b90da2e1454d816a8d6f0f347e9459d9c4a38ea233ca9b08cd133e76f83e111d505ae4d6851d10fe05ac2ce41cd971a278c55c84ce8227044c5c487c3103615bc33b8502836b0b7c0e6415182a206d2183cdcb170e2e146db83068c7b116c4f440a78b72029a13dc27b0c7a1ada293c52717191bb62b78502844f290c52286ec843b2e3441c8227043a0bc24f4c7c30b590946128879c93c30a144efc8210f392776413879c891312245c249db968e2e3a4ecc7c30e89272614986490b0e1de231cc7e50b1e074a2edc7130a89149e3448b8d148a278c2934425971e126c0b342a7891a10920adc15b0bb50a3614682a686ab3d0c1aa8f448897209c14941cd90ce22e2004c44b0011071e0e387ed17320734160428f9716024c242828e89e72e0c31c89c909e527465128c311441255e33c86ba929f255c4a784f2939f25dc7a243078d5a0c1a2d6c5750c1508d655286790469122628e850687e72e0c4eb858f0fa50fb65528a1a824304841f683f30b59052e244814a939b0a143908534938b311c44941d59dce231c0ea8ef485eb14b417a830a8f032e0c4ea80ba8eeb23041e280ec82eb1dd40ba876c887b2e1428e843c80c301ac030805f0f022e1a4d3cb8703662ed40da40a7814e2e32239cb891c0611ca34fc68b0fc619243bb40038a02000c15a46958c5a0fba051ca0b0d3d02665c380a30b0e2c8c348853f0d2a0a4c2dc88391479020e04180990a2d266e5568abd0cf925ae16a896a932f0b9c37e47838f06025c0794897988e225a417c39b06f620ba4c4c32717151d165c485750e89255619384bf1319239e33c8a950475193e7918f3d0b2e16642cf89970c9d075646381d511ce3bca404c21710123d3a498c4bf05be1d3a490cb8f124211d2491c16302c21db244cc7e30f6d1d3e193874e881b2e1c29b8ac5081900a6035802911951e764d388988dc306043704317862e0cac5c24177834205dc18543018602377406387551b6e36d45ee8dde89432e3459384a082af055c5c3478b92620c1a349c7db12a90656349819489470e7c4eb8843086d0e8625183a0830f061c3c54787894626220b5c16b17091a1609a8684829316f43ce412d825a05223b8cb8f064e12fc237444d9396113213bc2770f0d1c963b88b86839f073c5c641cb83c2072a270c9e709c114ee4f3853a8a1b14345c440bb81762e0a1cac3b90e49))) (q (ReplayFast.packedGroup 6 0xc208cc49b07c9029e0538b8c82232e2458386dc821b270c32340f988ea300c21540f583021e42074c5ab05d1038e4dd82b481c3273c7a140b587820eea058c385048502462bc857b0f363baa040c6a10e9d012e3af8b82803300646a180ff0fb621fc4618b830b5e1822016c73f055e2e344f18396804738ec4be8e250626380a00ccb4d005a351407f87db10fe230c00c8db7004636dc00c802d1a8a03fc3ed887f170a230c5c684c1009634bc1958d5b1ab2194c09589f70fc61a4404040239b921344011855b0d5627dc3f18b8d0cb21d342d9835e81032e343a685b70b6600ec2a5404b805a351407f87db10fe230c00c804b01222e34562872b13ae210c3f18691164620fc11b80b110ce23544e6858d12261de40ee8080816303143fe8b8a812324545c54081898a2e22025cdb7005a351407f87db10fe2e1407a8091005a351407f87db10fe230c034839f1b6e2e1400c872b0f86012c1cf80f5018a198c3eb83b705b60db4260404b9a5e0cac6ad8d590ca61f8c3ab804b010102465c481e112ba0244697832b1ab63564095865313ed02461cf80c501d102065c686910fc61f0c55c872b124e16dc2d9803b164608aa025c2190442043a016c019171a2e140168b8700960604443404b8fca16bc3958081005a0b1443f88c3068234bc3f285af170e07747218e191136252c7028e0d1c4238dc35c804b003e00144fb845b0a5a068a040cb890f861eda025cb8504a61e1402485a6805b0064016872b0c2a2e3201acac50f4500b63fa81dd12962e2200cc0191b6e2e140168d2f06821f6c43f88c30fc6012c0168d2f06821f6c395801910fe230c3f1895d1c86226c6db84d5006a02040488b85123a1c3c5c487cd03ba189c2688dc902fe2d1c5608b41076e163c088404b9a8a096418b84d11ab635640958dc90ca605fc4fb87d70e9a0004070402f86821342016c019170a00d40258019016200b40178b4d09821ff45c540b1816203fc6a287e5129502c63ed887f13e6000438a88c28097390c5a6889b009605fc4f980b11712077470c8e05158206a43ed895d1c1a03e471089d71c6e1ae435280e481630b1443f88c301fe02c46a2404b970e372402540b1868216bc6978e431136004400c80810e5603140588b891c0a07740fc8e0d1c32388441c8e37098217fc2fd86b90d4a0ef409040b18b5e1cac3e18838809736dc3aa8dd3170a2e240ee81a9127500d639580351712012c3ed891f0589012e5a680350032390c44d847303ca012c0408b8b064e20aa025cb891c86226c6db872b1a5e1f0c1a087db10fe11cc4618221123a351412c84d11b9201a413187e30e620e7c08740359c86226c00c8081012236dc5c2872b03ba078470c8b4d073e1a8401a81e100320204350895d0e9e2e2a01acd2f06821f6c26a887f11861f8c5a3895d009600b42de88f5076e1a4c3a68857055a15cc42d80ed1c42189c24b8e3709a238b47178dc903ce01a42238311016a092c12280e3006a064a025c1e101021a841cf8223171500660588119171238140fc81191712390c44d80b101fe35140ee87e5068216bc70c8e051a5e0434048872b107217fc2f685fb042a03145c2825303c2077c71686b90d4a15c439b81e703d2012c37e801900860654450404b818a0a0c1db812107120a2c02542159c6e388470682c50a6e275423541f99c86226c07f8d45068216bc0ee8e191a5e07840ef872b0e6a20e42ff85fb03520b147068e211c6e1ae4352812083530d0469780ff1a8a1cac2d788390bda1f9429b81a38b1e06764ea8630832b1bec0ce412190c62a4c1344119816203fc6a2872b0f8616bc41c411585b203ca061c3b501d902c60868db70fb621fc46180b11b92134401181151a8a096408c829501861aac2ad89f70fc6033c3a685b30cfd030e2608b4d01861ff45c541198fb61f5c43f88c31b6e02c46e484d100461aac2ad89f700021c5208ac7db10fe230c6db80b11b92134401186ab0ab627dc395891c807f237446d8277007e156207ac00f002e1f5a073c6b90d4a1122067c2e505ce1f5a058c7db10fe230c05887e31c3202445c2872b01ce045402b85bd0eae033c721874d0d26095c4f9889b1712388400b83311c6e38b439b81e701ea1cd4145872e81eb230c3f185bd0e9a2e2470c86931c4238dc71681e903ce1a9435c8e2f0e5625741988b410eae1f3412b80f506c202b44d140f59052218c2ac8195105a1cfc32080f4822b039c3ed887f016204340488e43113604541938b8a822b1f6c461847303c22d344ae81df06da218c2ae86a1022a14d42c6867e822b1f6c23988c316822cdc4ae87e3168e04441938b8a8223218c3958be301da1c0c1da81d30eda1b342d2869d10de236c33640f9922a2e2a074c6a10cc6162a073c7db10fe230c0588e19021a275c1cf8e43113603a43f1872b0e9a18a407340e99c0a38347108e370d721a9407240e790c624bc3bf80e70d9a1dda073c8630c82039c21b883b0d3e1d2a073c83510c6232a072c863125d03862db85b30e9102e6431866081631f6c43f8b850d5a008c461810d012236dc39581dd093605841318b8904421f0c48e8d45169a07e439587db03ba2e2443f88c3169a24743e1822104c6078c5c286ad0046043404880c50222045405c84390352068c0f880e901ce0394070819d027e) (q (ReplayFast.packedGroup 6 0xb5c1db838905a217f416a8b4d06e6275c2d28b8d093624245a387bd0e6a0b2c4338b8b065e021c06a816102e202dc351866a82e3022439a8b8b065e2e1443382cb05aa16945c6849b05ae0edc48487bd07120b442fe8b4d06e6275c06a8b83168e2e2423783c301361584227817100d6252c0b0826f035a1a8c33541718e6a2e2c1978b830b5e1e0206acb83170e1fac29b8171093d02de06a80b707bd02265a389090b4a2e3424d85d705ae0edc1c482d10bfa0b542d28b8d0936242423783c3169a0dcc4eb8b3710ce169c54a8aad157a11d423087350f8219e4473836d011201f404281db03f6164c5c180f10c761f4a044c4610cf2288c3e085ed0e2612c4044825f07c6145c5c1859305e917b638988f08baf2e240b28b8a8b8f2e0c07885af0c760ea22d3c46f078612b22d2c2d513c62adc4a9458b88c22be423a457f9652126c298457b89c607144544579920a0d3426a8571804213e22b3c21700063d322accb831a861ccc2694543919a1b7c07f453d91521b7c257453b8f921eda195c49b03ba0caa21ec7cf087913e670c88a8891f1c842e3431f88720c7a15cce2112b504665a6811881ff03fc466884b1002229a08cc2b91b962d1c5c7811910662e0c389891c85732d1c5c781191066350c23d8dd309f20ae4466884b0d5a14f215cc4f90572390c5a38b8f023220cc6a1847b098a15ac40a88e3082e14ec5a38b8f023220cc5c187e50e261f0424787b68a772e146db853a8a7b36d4453453b8d5a14d645388ae89f32d1c5c7811910662e0c5c3871312390ffe23d8dd31096064c6db88a685732d1c5c781191066350c23d84c707fe372c5a38119171e20cc15c8b8287ff374c466884b114e36d46db86ad03250ae63f5894a82330ae408c84c707fe134208cc95d168e2e3c5a681191c860ae40908e030a210d7e23588af1b6e13e41af8db48a5711ec28ac42d1a8904862b4812087ff11ec6a18d450eaa36dc6da8dcb07fe3722246c4c5098e15ac08e848c8a230e245c5809305f20bbc4d1433788f60cda285cf0310b91416781887889f73c0c2bf44f79e0221e2048c7af012113be3d78eec89c31eb404844db8f5a3bb226bce39102d135671c889a86030c0470844d18602384a005c3010015031e0638e10898f031c70944c5818e002a18bc31709ad12be18b84da88d70c5c707434186821352232c3410acd03fe07f84d487bb04e42574365832e0d920b8c17107b903a60748b8e8547275c151402980ca00a2221c775171d0e861d0878a81eb03d45c3426984d22e1a12cc18304b1044e098811287e70e7c1f9412d82661a1208dc11b02590ca6066832887530ea45c1422d8ca208b207cc0f9171d076623282c482b707640ad442990be1382206c8650a690ae615c87e512950ae65c18d4501fe159c15c87db03262d1c5c784290a3a1f0454d840d0b6618343608956881b2d1c5c78b4d10c614d4560840d0cfd10a638e87ab09ee2d34560867f081b1b3c5c541199c8616f40628b831a8603fc2b380c7081a03146a180ff170616f44ae8b47171e046415c87db0fd61f043ad886d10261cac42f8739171a17dc2128b8a823303146a180ff0ace031c06480cb1c8625745a38b8f08d6384c40a84ed11c6008c4be8e0308522e3c2fb8119171510a65c68b8f171610a427a440d9c32103438987e5102a238c221860d0fb510a62228886829710a40a544b590d2242c29d44af8d9219cc35d448f8b5e2e0a090c56b0241123647188148243048440a444f958212a21ffc5af0f921fac4ea88550f6e1c7438d83ff089e20ec36c447b81fe159a239c3b90dc1047670c84ed0b39023e08e808f01e111ae0058e130ad5110e7098e250d5110be29586e2885b1f944a5442b860238140058e110ad5103670c800b0ada15ac2768e051c210f965c387eb08190ef6263893c87773b7c77381d687672e141b080250f720a4a194c329085d0e9e29e8b8486e30b7c1b841cb8026072a1cbcb8704de058c4d0426d9712024c2428396801309b41d38008872f2e240ef876a84030b541de41478ae2000a024cb890402094c0a38287076601221c9c9c3131e0dca1c1c3ef112e1122107cb87158a083a01ac035170d09ee13d810486232e1c22381610622098c034899e86eb0da47df8fcb12ba21ca1b6c051009e141a0f3c1e7171d05be0b7842c86cb2e243b2876286c709bc3bb43618a3a166a1afc6ad170d0d5e40e864486a31e645c6434396822cdc1fe4331922e2e3a195c485097e0ee423d43138ab61c2c45041a9971606a44604311970e01a422384ee860b2e3415688028583278c25642b39f7e3cec2cb8f530b321ec41a18795042e195c7a686af0a010ac658b8504855f284c44a42a9954a1972151c58f12bd0a3e57c892085170fbc1fd8ac50a5e175a140c03f1286114a13fc2e512ea157213ec35706a21fb213bc48d04aa0e0c158426b85aa12fc20c426980d2123a12cc3c70c31095e39581dd123a2e22125c86705be1ce2122cb85154a1454283423796522c5c0b3422d84fe09f413582810c960a8a115cb890f9e12ba110cb85152a0b020e8c04d03a108564cf82ce83f30f1c1e284fe83d32e3c24d895d03ba05920f3c3b9084906a61c9828e833b024c08fc11f0093012407841958a6e06720c9cb871b9213e44f8412192fa238a018ca931042) (ReplayFast.packedGroup 6 0x54621c8b8f064206fc0dd83b9064e11cc42d842106f61834407847880eb19b40228b47171e1b4403580750fca2e0c3f387d9008a2d1c5c787c3169a1b3c0a882e505ce26e43a28b8d1646210c5498ab7093a149c4d48b370d5105465c787e517062e341938ab710b6270c1c287e7171a127459b87a913e902d62ba89e9033e03ca03ac3c3171a2adc2098409169a2d0459b87a9072e1c1c1d58324808b2d1c80a8b8f0cda1ab41f08f2f0da2372c310847b1ba6150c268800b04de1f0c0358fe7110e2e347df8b4d16822cdc7ac8e43008a0e547d486a3155a232403e8edf02c20f2408e848d1fa613b43f287d911c615f45c180e1061a05fc42a82fd1d96070432c8f1b0a6901167218b4d1eb22cdc5a088871f7e2e3454988631fce2d1c5c78327202a19b41f08f2f0da2372c310847b1ba6150c268806b1f521f943ec8b8300ea12a4171811d091a238c1c380451d961844270827d0c4211ec72186d11b96374c2a18b47110e2e345a68b41166e01d425482e3091a134408e88e3008a3b2c27086111e5e3ea43ec87e517060e1c2768f591f7e2a4c4318fe7171e0c9c80a866d0d5a0f84005826f0f8601ac05a89b9090a03b40f081f309fe05fc24984970faa0bf476f81b9037a07044d988231e360d2415a8659134624fc6db8019017a229c35c8561115e053c14f815084fb380c70689251da613bc1b6827d1dbe1ae41418452861b2e3c1df901507c2175c7018e0d124a203449f85810b32195c3ca87b11ea23cec4268f1a85072c04285427d970609bc223807d061a181c42841518e5a0bb2022c6210da2372c23d8dd30a863cbc5a38e431f521f643f28b8300ea221c5c68b4d16822cdc25482e3091a134408e88e3070e38642768f591fce2e3c19390150cda1ab41f0826f0f8601ac1c088550e8e0bbc4dc82cb1c061d1476f8e0d0afa2494406893f04fa01140be815105fa06f40e082b50cb216046db8599114e3c6c454884d09c63cec76a8f5107761ec479188e8808b1f0c3a28283097201144df854484fb26e45c783270da209bc035816708e20a3c24b84810dba12e40be815d0a3e0bf409f880f0a061bc413e83530ac112e627f828306e60a5c4eb867f0a5202e21c3c4a9169a3d6459b8b41110e3efc5c68fe7202a2e3c1f087c30022005c76584e10c220e1c0a788dd1162114c0708edf1602208c25c893f0b02166432b87950f623d4479d884d1e350e1e7658b4d1eb22cdc5a08a9310c60c9c1f0879d105a281c2b98f1b1faa3b7c10d88230d72213400c864f0a3a0e1c2fd848503e6270c1a246118952221c5c68a9310c62e3c19387c309ea0a3c3a2850b0dba1e7441380a3052615bc294867e85c71f945c18a9310c62e3c19387c3047e0ba43a8898d0962142c506879d12121d1a03ac7e517061f647d48e43169a3d6459b8b41110e3efc5c68fe7168e2e3c19390150cda0f8479786d11b96188423d8dd30a86134413787c300d61a8c55688c900fa038476f8161061a047424688e30afa0b8c1c088550e8e0bbc00b873509fe26e470187451c1a2494406893f0b0216643088055008a07c403a46119e5e020c28486570f2a1ec47a88f3b109a3c6a171c8c91dbe2ab40708fbf171a40541f08f2f1d96208c49f8f1b0b02184417185991e7624947a88e0d0f62380c3ca80ed0d6e195a03acf1b0696213403a8f3b0a121bd2285c7c307fa19a425885750cee0fba171c8c91dbe3cbc7658ed31dce3c6c2858f3b05c51ae6765879d1da6281c7738f1b1faa231c285864e8ca32e3c193816708e2124c24089b30ca1181e5c1839f0d42033435c4325947e290419383c5078e02c430389c30c96216c4554017802e005439a83248d87231c28246c1936e236c449469388721a4a35cc055021d1aae4e8846113611aa64db81048d3f17f4487465192de0dca308c8ad119219421c3ce031c1a24947698ee70f860e1c46386dd16021842171cf2f155a22b40708ef51ea20b8a339c6730a010c8624b83a306411866406861886bb3d0c1ae8f448cc33b4c330469387b60b3a342c8af120914d66db853505d919ce38080e08c4335143108d428cdb2e1433c84268cd7220c2a946698f8603cc1a1466189de076a0a8c1b902a1193e78d864e803b007401340b7816e2e121c3c7c31c061d147068387124a240a05bc679016d193632689e88cb319e44b946519dea3b7c43e46498a4200e2322c7e705b118c64678b8e8c4f26b454989a88297217c0a5461f8772228a2b3c5671f61186642687290a15035606a802180420d3230acb891c0a15e2306c49709262e62039c0930eb101760de805d00e517fe08e8e0512f917ee53a8a65112517b64ec8b888baf2e3c46089108b4b1cac38989111711155e4028284893f16f41b74141801e16ac0a0446f93aa1b0a013c361004d0ffe25f824281af1f9406b428f88c20a3a0a5c8210aad012e5c185370296012a1f1c2d512710f7e7e98a5b1fa909ae211826a86db24fc0d684fa868316bc3df890085eb2e2c3f689b3048f0d4c1a4421581921d720c9c089032636da0fdcdc907fd076e426850b035b1e6c77341718ee6091c3b740b7970a2a942444089868223344258801005d01f610a8b86809f0b442fe82d7076e1cd4484838901122e1402780b700fa02140ed82530b262e0c3f285c681ab2e24276834c816f))))) (q (q (q (ReplayFast.packedGroup 6 0x19e41228aa500f2255419387f9105a2084039881b046507f625b82e282a72e2c03c849d171a1c4c5c28aa50cf21f044aa8327065612c430983a702a607f42258b8d087219e44aa832706560c8c3b483ec85a7275446942b387c2237c470891b05d90a065c5849d05020e14193844d05662e340d38843156e10da159c32700f20cbc0628b4d136a1d045a3428185be0e141b8874f0e3d07be433886110b501e603c842d1705075659181d50d2901e624e8b4d09862e2c1c28371018a01e419387fd029e11341f34079969a01e40f7842d170507be16f84c3018a0e7c1118b8a80f32e2c4318b8d00f207bc5c187e50b1e275426187130f8616bc3e9861b0bc617a42f7838305a61df45c780f3076a0ee419380ec83df2d343e1849d05aa1c4c0a487fe80f301e424e41c79e363c8c2c88f3702660aca03cca77166e2d045398b4707d22e34261866d0302218c549899708720c841dc80c5169a1c4c5c58327070a096c3ff837f089a101c17285d70f861d14274835308c22c04618828f099211e424981c7033601e44da89ab105a27443ce83ef03de0a021a9c7130a160d4c34e85df008a1d32274c7c30e8a1c4c32c84e90a3a2c04360803d01721c0437f8b9a83b31f0c78d8e431c0636dc3aa80c7023a238c2e283e11dbe3b2c2768e190ad215b419e857d04361c4c3a28591099e3b4c49281d91c19164679d85970b323c6c7df8f230c9e264c79b85090f62018c47244e989d217e41a945439f5222da1f4cb4d093a1b3c5c5426b8b2216647df826a85bb0ee44f18441055a0b741f4882d0a8517ee4d684488be7390c4924401836210040b1826f0e45070e0e182a88b9b1aac51141a38a5a18d40d142b99c3213b415c4009893200222e5c5cd0b9600c2119c9e304650d4e2f6835282d716ec0b542f1906e236417845dd91da1fba0a0c3c7028117167658edf07c221f22a2ced3099d150e52389d087ef238446f891b07ed1506130843284b7108412d4535966e114a298c8490f3914a64e1838110be1f1a282c10513a10716358870b03890a0e2d78139050506b627b81ad0a090f7e6ad86531ab101de03b83df1735145e3f78838802f005c2eb44b99dbe203425c41d79daa3b9c0eb44e787c2139a268ce2f0f1a38b2158cb8f13ca0ac225cc3e1109912765c78b46838b201c0e243ad915e390c49241a99716077c1d681a8891b131c011889c85db1e8407182ec890f1ec480a888e81af035c5c14243952a090a23ac9ab0e69013e1df83c1009d086621c83b90431107e3898148879b290451f863e87931f04552867904750eee5c68ab709390e1e242878e84d7405431b42438f82255a119cb850f8219e4309823284771fc411d88f08433060413541b7834e01143e1806b02c219b41c381b9043216bc2dd85b70b66090c5c1846917162d1c4a98439016e17d40a881b6870f19b454981a702c2126c1c385af0b6e16cc5c1846904c6090c5c5886315060ee45a38770870f01143a64375813e260c3c18516845f1e0c117424380d61a8c36a807c809f013c1214233970a2a5433c88e704650d4e2a28448864b0b2c124414f86a616cc2db85bb0b7a0c940228713164618b40ea8b8b064e069c01d88630d062a4c14289fd10420a4c4e8814f14521e743b088b886a7011438987c30f6d0c965c58713034e0dd45a385af170616ec2de804506a6218c55b88b907721b3c25281e70bea0c921bac0450f861eda186c725109d0b8e5c789e508aa0ac215ac06b02c61b340d8427d920a035205bc181016d04364d6810c834f069c5c78b46834f069c5c684bf110d085e6e98542834f069c33241f1942228543ce41d5964617ca0d3c713171a221c33681810d5a218c4f18a9317160c9c1f08b4d1eb23c6c02287c31f5227f415a8edf168e405418685bd0b5e1d846a28e431d960b8c1e283c70812104c05881a71a5e09f41a981af0892140419b85750a86085c6db851d03e2180417f81d50b890b8e2de8863171a278c5498327110e0114171832505ca0b9c4dc86830bda1d2c1f789de842f3ef45c682391e5e11ec26284c70ad60cf42be821b0b0216642cf846b082e238c411884d1e763d443d887951f963f7c2a084771fb63f1c7d882171e9a3cdc79188c71dce3b4c3c386d71b950d4e4f18a93090e29144fd874a864b218c5498327034e0dac22486550aea0c9419388870f8621ac4aa84850a8e0d0a192cb230c590c3602287c30f6d0b8e5c681bd099206fa15acb8d110e01143e184a50f6d0a0e09d863c84fb053c44441f18f8619620eac06b0d8a070402041bf826a04e430741bd971a210c55b853103de0bea0dcc72b0f6d043e40787ed092a11d206dc82d00e502567068095115d033e4b3873a812b380c01780731a5d0116389804480eb1c4c022c04512b901567e98fd500ee296c3254045971619b435683e11e5e1b446e5800b0c4211ec6e9854309a215ac13787c300d62d1c5c79015064e01140c080750872177420f83b905fa01f404a8e19023a06f40e084ed0fca0ad432c8b831b6e0c8445388af1c42256c1b38b4d1eb21b3c76584e102a20b7c17282e70aba3b7c27f89b910461944701893f019e015445485811da6390c0f8810f09c63b9c0ea80db0a9a14144078f251e7611e44c98f370d260f343d88f4d1f7e3f4c1c782170b3e0dd42a9854f1e35) (ReplayFast.packedGroup 6 0xe3c11f42158f42038c19c415d82ba085212dcedf00a2025211fcfa9038d025679780950cf61ec41c78f23047d09661f084f6848b0f8449f423f9f52071a119cecb1e5e3b7c25782bd09c6156c2a680e31061071e7978fbf1e6e068c3d885e70b4608b40e340ab8156129a116cfbf171a3f7c7f08fd31faa1abc7e383f90acd018e78d8b8b0dd226147a18f4500c6153c1ac857b0a99039656080e48453210c23742258dbe27c20e3c177038d0856054810a801703fc36f800a83ff160433d8599090d07660bb8fdf038f042c2b180a8837f3b7c1f0857c836f0df47ee41b38aaa3f720d8c3691f9906ae3ca85a083473cf47a941899e7616520bec4c50ad905e6262856a82ef40542b2415da02a0892054d0150151012e0258b8682af0f0c30f403b8076155a020c0410801054e098848e829f004c10a413d827a0f720a6c4bb064105263e7865880e701cc5c5411b810e0c5a08cc42104ed043e0ef825881b721dc08d40bf8e3202fa04ac6190971021e044846a80eb119c5c2404f956e1c4201ec7e50b5e068a00bc2d7002d00ae5c287c110c60bdc3f18641158218b405c40239e863d14280897f0079002e19b88cc800b00144438b4d010e002c6e5802313da1c52005c713004627bc4f6800b0f86145a005c00b09da00ac76f8005093a2e2c19387190cbe008c53a8a6b13d640541e18f591e363efc5c6866d0d5a3f9c5c18d4508f63cbc6e988cd098e013c11f82e9036e390c70189090d3a3ea47068ecb0565013e0058d4508f619b43568dd3119a131c2b5871917063cbc01583e11dbe008c53a8a6b16822cdc7ac8f1b1f7e047402789ed13de1d2c389849d0a221d3403a85eb0d3a11a42b78668809f3b2c2bb857d043600144f689ef0e9627ac80a866d1fce390c3a688e30fb201d42e2869d1e76237447088df01c2246c3d085428047008c015c49d17160c9c1c28719010e191a011c49d0982008c6db8755098a3b7c002849d17160c9c1c28f1b0cda1ab41f089530d462b046e582c5098e15ac04a8e430056350c45388af082e238c1b3857d0436350c4538005093a19b47218b8d02c2126c7ac8b8b064e3c6c3568fe7168e021c80a84510cbe3ea470180b304fa12e40278ecb1da6133c79781c6812b008c002895315820b146e58b471f520252027c327070a0b5c02780e880572e340b0849b04c60cbc42d807d016600ac2d585a9168e0ba204ac005093a40546db8755098e0474262856b07c23b7c7ac8f1b1fce3cbc06d8b8b070a001424e8327010e3cbc32f84ed1b6e1d54263811d1c320f8476f8f591e3619b43568fe702321444177857d1c060254721821b0be60ae425c81c703ae138c04d88a881b73b2c2bb857d0436036c00c889d1da612e426781c681b740540028b8b171a3f9c48881d88137145445340878f86107a03cc6a30365008e0028b41166e2d1c54a86790f8212745c58327070a2e343368863089e12a425e86a3004606dc0f48079171a05845c58327131a0a3c2fb83bf03ca197c2d58753005606c40e0865880f31fc450e882d1042053c4c083c909620d2c28d825f0d761c1401e8977138e08b2011c005089e12a43518863097a2d0459b8a950cf21f0424e8b8b064e0e14336871302920dcc32f89d70046146c35d815f029a1c1408780870382146c580803d08c22e2c1938b8d00f2026c3604087930228744168073069612c44bb822d0cf9008e3898a950cf212745c58327070a036c7d48b8b070a001424e83270f821c4c0a4837313ae12a43518863097a113c5a08b371602054c002849d17160c9c5c6828f08c21f0438981491c32372c00584ed0ada218c1f08b47202a2a5433c8f591e363efc33686ad1fce3cbc0118b8b064e197c1c282eb0a220b44177891b068a01bc4d580970ea603cc44281588047147435d8065010e14ac01141539706163c37740db8792036c50e414f8f56178440d410f9706163c185409b85de11d2011cecb1dbe374c46684c7091a008c1b385c51046138479d893f116d021e7e98fd507ee0aba03cc17d02ba1dea032c5010dfe19ca028cecb0a89001600284bf0939001624e817908820b7c0bb8b8b070a054c1e18281170601e40a783c5078e0c9c34f85fd09560de41768b4907320e7402881810cc6096c22285ab021e026c1618593061611fc1f5826f134e055c11480050b162a4c0df845a80a30a045c18b8b070a05e416f832702a60f141e385fd09561a7c0bb814f078601e45c287c10cf22ce455282f3010e0624032803900a2141a043cb43170a19e43e083c517160f0c5c184450b56021c16185cd0b2607fc51f8a410c7e0c2a0bcc17702f2053c24e4179850205dc26f8b8282ef054c5c683b90939054e5a3823310860a045c58b8f064e01e41198a9313c625540df814f02a61c6c38e89bd103a2e0c4ea8ab711ae0fbc2c2817682a70a045c58b8f064e091403c823302a62a4c33182dd13c627f44aa81bf10d612140a78b4113c6218c5c189d5156e235c46e88df11b60fbc2c2830b02f207dc3e2827b0c7e2c440d5417782ee257a176c5c3093d0b765c782dd01d109161408b8f0466053c26f8b82846712745c6807917160c9c0a98281170608cc331830501d22d1a119cb8d036e10e4208884514e607f64ea843682a7054c5c287c10cf2091455281fd02a62e2c1c28b850f82)) (q (ReplayFast.packedGroup 6 0x218c5498075050600f4128418b9706098c27f807d00be062c04f86810e2608ba15eca93171a27f40d389a5057a117c3ee810513a21734410865a857b216c55b81b4823b2adc0ea884311a1013e03a8713166e2d1c3e184c115262e2c193804f078629d44f789ed08e213d449b871508c22e1c02289a508d215bc2a380a30c8a1e72027ca93009e01d42768d2f08ca38640be8ecb1c860cf43e184c1085a2e0c5a68b8b064e2d1c15e8927170e372c11284c7023a238c2708a931f5235143898f591fce0a3c4888e0309e238344928ed309de0db417689c31e36216c3308867014e2a0c128859907be134c29e84e309ba3c8c55b8170809f013c5c642ed952626a216cc15504a10af6549871316822cdc5a387c30b6616dc4318a83057a013c5c642bd95260a3c48884f104a2146415e89b70ba6266c2a341698b3605a414942bd9126224416c8821126509462ea8293104e0942110c2210579080e08982028297052c206845708aa13ac4e642b38f862e0c48385af13ba0aae46c83ef08b616b2145cb230d221f8c4e4427f958a210c42c8687078608dc29c424f958a210c0968209081a0a2c149824f05e2279c2e789491282206c3a5862a849f2b14421812d051616e41498789128e0bc211acf2f03fd089e341874a83fb11f424a80f882ab14640b48155112d07e621e8b84838b12940d3845e838715bc22e41a58f7206ba0d1c2351709062e2d4842482e33ea40e3407580ea13020afc5511011043e1ed877a81ef1e5c0d140a79e5e062203acb8b00ea2e244888b4680eb01d40af81951712043c5c58b8d10862adc44389e3125a23bc17d81bd168e059427a8499092a1024053888709ea104c55b8b4d104a1b3425180f6814f029c5c1884f03fa01ac1cb410f9716057c5c68ab70df2210c5918527120e01d45c4888713c6152c0b1810f168e0eec0ca84f5082610241e28b231086221c0c08ab710c62a4c27f843b06d626a432a8b41086e161c46d806b12be23f40d2818b034205c430587aa82df25a4224415f82be2e0c3f285af02db2e344f18ab70dd505ae1cf82df01ed057e5c6888717120e7c5a382df169a2e2c07bc4f503f2088a067c163053e23ca053c181078a0f1c08c8327171a0ca413f84ff04c611140e2805f0fda101406740a59a8a2e0c7028b891a5e0acc2bc82ed0699021e372867512e500866db80871c0a2e24010830680eb13045a38b8900ea24445c54075968e2e1428e8b89171a109c3378b8b09ea01d42de874b006210ec209888680eb2e34443816b17160c9c5a38b8909ea01d44db89c113860594209885b16522e344f180a680eb2d1c5c48b85084e19bc5c5816516521f2403a8025171a2a9428e86050c060d840af85b905260ecc07b8827014a21c440e816f0a4a05b412740a7970627545c68843170a1f24552851d0616035c05d8227014e0aac45a81c284f72e347de82390d79089e51f8a4104f6089a18bc5af10710c3e6978d43059214f20edc4db03b5018e2688062861716bc3f283f085db0c2c26941c587360bb208dc4651c0a031c6da808912fa38345c2823312b60714093811a803b2e1428e801c8617134444f416b970a1f240b543059c0a36d40448e0d170a046c1ad805c85f31a443fa842e80bb2e241a687371c0a2e242bc834d0d4a0712026c04d00b908ce702823317110bde0b9840a8467241411942ef818e05e2176c37b06f100ce2c2803285d70e7c27f822285d30f0c29142c99a5e156215ec6e904ea3ec413b8fc703660f84335427d9582103433f423392b615c426b41b7897207fa0cac195036e221c5c641b7846606545a68b8b1a5e064c5c484651c0a031c0bc897d1e362d1c0db801712b908ce43d8b86802f2e3c00b8746836f2e3c5c38ac1169a0c9c7ac8fe7090a3b7c76583e1081a2234431867f072a15dc2be85b30592086c4ae89211e5e1f8c393889d0c8214ec29f85c5003214040c4825a832b065443d8b86832b2d1c5c78b8b032a1b3c5a64195969a2d1c5c78b8b064e2e1c2068b89032a06dc19586d6836f2e1c5628b8f097e244c3f186d70b9e24443958098832b2d1c5c784bf17160c9c5c48b8d122217c442d8b8717162d1c5c784bf17122e34488872b064e0cac78d8d2f08ca381406381931c8604844be88e3037e086c2e28f2f1f7e12141dc84790fc6270c59485f11eb206240ca89c30fc610343e488990a3a2a9429485b309161d2c21a88270d1609f435d41959b6e00640288f231e6e068c3d8838f15822cdc4318a930c8214fc0ca86d30b7a161c0ba836b076a1a2c0d2874b1076257a0cacdc91a5e00bc5c387e31652386479783e11d962d1c5c78f1b1dbe38145608863152619045a0853f0da6039c28081470276161c0ba81950d3206bc1da8d450b4608cc01f8fb30d3a3f1c35f8fe11bbe06dc13b427d82ea1b22110cd2f1706351409582bc832b16143198194828f38145c48063028e1ba2032c50100ca19d4110412b82560f7c07142759fbe08e4116402184ea008413e870902350b7676f84e6835706ac2d182391f7d00860108274858b0b5417c42b990862b14297812d061e219c1b542b38af20d34269812b0f0909d670c8e21069a09d42bc419388ca064a122c80d04890abe1698b8283b33f9c0ec4225844a0222140cfe70ac509ee3f087fb173509de23b815c84bf) (q (ReplayFast.packedGroup 6 0x17c4395812710b600745c2813f170e060419384bf077210e45a38151021e03b209fcfbf1e362e1c5c4800700c212fc08b872b03ba2f8c1dc83270e06049c2f8885b003a2e147d48f5910c62a4c4e180e71c8638143568e191b9634bc6db802f1152138c2a68465044a3834710834d00a23c942a8815f1d96031c4be889d1dbe208c12c80f70f623ec40d8827505de0cf427083e1127e029c2cc81ab027e3f1c5a382771e5e08840d9413f970e060425f84390fca163c491877b02a22d1a00ec9c310c60c9c5c38439077212fc5c480070be207840ef87c90c2e14a4416801d030211cc0c8818f030e20443bd828907ae110c5a3401d90c62a4c00e804f0e95049e5c185af00c5045e0308b89000e17c40ee81df022e033e5c58b8d10862c8c5c38441097e0c9c2528127073e0bac41483c5051a033c1cf88290f922a941b0813e819f2e140c08a9313c604fc067854a827f149c4d44127971a2c8c003872b00c5045e0308b89000e2e1c2f881dd03be2f8c3958b8b013f218c1dc8441097e0c9c252870300c601d61cf82eb105215cc15689630521018e4318a9317060c2c3f2858f13aa20e431c846d089101865c78b46800734bc79b8002809f2e14337842680830aac169403984120b8a003c0070939000e374812b0006134c031400780ea2e2c19380070982010403a8b8b064e001c33b83c300720ee45c68a450fe21ef459481bc80832d1c23884f508c2176a01cc3c300ea2e2c19380070f8613045a38a93110e2e34488828f0e261b9a004c1330276211a003cb4700ea2e2c1938041009e13040cc8b8d0012001c03081170012010402784c100ea2e2c193819900c22e34003803910860f0c1e383c509fe0ae4209836b0876027c09d89e9034205cc4af8b29125a1ef40b44117931a059c27a823714f613040cc8ac1081a2e3442180750f86093c096813b0aea27a40d081730d1a257c4b0871d13a608442bf8b370755027e2068b8d0412093c149885f0e420874178881b0ade25144a684d880c301d4260804f00822e2c19381990012001c01c8b8d10862e1c0d3806102ce055403a87c3000e0024027804109822e2c1938199170e069c0308b8d046e13d44c6803910860b9409382830aea27a4326819f034205cc248895f027e275c0a0855d09fe027c08b4155956e10dc25189d310522cdc53b89f50afd049e43383ef156e1a72030c075171613040278041064e0664004803900c20f1c1e284ff170e069c5c6884306d629cc21b40618826013a01ccb8d170610fc5c381a709bd001e020804f098201d45c5832703322e3400488430f861eac2d985b70b9e00e41048ac10e42093c2ba8061098201d45c5832703322e342d985b70b9e08244e688210e421ea43d585bd10861f0c209836b08760fd43e388db166e2d04533841508060d0c2e5803113a203cc2908105032e1bdc0034061931a059c27a85470a0615fc1a181f0807301d45c5804f0b7a0c9c2dd85af170620bc0d18009008213040cc8b8d03fa1f0c5c380b7034e00e45c380410b5e2e0c03a804f09822e2c1938199034e16ec5c680610826013a030c97914e6128a01cc98d10d6059c27a848109321fb401c8b8d0b5e2e0c3d585bd0f86219c03089c10726174c1d284a301e60fec13283fc80c3219c5c687b30c3a1f0c2ba861301e619e417f8521080e0d9201cc979156e128a004c041009e13045c5832705be1f7c0b5839f1052071403a8041009e13045c5832703322e34004820903f20b7c0b5839f10521f7c3e183c3078e0f14428892b09fe26644c88995096a05540938293043a2ca407c833f0d0211140c2829500c200e40c58284838b13d4260807503322e344c68169026e04ec30e41698f862cdc5a08a6714f629dc4fa816913a2055428988210de6206c2ba81f713d1070e1418622831714840e1412793d2068417b400982d601d45c583270982013c16f87df008206645c681fd0f862e1c27e80b704c6110400480691086049c1348a93059e058c0c583c5046e29dc539852283170e7c4148851125626644d9880b02d105ae03a8b8b064e130402782df0fbe01040cc8b8d17060a0c0b587eb09960a4c0c58075171a0f0c53389fc8317263430e416b97060a0c5c5832709820b7c3ef8b8d0f862e1c0b582df0f862e1c2608a9317060a0c5c583270fbe2e341e189fd038a116c14982670c16262c4a880970ade270c4e089b7057905ae4c68b4d166e2d0453b861d0c6a254430589c3136e025c2b782bc824f2a4c53b89fc81b7049c095850903fd01060278075166e2d0453d8a730082013c53b8a7b14ce2d345a380750f86130416f818b17060e7c1178b8d13fa2e2c252832702d620a42f681550525010616c8b8b064e01d4336804f14e629dc53d8a67169a2d1c38987c309820ee4488828f02ce17b41288b29092e0acc1f7864101b61a743ce8b8700d620840c08439008a1d5c32882b500821c3433342d9971a0b6453d8a670e261ea4113882103aa1e7216cc6d70776210c5c383ab034e27a447f422f83162e0c1cf804f05be29dc53d8a67169a2d1c03a87c309822e2c252832702d60a3c41485ed05b1062e2168074809f2e2c193804f168e13040c583c313c618920c5c075009e2e2c3368327168e1f0c260888712a6113c5c686a3170e109424d891107820efc14781610316) (ReplayFast.packedGroup 6 0x3cc3a585d10ba620ec105815280bb16bc5c183270f861cac1f78449004e1e744e185d3105a20843a5829b0ce215741d886b480b32e1c3e180b710c62a4c193872b0e9a018c13787d90fce01144d28057005a01641f7869d14e501663e1877d0dba044427280f3160215bc22989e0804f009c0b74057970e10e4266814d077207d40f681eb03e6077c0f085f101da04643708493083a06343f9815905ea0494306837b048d013e4f183b9131a1fc2018c677081a1f0c57c8202805f1a245918a45156e278c36d402d8aea1d0a013c8610bf500564ae849d004e005400187c31716001c39587e3169a1d5c1cf8327124e088c4bd810d166e2d042d985b705c20b6c4608a930e922084018879d0ba20452013c01500061f0c003872b0e1e2e0a00ac0030cda0054013802f0622221c5c64015802a2e340138886802b000c216802f171612745a6800715260054137874d0b6616dc1248469005a089c0da882114522742016cb871a5e11946e58225000e127426385ff113a3b2c78d802700062e2c5a6802f085a0054137874d04920b6c17087d70cc23b4c4608e03168e05e4721833d09c2086c2768e19073e1ab41938f590f863f9c39587570726218c01688a909c613747918094805b000c2168d45000e1cac697809b09a600b46db8d5b0b920cb200acb87088e01a4395807d00f6181c175801500e900be001842d170500b6697802f09a606946db4027804e19b4001402780061f0c24e8b8b000e1cac25f84a50f6e09bc0138b4d003e2e1c016806900f603d2016c007000612fc3e1872b094a1edc1378b8700d203d45c380070e5612fc1cf82df0446015c10f80cf097e01d2013c003085a2e0a00fc0030f86001c39587e30f6d00762b1815d12b9006e30a86ad0609000e5a68b8b00c2000c26086d7000601841938007171207743f181e103be2f8c395886315820e54381801b13c61a4404c81750db601d432085b88037000c003872b171201840ee87e3168e2b041ca8f2f17c60c9c3818f1b10c60f845a08b37152634bc2328e0505de3b2c721833d1eb2031c7df805d1f7e018400180070e562e240ee87e3168e0c9c560839501da124c24b8f2f17c61c0c78d806310c62d0459b8a931c32077c69784651c0a0bbc7658e43067a3d6406385f110b6270c1bd80e70f66167447184e10436006c193806310b6270c56083950e06218c54987e3013e2144353802d08920a442c3801c803706542e280a7009e11cc0a884331f52098412685990036270c3d987e3000e1cac28e87c9010e0aa4013868b02e9006e00c80511e4603dc79b87b10bce168c1168277042a006c00f805902520c7c13c816304821dda027c86315262e14012804f004d01767f3827d089e16cc2c6853b0f6e1c5c0e98db700321efc01f80891da61e744be889d09de076c50384e1127e3ea47ea81ff0a020a94070401d807e1c5a001c01d0006221c5c6400380c22e2c26080070e562e2403081dd003a221c1f08fe71a5e119470282ef1d96390c19e8b871b960894063897d113a13840f081df00ea3b7c411893f168e045c08780070e562e2403081dd003a018c431888715262e1c0f0851d0f9201740598b8700ba1ab41f08d2f08ca38141778ecb1c860cf46e58225000e0184063897d113a13843958b8903ba077c0f0801d00ea3b7c411893f1e3617140538b47110e3f9c70c8e0d1c423d644e080030b5e02940288f2301ee1ec412f40b38f661f1c44981270b6616dc3a5867f08d210d427282710d462af459b87a912e61b4c0b1803f0382161c1da877b01661d4a093cb370005045e00c805104b2029c0288f591e363c8c07b87b1071e08fa04ac0f7014e1ec41c7823e80072e1c02e86ad07c234bc2328e0505de3b2c721833d1b9608940038061018e25f444e84e10e562e240ee81df03c2007403a8edf104624fc78d85c5014e2a4c431851d0d821f245a38063110e3efc7f38e191c1a38847ac87b710722d043ec8d45014a01dc0288f2301ee1ec41c7859f02ee042c05485631fbe1a64797825b1e6e000c09582a109a6051a02ecb37000e1cac0308b8903ba077c0f08b87003a01d47218e051a5e11946e582251c1a38647108db5005e0174028851d0f921cf401283e105de3b2c19e80c712fa22742708edf104624fc78d85c5014e2a4c43186c1168e221c7f38f591682008c04a410f87c234bc2328e0505de3b2c721833d170e372c112800700c2031c4be889d09c21cac5c481dd03be078400e80751dbe208c49f8e191c1a38844318a9300c60c9c42d89c301ce0d340288259014e221c7f38f59168e3c6c79180f70f620e3c11f4063970616bc0314075864e218c3508447049201d4031ca931706018c3f2858f13aa0d0441c8b21162622043e685e508da09ca00ecb8b00c20c9c08b801d171a210c0038b8903ba2c8c11c8fbd1d962e1c69784651b96089470280c712fa227476f882305de390c19e84e107c224fc25f85f11c3238347108f590e562a4c43183bb13c6049c2938b47121a216c4e180e70f660d34280805104b2029c08786ad004e36dc01788a909c6153479280f70f620e3c2cf8f1b171a08e47de84bf1eb2057c34c8fdf04ee09ec7d985531e5e153a087cb85084e28543d34027938614743e485290e96009a00ecb8b000e2e2403081dd17c612fc1dc83270e06)))) (q (q (ReplayFast.packedGroup 6 0x34bc2328dcb044a131c701812112fa238c0df8e0d1dbe3efc70c8925101a001c01184e31152134c0958f1b036d008e76a81d7035a029c2cc869b02e1007e24d8374803b000c5c6895d17122e2c00b8b4c80372e3c5a34019864a000a00ace05170e34bc2328dcb044a38346a182c90035002e0328b848013002c0c940079dbe0912001c95d0006221c00a4003802a00b4003849d03ba00240018019158a210c09c81350d0e055c2068b8b0cee2914193804f131a216408985ce80332e1c0038003005a002424e801503ca07743e1872b00b22e1c0128181156e218c4218139026a008c5c58409088a055c014899c802b001c016849d1a5e002400187c31f7e006400e8027003e36dc0448014804f12745c683b9000e000c016800903ba1cac011c7c317162a4c193898d14ee1b9a00ec1dd0e5600c200ccfbf000e00b424e8d2f08ca00240018b871b9608945a38023002b001c3958003002a00b45a68f591fce0f8476f8e431d9634bc23281dd1c060bbc19e857d001213442468823127e1f0c7d486af1e36171405385990b3e00747ef85e70f6203dc79180510032147427286dd02220cb41218b010ade1c0437f8b410c96114c1ab4023971a0ee40ee87c30e562e2c5498327131a1b9c53b401f8a3a2a6c09e40099716008c443800303f2218c00180230012005401384bf064e001c016820903ca077421f8b83158a1f0c395801f049e15d4079819f13d216f43a580010bea16ac0c28041087601ac32482fe803f009c5a380090772007a013c0230012009c0014039968e2e3a013c40d007100265c580090cda000a004c023110e00b45c38b47171e0c9c25f80070012000c0d380271706077401185f5156e218c020c0150046210c00187c3000e1cac21b869d0946272c1f789790169009e00a84df004500260168b870302008c00189e3152627f4004806b008a0c32004c863004e2e0c5c38181087200b40b0877b168e2e3c25f8003064e001c1dc898d03ba17d40048150804f0054011884300061f0c2d7804080472e2c011849d171a2b041ca8327168e007c003802d03ba218c00187c30e56257413e844f152626342d9856f014614c200fc327005a001c12b8b8300062d345f281dd10c61f0c39585f5097e216c23c89c308c22a4c4d4801f0c2615d433880f30e960d0c4ef4023800619b45c5895d002a0f8476f8007005a12747218ecb1a5e11940ee8e0305de0cf42be8b871b960894063897d113a208c49f8f1b0b8a029c5498fa9168e0c9c0138fe700061f0c02c81e510c61cac5a68b41166e3d642cc805d171a2e1c0b08fbf0292070401183bf072a1d4c03c40238a3a1b04011898d0456081c03b8f2f03fd017600c80511e46071a004c0030f86001c39585bb0012189a013c00700061f0c016849d170e01645c6816117ca005443185f50cda2e1c0e78845171a10e41dc84bf030211cc5538b8b064e0b3c4b8806b053e0fbc01382ae80b309bc13187f7037100b65c5895d000600b402c87c304fa16cc4934059800619b45c386ad002a0f84765800309da34bc2328e1902fa372c11284c70bfe15dc003849d091a138476f8823127e00b47f387c30e563ea44438a93171a3efc5a38f1b0b8a029c02c83bf00ba1df43578677169a3d642cc859f003a3f7c2f387b101ee3c8c0288019075a1f5c28e82c902fe017c35d81c103920d8c17e405d805a2e1c35680590786254c24e800708b2000c19387c300ba001c0018015093a00b45a68f59170e1ab444383e11d9613b469784651c3205f46e58225098e17fc2bb848d09c23b7c411893f1e3617140538b471fce04cc09d82830a0206bc6a284d3075a096a02eca9310c61cac1f784490f3a270c4e089b7105a266c1a2809703e603ca02cc01507c23b2c00184ed1a5e119470c817d170e372c11284c70bfe15dc003849d091a138476f8823127e00b478d85c5014e2d1c4438fbf1f523f9c39580590efa1abc5a68f590b32167c00e8fdf0bce1ec407b8f2300a200641d6851d04860b240e487770fca3514269812b0469016600a83e11d96000c2768d2f08ca38640be8b871b96089426385ff0aee001c24e848d09c23b7c411893f005a218c78d85c5014e2d1c4438a931f523f9c02e87e50fb21f9c0228d45169a3d6402c83ef08921a744e08055155a0384135405d800600b4549801510c62d1c4438b8d1f520f8476584ed1a5e119470c817d170e372c11284c70bfe15dc003849d091a138476f8823127e3f9c193872b00ae0fbc31384490f3a3d646078f1b104e19742e281af007a029c6a2859909a60eb40288f23038d01660018015168e221c0038d2f08ca12742768b871b9608942468fe7026604ec28081af09a60eb412d402d90c6000c00a849d097e00b402c850f0fc6001c39581d510860fd44a48629158a04b4178828a80b312745c683b9097e00b43f18003064e001c395814b00ae1f8c31484bf152601743a640578bda1dfc2c380c2805b015c5a380150006001c24e8843170e1cac4318ab700c219b4016805880c3069c1dd811d11a229043ec87e70a69015e001866d093a2e340018b47000e00b424e8015171a000c5a38059000d00b62dd83270b7a16bc5c1882f0b6e16cc5c387c3016e218c549872b08d200b45c38439029a0ee42f880ed00ae1b842498540805b00b402e877d09ca) (q (ReplayFast.packedGroup 6 0x2d1c0064073968e01ca019cb470065018e5a3806280bb2d1c02e401b968e006a018cb47006100765a3801c802f2d1c00b40a7968e175a052cb470c61028e5a385a681432d1c5c7409f968e2e3a04ecb4703d1026e5a3842481332d1c4904097968e26e204acb47063902465a38164811f2d1c4884089968e1d02043cb4709e902165a3886a81072d1c5c7407d968e1ed203dcb470a9101e65a380ec80ef2d1c23c4075894202ac0504073971e12fc1148b8b066a13d40078444801b2e3c0068327171500360398b87000a2e3c25f8b4d001a2e2416a838906de032c222806280e70b545a68b8b171e1b3c3ff85bd0c1101965c1858300ca1dca038c09d00e101be5c187e5050a162415d852d0d2d01b65c185830bb21dca022c045069101a606481ca801f003c00882e70161019e19789b480cb067c1d4400d8006003400980c90401018e5c78b8b035213d2030c485064e1c0a029c0c51712094c5c58053070a067202fc4210905014e5c5838500d9011e1c280051712094c0628093023e22ec245808f0a3a158445f8286806700145c48253171e12fc02387b5088a00ca023cb8f1712021419980c912ca081410980f8800712fc0014039970a1fb401c4045817a01ca01cc433033500de09982f8800b001400c402d818e25f42ce898713e1007e5c5838500e5001e06e80eb00a5000e5a38b8b007600b41dc800305aa00645c48007064e244400f80ed03c22e141e983d90b6a25aa00fc7c9006e00b400c8b89003e24443958898806f00ec0168003170e08645c28b4d171600ec00187c900322e2400f86cf12222e0c3f2808c8067056c1db402d805a2e2c001803b169a1b3a016cb8b003e2e0c3f2816c803f00ec00185bd0b760b1200ccb8b000e007c5c780190b7a2d3401d8003056225741d7401f803216f45a6803b000612fc162401980722e2c01d8b4d0032000c367802d0076000c5a682d5064e12fc1c087e90d9e1c4c05d87c3008a1eda00cc95d003e00645c5401f97162d3401b895d00be00ec00186cf0f96007c4eb896d170e0114019401f8076000c25286cf0f96275c00f4037971600ec001805f169a1b3c5c180370e26247201bc03b169a017c00186cf059a25743e58381064e0b142528b41166e29dc533806108462e1c23982bf13ae2e1c0d382c71706000c0038037026a04dc0e189b71116141201bc0030076108c02f82cd000e16e44e8882d006e27f4003403785260a8433b85cd144600dc230844500de011c18440618076299c5c287cf0cf2122202fcb8f168d00ce09c8032804f20d4013405d897e1ff42fa81e680b3042c4ae405381b22e62028c3c30959013610682a280970d34189868501aa13e426a401b8f621a6400d400981ee002201dc887000d00ce099833a805b001c5c185af17060f94029402797062754025401f970618cc019401d90461acc3618f1b114a007c07b805c80370e3c03a40099e362292003cb47000e2e1c00e887a800f000c0038009171a006c1dc8065003a2e0c15f8b8500c22e2a00fcf2f005900265c68b8b00ca00745c18061003a21ec001800717162e3400d801d00ca048c5a687cb073a2e0c2168b89170a01442d789d701ae163c2eb806707e618ec0348e431a5e11943998d430012131c702812112fa238c6db835b003e024448887e512da1cb40ee8e191e5e3d6418d8fbf170e372c03186ad009a00ec02c8fa9004e1b0c02f405d8b32017202fc59900bd01762cf805c80eb168c0ec406986aa0d74071831903a1019600d84c0809b38b4450823d0099018e5c38dcb0d5a0c52003c01d10f6006c5c58007097e000c5c6801d17062e1c10c8b8500c31f942d787c90b4a1eda003c01d10f6001a02fc59f0cf6017601887b10216179c01e80a880b30e841de8ed5060500ae389802a80a30e4412a82a6809f00340a7404183f611ec10b403d9fbe0a0201dced509dd00c67f38176805b13ec0c4402984360622013c93f0b01008613f8b8c803f00845c240158f3e00ea003cb47003a2e0c216801d17061ccc0038e430029001e00e801f1a5e11946a18b830e6600242638dcb09a60d7c20b8027113a001a013c01b17122e2c5a6801d1706163c4ea8e051eb234bc2328d430e6600242638dcb09a60d7c20b8b871fce3b7c5c6802700361302013c9110e56077444e8e431c32203401e85af06161f945a08317061e13cc3e487cd170a36dc356893d03ae09640138e0505ba13440a18aad0171009e7928094803f34bc2328d4317061ccc00484c71b96134c1af8417170e05e4012803d0616007c5c4402586ce06fa011c121037d007e119855b0d5a228408d401d968e007c00e8b8b0036000c49a87150d9e04c413e401f803a19b400e842d1a8a2e2c5c6800312ba2d3400b85ed09da006c3a382cb1c8634bc2328b871b9608942638e03024225f447181bf1c1a3b7c16882d70d9e3f9c1938f590d5a007c2d480e91c3224940038f1b09723ea40538f2f1f7e34bc011401f970e1ab400e842d1a8a2e2c5c6800312ba2d3400b85ed0e2613b400d87470596390c69784651b9608942638e03024225f447181bf1dbe0b4416b86cf1fce0c9c7ac87c31f7e0334797801f0b561f5c70c80071e3612e47d480a7004716640e38f2303ae138c45480db09a5007e5c38b8b00362e3404185091f52007c5c386ad09da) (ReplayFast.packedGroup 6 0x2e1c2de87fd00ba0dcc43385f5171a275c560820900162e0c03384a300260f1c0c1852f108608dc54989e3131a14e43d587a5108208ea005c0050bba2e1a004c09f001a2e1400487e300221cac00587c90f6d00465c58b4d064e00ec1c2895d001200345c28a95002216f448780bf06e620644eb8ac1171a0144051808f01362ca40158b8880232574004800d170a2a545c5801100121f8c5c58b4d064e00ec1c28b37168225740068b85152a219c5388a7510b60ddc5c189d7007a2e2400f808f012220b45c68b290d22231401b87d1083607341a883cd129d004640c8b8d011e2e243e0892680172e2c193803b070a002400685bd017e2e1456084ad13de27b43a54009803a390c5c380051712372c0068db50eaa381400b8e1900762d34017802d11c62e2c193801f105a0e147ac801501662e1478d895d16822cdc05f890f06de3b7c01280ad00362e347df808f014e1cac16b8ecb07a217143e483e1107202346a287d901fe229c79786430052012c35988a500123cdc5c287a700aa002c008401d97162d341938b87000a2e2400f882d00760e1400a800d170a257405f836f015a006c5c680a705ae177c3d3401b956e0b0200bcb8b001a2e145c380051712005401d809d171a0e1419380bf156e0b0200acb87000a2d3401d80c517062e243f288630b7a00ec06580c51706005c4ae8b8b064e007c416803b012612141c28349001a2e141e18a75010e021400a8096802f25745c58327003e20b40498485070a0d24064800d170a2a545418ab7171a016404780a5014e0056031872b07a200c2008c6e9003500364ae89db17160c9c0088b87000a2e2400f882d090a00ec1c28093069200bc129826d1c0a02ac6e58fa91526390c78d80331706351443180c500a6003408f847b00823864040878500e212343218edf00460d341f0888709722e347df8f2f0052005c00e817f03523b2c3ce86b311be229400487a101c6005200ecb8b170e00141c28327001a2e24049802f04a612141a480c5023e01c400f882d003a20b4002826d0e6a26b4023401d8dfa06a421d8046802f0f845498f59002e3b2c3ce8959003900ce2d787e513b62e2c1938011170e00145c4848500760e140498349003e09b444389d5171a026439581dd169a163c01980ad0062216c06b403384a6024c1938385014e17f4021837301e203f42e3403193aa0c9c05680af06ee216c030806d0c7218bc02640118022113c4f789ed0fc624da008c95d13b62e2c193803b070a2e241368485003e00c44ed8b8b064e2e2400f882d090a00ec136895d15260e1439581e10fc600cc14a801101962d345a08b37017e1ff447588190f3a27fc5c683c308d200fc03b858d017100ce4ed8b8b17120c9c01d8385003e257446080ad169a1ff442d85bd0c1100c60438099015e2e342fe80bf11f500be5c58093090a0c9c1c28044802b0d1c79b838b006100365c481e100fe03040458485008a0122003c0051712000c5a6800d170a001c4cb8b8b064e030a003c00d170a2d340028b891706001c17282e70be202f45c58003000a2e2412984bf070a121400980a700fa01a4286807b0066016c2fe80df06e603ac03a4007970600145c4800d170a00bc0c08003169a12fc05e8015000e03ec0808103021210c420e8039083205141e280ef07fd001e003800300be0e145c5405f908600345c281bb002a12fc0018b4d170601ac05e83cb13ae00145c4825306de03242de80d101a6111403c8b2900be01cc06b872b17c618e40374007801a2e1400184bf169a2e0c03580bd079600145c484bf00062e2c1c28093090a046403d8007069101be026834880bf00145c4823104b900be001838d00bd00560068b85000600145c48181005e157c15b8b83017a02ec5a68a9313c60bcc25f80030796275c00a81dd009e2e2a00ac0b100020f143cf801500f204bc594806e816302c45c5406f818e01ba017c0051712000c25f8b4d170602f41e5840300f22ca45c18003016a210c0178b8b0a5a01341c28386816b2e0c3f2846280d700345c18b850006198c2d8806b09bd00364218003169a00145c484bf001a02d439581dd17c62c8c5c5838501260c9c32f83770fd20d2442d85bd1706035c31c804c816b00345a6800517122e2c027c4bf0006013c03ec4bf00060c9c242800f00f9003600680bb000a2e2417380b5016e004c5c540b78aba0a5c3478284816b17c417382e510ce2a9442184bf0006208421489e707a202d44628b8b070a024c2428013016e11341a4807d0bfa08344d78964818f2e0c3f2806d0b7e103a05dc0bb17062d340028b89018e0c9c5c540c78006031414a84bf1716007c32f80ad0826025a061c003097e0f8c0628b8b003e0e140498485002601ec32f881f00ce02b402283490746029c14c80dd09420d3c14e40bb800a2e2414a80bd0b8214cc5a680ba817b02d411440bb897e000c3c08b8b018a207c00987ff020e26d42f882c28027004c1938485097e077c03e40b99652126c3b9405380a6000a040c081000502de49683d4806f04dc01b405187720142006c00d000501a6034800280bf12cc02f40a99262000a00fc01f000501662fb8003800600ea01ec7c10d9500c62cf8031007a02a402c40b5866a0cc2059cdcb170e001421540ab9b962e1c0028e05060102a65a380a8801b))) (q (ReplayFast.packedGroup 3 0x2c22789ef13da1f8c49b400b801a002c3898005170e1f8c5a684bf0032218c01a8b83122a275c0ea8654801b00145c38863171a0ee4006800b0e261f8c25f8019064e0e142268629125e2d1c02b400d800a2b045c3400b800a2e1c5608005170e2d3400c800d171a01740628b830a6e1fac00584bf064e025404488b313ae009c21b400d800a2e1c0068005170e2b145a68327003212fc007838503f2031448a806703de128c02e89d700260f1c0c181e31086008411b8b410caa278c59b80e5131a14e43c483fd11b6058c36386bf020a147c3dd817b10a5003621f8b8280172d341938019097e003c1c281f9000a) (q (ReplayFast.packedGroup 2 0x3c1c284850126004c03d8b29001a12fc1938003001e01ec5948007170e00040ee824b009d00065c38ac507ca1a4415d820f000220f404b80a705d100365c6832b01321cac0f085f10fca0f3c31c88b3136a16f406b8065052620d40374005971200140058b87121e14dc2de878080172e2c0418005170e) (ReplayFast.packedGroup 1 0xa1171600245a684bf064e000c00780010152002c5c480c2800312fc0018b83000a2e0c19384bf0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008200090a000088004002000000000000010084000000400000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008200090a000088004002000000000000010084000000400000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008200090a000088004002000000000000010084000000400000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [58, 86, 91, 100, 157, 170, 183, 187, 205, 207, 212, 215, 229, 235, 251] 0x80008200090a000088004002000000000000010084000000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
