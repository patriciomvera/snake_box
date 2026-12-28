import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021e434859) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c456831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043f879) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca1d434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xc21642b849) (leaf 0xced96242))) (.fork (.fork (leaf 0x105133) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be344678c7)) (.fork (leaf 0xd619431823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2644a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c437831) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0xe21b43584d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x104147) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3344684d)) (.fork (leaf 0x1021842e851) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10613d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be35c678c7)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xc21742d855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x114a27)) (.fork (leaf 0x14622c41803) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23646a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbbd702de)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc21642a849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0xc217c2b81f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c6585b)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x102145) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a631461883)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xd219c32829) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c6786f)) (.fork (leaf 0x2022043c861) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10314b) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234467891)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0xf21d439865) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1b21642b849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x106605262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623445883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc54831) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c63867)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0xb215c2a849) (leaf 0x121892))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13625c49883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x10416f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c678cb)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2681d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x18628c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbdd742e6)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e31c61847)) (.fork (leaf 0x1b61742d853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345686d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xea1b434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722844c889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da374688cd)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c456891) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x73066)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x106a0b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ae15c29817) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e42c839) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1101c7)) (.fork (leaf 0x1b616c2984b) (leaf 0x124818))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2022043e879) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23646b859)) (.fork (leaf 0xf61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14e29451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb7d68236)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa33462845)) (.fork (leaf 0x1b21842c857) (leaf 0x122814))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3646b857)) (.fork (leaf 0xf21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xe619431823) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c434831) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15426845) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xd619c32863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14624c41803) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234466851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d432855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b21642a849) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1b43582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xea19431825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1722644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4568a9) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x105145) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc4581300)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x104131) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1021842f851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba354668c5)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x20220438841) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x1ca19422825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0xfa1d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb9d6c236)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e324638c3)) (.fork (leaf 0x1b21e42c857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10617b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x107607262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc5588f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114197) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61ec3a873) (leaf 0x139842))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c6288d)) (.fork (leaf 0x10615d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15623c45883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfa1b43584d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c457891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0xe21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe61ac32863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15224444809) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d88a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10f1ed)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2fc578ab) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1b434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e2444788b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e22c456891) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e43a859) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc658523e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e434839) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc678af)) (.fork (leaf 0x2022043f841) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1131e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11b806)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc21642b819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c434851) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19226444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6589b)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0xc21742d81d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4768e9)) (.fork (leaf 0x18622c41803) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233464851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbc5712e0)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf21642a849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1da3946686d)) (.fork (leaf 0x1021f43d83d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1b43584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c4568a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x103145) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0xee19c2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c631461883)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x14620c11803)) (.fork (leaf 0x15e2b45582b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021842f85d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1b616c2581b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x2022043c841) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10c14b) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1d432825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d439855) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb956b236)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1c5)) (.fork (leaf 0xf21642b819) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x2023846c8d1)) (.fork (leaf 0xf61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6584b)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13623c45883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1da1b435865) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023e440879)) (.fork (leaf 0x1822c457831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c53867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0xf21642b855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c43786d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1622bc568a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1a233448851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11d80a)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61b43584b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1a432825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xb5563234)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c456831) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43a869) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x11f88e)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18e31461883)) (.fork (leaf 0x1ae17c2b847) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ba35462895)) (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3346284d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1b61ec2d853) (leaf 0x124898))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043e841) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10114b) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1a432825) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c629451883) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239471865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb8569236)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21642b849) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21e434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446784f)) (.fork (leaf 0xe61ac33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11e23445883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c71867)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21642b855) (leaf 0x121812))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x10116f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1d234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbd5732e4)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61b435863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb4561234)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a23346284d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc4d82302)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a632c61883)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x101147) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3344684d)) (.fork (leaf 0x1021842e859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1da394668c5)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235464859)) (.fork (leaf 0xf61ac2582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d875) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63897)) (.fork (leaf 0x102169) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x15a29416825)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3346584d)) (.fork (leaf 0xc217c2d81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc48831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b21642b855) (leaf 0xce595242))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd619431843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c437851) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b633c668cb)) (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19224444809) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b435865) (leaf 0x110619430))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbf57723a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1b617c2d853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61bc35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66891)) (.fork (leaf 0xea1a432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0xe618c29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb6565234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622b448831) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c69853)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021e43a839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x218c4bf42cf9e8a3d1c54b42c98b0a0b22166caf90b0a155a165cd0f1a490b26184837a858f20fc523825c858b161c2a8427384e62bca161c52716050b064fc8b9313f90afe2a88b610aa909ee2c2827a857b3cc40a28f3285772d0413942b9853e045215bc85f13090ad6736841f1cdd0ace77e8eff142e286409a42b1826a207448b42ab9642043a14dce411ca90a6675a81411d6d0a5e7a882968297052c7ad429782963d62145ca0514062c12114c7050dda08a2144caab154a2c12143c9fb15f109ee24a855081832bb439180c10e4109d677e850b1dfd09be527855084db22d45b988b282973d540a58f5684d722f4516889684d3217c11e426795e6084c1204265917622f4582426390822be2130caed0e422e0438f425f89aa2d1c26b42479aae091c6ac425d915a2e54455425b90462a444e8424384ea2bca120c27115e508fe27d8b4d09f908f647989a1130d08e647d81308467052c303423184f62bca117c4950aad08b61968327025d07a619a81e884572bb433c875f0e5108a609d878b0daa1b32113c16d09e908963c58221952a29ea10fc41d083204ca10bcab9151e28dc565420d8f6607da105c7f70ff22c12104c8af172622ca101ca81174229f20fcc9bd137e04c20fbc8bf117204d20facaf30c36086c0d2827083e719e445f889883d724e40f541f19322262c58241ed87660ed409740ff81fe244c0f5c93d026907a6198812e83cf046408d813283bf0ec41d7812e83bb2bc411f8b35047503fe48780ff122507661d0839d025d075e1d283a3025d074e1be8383026507467bb8f8682ef05dc6dc41cf82ee36da0e6c1771b69072e0bb8db2838b05dc6d84105820a334a0e1c10519a107060828cce837f041466641bd820a332a0afc15f198906ee0af8cc28373057c66041b782be32fa0dac15f197905a60b48ca6836705a465241b182d2328a0d7c169194106b60b48c9e835705e462741a982f231320d1c179189506760bc8c48833701dc616417382e630720ccc173183505d60ba8c0e82f705d4606415b97fe05ec0ad8bf0832b05ec5f6419192fe2e644c1418f95f22abc41f89f4831b026c0c4c48302150616195855a83070eac09741818eb61b6c393417f82721a8c474869e82fb372c4208dcc82ef36b40008dae82e332a43718caa82df042c00f811082d3326c09d8c9c82bf32e465d81598dde2bc40b78af882af32a45978caa82ab335466b8153832a1c2c5764105998e04fc664400b801631dc643400b82fa04140bc8c5102c2310c0bb8c3302e6308c0ab815502b2057c0b4815300163e147c18bb28017002c5e0415382a62f3a0b4c16917b1057e0af8be682b305645fb415582aa301a0abc171182904160bc816100ee05cc0ba8c6318ca314c62a8c4f187e310461a8c2f183a303c082815b02ae2fbc5f88beb17be01ec5ee410597fe04145fc417d98ce31d20bdc17b17b604dc5ee417b82ae2f7a0bccc45027a311a0b0c07702ee30c203bc17902f605840ad81571802300c5fd8bef17e22fac5ef807717b905ee0ba8c1082f305cc60f417782ee05d40b88c1282ef05cc61041759812000c6054173982e04e460c417182aa0584602415582b205545fa415982be05645f2415f82d2057c5eb416982d205c47c18f81176105c60058bbe82d3054c5e6416182aa056c5f9415582b205545f1415982be05645ea415f82be05847c08f7f175d05860058bbc82bf054c5e5415b82aa055c5f0415582b205545e9415982b2056c7bf8f7d1759056e0058bba82b3054c5e4415782aa2f440ab81591ef63de45d4415980162eda0abc153178905560aa81571efa3dec5d5415780162ee20aacbc702a72b9c5e1400b95c62ed2004c00916de002a0a6c00916da002a0a5c00916d6002a0a2c00916d2002a0a0c00916ba002a003c009168a002a002c005162a001a09fc0051626001a09ec0051622001a001c005161e001a000c001161a000a09dc0011616000a09cc0011612000a09bc001160e000a09acae915ca2c02099cae715c62bfa098cae515d22bf2097cae315ce2bea096c00b15be0022095c00b15b60022094c00b15b20022093c00b15a60022091c9ab0015042642b8006820f2154003410190a6001a07fc851000d03d6427800681d3213400340e19092001a06fc847000d0376380800681b71bec00340d98df2001a060c6f7000d02c63658002815f1aec00340ad8d72001a055c6b7000d02a635a8006814f1acc00340a58d5e001a051c69d0005028634c8002813f1a5c001408d8d1a001a045c68b000d02263378002810719b4001407f8cd6000a03dc669000501de333800280eb001c332800480e7001c331800480e3001c330800480df001c32f800480db001c32e800480d7001c32d800480d3000c328800080cf000c327800080cb17fc00440638b3e0022030c3230009017e18f800480bb0c6c002405b862e001202cc3150009015e166800080ab0afc004404382f2001201ac175000900ce0a08000806302c4002402f815e0012016c0ad000900ae05480048053029c0024027814a0012012c0a10009008e04f8004804301a4002401f80b6001200ec02f0001006e0028021000d0066002801f000d005e002801d000d00560028019000d004e00080170005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x36fc0be8dce86d30dc46ee41c586d237aa0bbcd8f02ed06be6c681ae833b362c0ce41699b0e0662003c435038a001c6c281691b29001e0038da2886b35bc219cd5b0863351c215cd33084f348c211cd0d037b33e40dac15519cd06b6647817a82ab0d940aa81bd036a32b464681ac82ab055466c436598f20d8662b8c68813b2fac04e41d197d202720d5c1d103560d847b641ab83563dd20e8c1d106ca0d847b5436583563dca15ec2bd1e5e0d9479242bd857a3ce21bac3751e5a0d947914375857a3cda1afc35f1e560d94790435f857a3cd20e7c1cf06ce3aca0e7c2991d8107360e683671d61073614c8ebe8397072c1b38eac83970a6475d41c18382072c0be8dd683970dc46f241c186d237ca0dfc1bf038205f46ea41c186e2378a0dfc3691be106e60dc81bf02fa374a0dfc3711bc106e61b48dee836f06dc0dc817d1ba106e61b88dde836f0da46f6417782ee06dc0b48d9c836f001c6d541af839e06bc0b48d9a835f001c6d4419d839a06740b48d98833b001c6d34199839606640b48d968333001c6d24195832a07040ba8cb1037106560aa8cdc82f705ec0df81b7035e32ba0bdc15519b502760ce809d06be06640bd819506e910863728aee883f12b457c84a3136a2bda20bcf27054e3ca2209c9b90db21e2c1dd44118002219c41b8810880b2bcc0c98160869f1d6c1a7440395f2179c139435380020d4a200c139016a025403c43ff8272026403c414f95ee14240a742d180020b6c24c82d087fb04e403e839900f1089e5578af91562089c578418183022bb211acaf109d613c411a43fb952626dc53d43f9881e2d3420843f788262c8c20642ab8556044a114c9bf045102ce09e80b287eb13d457c43f38f562bba1f8c7a915dd0fbe3948aec87db000440843eb828a29521f4c9d315ed0f9e4fb8af887cb27d457c43df93fa2be21eec14d0c690f6e00082d087b3000c3494141828226b21eac4d115ed050e09d814287a704fc38143d1827201e207cc0f915d503c60788aea81e703cc57540f781ee2baa1e7c137006d0c960028324879b136457b43cb899e2bda1e4c4d515ed0f1e2698af6878b13fc57c43c189fa2be21dfc4fb15f10ef60a285a68393072457643bb82761b3211dc23b15e108de11b8af08773275c57b43b78e4a2bb21dac71f15d90ece3938aec87631c8457643ad93b22bda1d4c7a715dd09e64e78af684ef09dc57941b184f22bca004c0090c7d068e28685131605011e023867b15d905d60d881751926322c644812115d505d60d18aeb18ce31ac0ba8c53017a31520e3c1c715d9034619b833d025d033606880cd025d0e8e154804f02150e8668487631a15096e12d8af6873f1284097439d8012185c31f439b826e2184340867086eb0dd45fe42cf859e3d2a1c8c2cf1e91068e0d18c8086bf0d7c614409d813a30e21c7caf101360aa41ad438d9046266c487438b9046245a1c2ce1d070a387a1c4ce6d127e39ba1c3c76f040e04d41c1c005026505a66c981691b210e066b38d451a990dfe70e88c11c3d03be57580f1164e03ba1a5c001072a0d4a153ca490b122be2139c30909fd06a60fb834b0269066e2ac8b4f0aa105e633b889482d30a9c579416195e60a04139415f843a086c097415795ee12742b384d0820b04dc33840fd91d2239409840d7821e2c8c08a40778836105c581400b82ae0dfc082815f02e632dc0b481a90336002c03b816102f2325c64c8c6701fa314c6448c2501ae2baa07ecc2d18820e046298c8901fa30d21c0cc4f187a31346308c7118ee320a0cdc19b18ba319c63741a998ce06a46388c85001632621bfc15519c1055e67a8cf306fe338c0ab8ce486ff05cc65981bb038606ce0aa8cde82e706cc1bf81a3190a05cc0d48c7286ff32540d18c7718fd068e0b98c6718dd05d60ad8c5882e7056c0cd8c5e82b7068c1bf838102e605d41ba815a87030d7c615437f813a30ea1bacbf90d062fea003cd9f000e36821b8cdd9000a376a1b4cde710d637a21b3cea9090e3a9a1b2c36515ee3c7c5198f1c86cb3c742b58f1e86c33d9c0a68f6883573dbc0048f708353066c63081ab013a058461f419b83520d841af819a86c3027461e435f984a2bbc61386a682ab0554579417d9b9a05f457c830b1b950d6e11a8af086b31b843d3409d986a027461b4355827a04ca1a9c303066e0b421a8c8e7062d0d3e375875481bf2bdc07480df139d0d2e40e889c8693225c44e867901be04d21a3caef0dc22bbc54987fb0f590d163d68aee867f1b843d6432f9dfa148477f432d9dfa144477f432786421ed413243238f4a2bba190c7b90f7a07da18fcd571ab21f04577431d9cda39bc4a94183874e060a0c2c5850309016e204805b081d0c6e3918aec8633054c5794317952226bc54143158ac215b4581427195e6083c0d28621053e09c2189c16b04690c4628385090265030e05f80c3025d0c3e25984b1025d0c3646988db02690bfe411898f11ce2a4448742fb8ba212742e342f593a22bda179cefd14163bfa12fc94f12aa04d20a7c14f04bd0bc62ac8b510aa50bbe57c83010a0e13fc59984f882cb2bc40b2824b046d0bb64cf89a516090bae180842908150ba66ab82511ab10b9e3be8779160908e647e823885c7218c098403980722baa144c28913fd0b4e47d82d285bf3d342fb8f4e85a7) (ReplayFast.packedGroup 6 0x14409742638616098a29ec8370a7916e64888b8d122516de05d81108b6b2bb41f78b7b063506862c781a10aa116ce3538aee8b6312d422681308b5f2bcc0cf829d036116b6579829f017209da2d5c09d02e205541d082ca8b4f15c40c985a58aa62d942aa45a395e60a040c982308b4321944c7897e8b3f2bc410a829d0461166642e88610261146e505851b15f1113657b8a9110360bd2005c171089a167c67b859d0b32002a2cfc195001516760f78ce28b373b0c20f8ec482e332a42cd8ca9195616740b88aee8b3b0544576459b95ee1084655409d813a2baa2ccc17502e5061e57980b90546061a2cbc3a119c916562c283f48b270a140e883a88b23289c512813489af135c57b4419860210641fb43df9916048464440e981d20f7a2c4c457089d160640c82f4813f027c03d813081930324063897e8a77263c29d456b80a200ec1e740f5820e03d448843d994660f621f9caed14621b8413043d98ad62bda06cc3a901b20fca173c2e707b103a607483e48aef17242e3457595e60a040c982428a4307dc290457383ee04d440f889c8a3f147c44e456f854e22ba299c8bf0a65158e2f485c68abb2bb43ad86db03022dc41f7454f89de0f022a6c55f160513de579829d09ed14263ad8134847f2be40b18509047d144e2e9823287e32bbc1f88b7907e5056e633815a81e3011c07841d18502144c577409d83a2011c04e454b9bfa38422a4cd090eee342a2a3cefd144e3bfa0f7cd0903de342a217ce6d085e39ba2a2cedd1de1150e04d810a8a8334243b78d0a84bf0a8c12140a79cda097c73740a5814e029448940a9815e02a4489434595de1b6c3fb83448157245c055890e8a7f0c1c1fa453d902e0fb229dc825011914e61078211025d14de04780b28a6b22bc5c888b08a6719e451c84e8830f2bcc1408187048514c668487691a1514be74b899b1d3114166dd88251b7913be28284ee8a5b208c4ed4527850609fc58143bb8d9e0eea290c1350352207428fcb711135144e3708aec867f0a045768285067e2bba288c6a701e11436577828505020d1436d8aec81b7036c1a2450b8b22002227fce651cf513f673d8e8e89f70ce426f44f995e60a8c27bc19f048113d62c2855a89e70a7c133408b8762022c1d944f196f20c6a277c503160513ae382870902610d2669c8d4c84df22fc035806d04da19fc4578a4f04de156c0c98aed14720d22274c897171a2262273ca3115d913963528918820b19d408242b19046023644a808d113903fe07f81eb0d4a0ac2271c19305e315a417844e1833e154226fc19f0b1e1542149caf304fe0a4c13b438f95e217cc0b6838e89bb1a9422144db875202a41a243ad95ee13141d644d995ee15c457686e1146a0ee21c6ca9f0719135e36f8a2704f1135615385851155134e0d281a70305134623c80bb089d0b061608af88937126c24c812e899f1a8c54f84439046110a266c13503ee20cc45a43ad95ee0eb41dc881f0dbe04d2080c3b902020bd2265c9b1136604c2264c81907d9131e35283f3015e244a208c9b1082113165038a090269130e20f8495094e2bdc5498a7a8823206c208439f893e0e7a16cc2d907b5130618383da897f0b741ed44bd81a611e422744bb910e223417a44b9807a06841e744b786820d0c09744b5936e26e409844af936e12b641a83ec894b39ec73e82b51cc2390c7264443931e243a0c2c567092a061210bcaf90a0a177c1e2414d932605343fc8216887b2bac07c8b1f01e505ae57c85f302d60fd221dced91de5072e7648e9d039510e67398e86886f06dc73144359c92398a219ce491cb910c67118e388857001c70644279bf238320e2cdf91c2505a60b481c4884735746b843879a6a35221bacd351a9d06d60da8d24817f02fc680437199d234021b4c0bf19f50d966748cfa86c308b421e8e74845b06dc21d8e5e836f06dc21c8e4a836f066421b8e3a833305f41b88e2482fb001c1b48e0e800f05f40cc81b7000e370a0bec17d1bf506661168199086a3622116c1bd086635ca0dec1bd0862357a0dec1bd0856352a0dec1bd084e34da0dec1b50846349a0dac155037a34420aac0bf036a33f205fc1ad02aa33aa01bc00f001a04dc028822d006d01e609c80bf00fa084403c417b8ed207fc1c340878bf2021a0adc15b18f605ec1b28c90835b056c0d6836118f90b3e1ba82ce857b0af422144a386ea110a249cef91e19124677d8f0a891f3be4785448d9da23b9a245ced11dc9120674981ce88ef39a474044739cd639fa237ce691cfd11b67208e5688d7386471744699c3638ba233ce1b1c6111860e08e0482ef35f40bb445f9afe05da22ecd551ad111466968d408017002c68e444d8016346a0adc44d02b6316a226cc5718d906ae7af81aa83873d740d541bb9ebe3d8a0d9cf5d1ec505ce0b98d04832b05cc681400b82e6002c6834175832a33b20b9c44d0366070c0dd817502e632d2226c19519e1111e0ca8cee83573d840d5414b9ea6052a167cf43059d110e7a082ce87233cfc1c8443f9e7a0e4215ecf1b05790dd678c82bc86cf3c541ba435f9e220d7a0e7cea5039d073675181cc85333a8414c83671d5d0a6614c8ebc887b396c21dce47087338dc21bce2106e3382c1b4c17d1bed07066e481c0837f371c0df41b99b8a06e20e2cdc1036d05f600381c506d2))) (q (q (ReplayFast.packedGroup 6 0x26c14c43d5833a35846ba4361872a04ba14cc40916ae102a0b8c6a50269024610f8419081e0244099410d804204320a4c14907a902762e5829902e2141404e83611d1906762e5819c82d3172c0b441af8b9606ba22fc5cb08bd05de2e5817682fb172c0be442b8b9610aa0ccc5cb03310fe604d83f902de087a339c2150a5d19c62f98af086270c4c1078af0882f105c099456f8b0a15ba337c0b90242044217cc39505f20f6a336c40f081a121c13188b48cd72bcc14e82408beb026c30e450182da14022f3c5e70bea2a0228dca9511c229f2110c8e7044113a621780a700060c420d4c1f7035219e427445198a32146c09946398cfe18e2334c5bb15dd199e2b881930aa516be57985af165213da332cd090efe342a331ce1d11a2387a330cd631a620e1a32fc8690d0222aa32ecaf907ca2e8c1f343b387de2dc41d9415182a22bba1d4caef0d461e341d442b7931e0ada2dacaed0ebe19cc2da403595e20a7c11d803506b5196e14f835a8b2b165457c43f595f205b41fa42b793420ada32cc08f0229195e3c5878d02610c3670e830d1c3d043e23e8051079e039c08745cb9b060a346c041738b9605cc32a8cfe82e705cc68b46559a12342c59f8cf68ca738d471988ea85eb2bbc54983a881632bdc370882304f22e8c17a40a3814602c4098453d889e116c2298b0289eb129c27a4197832e14f21f4caeb08c6011407743b995ee0fa45c783b88ca311e40b741ef99ca0dc45768d131a2a07bc67b836485772bcc15d824289e713cc579464f95da1d6c36e83b289f7188427d445d88ba35146a8463b95ee2a4c17a448d842616b2245c0110026060c181847508111206240848c839f073c24641b9839e122a0cec19d037106560ca8d168b9705cc68c448d8b961232305c5cb1dc5070614c8e731d1906fe0df85050382381a2efc1bf1c05173e0df8e0085330a642e741cd9d220732146c5df051a2baa2efcaed0ff62bba29bc06d0c75006e00d85368b630344097839f0c1515ae2d88af6898f131c577453d816e15aa1d8c85d0a790a16140828503a20ec226cc56709b112be47b84ae8b372a444d78a7a89730cd425c449989320c1c25f4517866212a42cd439b91f6177a1a9c67707350cb677e8eff065a145a16ec49f072a0b741a941b183622bca06ac21101aa0eac1ff441191ca10420a9c21502a60902042c5b315c602121b8c44706e119363128a7e8c97023c08841dd83ba2bc2324c29f15e1044e5578a82821b044c595810c8c8f2a5453f4645895212ac0974643955e080a320c1e90c7f159c2a9463d9d1e073231dcaf7098a1b7c1f446398ebe1d520eec29f03b90eee37383ba8ac7084c2b1463788fa113a065c0cb019e04ba05ec0bd15d518d60888b1b022518ce240848a8c630bcc57c462f82aa06d416581ef19ed04560888b1d022918b673b862b8b9e3a2c14c45098ebe1422314c58715f113f627e81cc8c4f09d41598af88c4738744608e1e887338745aa8e1e839710e40e542e390ca0b8a30fcaa315dd187614f811080bf017c09946199a9a358230acaf90b0e0efc5a683c0835b2bac63381ac8c270ba41238b028a6f079c29b460f95ee1b7417a460d91e223d4098400d834e003419a803d0c0d068e08e811f0346079a2a6c5650a9916865778a950d4a0c8a169c98f11ce1684169813085f70e5c2f582fa836306c459482408c170c0c1ca84be8c132abc18b4607825e030c1e74605890e05ba28bc51716050e6e384839a86272bc42f98312865f032c04b42c39dfa3bfc19782c287a3355c2dd8d58840b2bb414081c8840308041028b0282a305443718aec812f025c1e840b5816a02dc09746038b963b821facaf90b0e0fd21e0caf90b0e0f0228cc51914162be2300c10b164e04322ffc40f169210320b3c16706b517f602682aa838f2bb42b881c68bf7000c2148132838f01140e345f9952a0ea22f4c83b07d917864d082c68bbf26dc264458193be276a264c8630991063e523818e88432bdc09884b50b0105460a8842115ed016e2ed816f00b604ca083c37f1c4d023644e808d020e04d210ac21515e1176e08c8091022116265798621018e15d2103c393018e11d42c441ff9a12342c0ff820702651766241809b0811175e08e811f1605166e1ca830705b10ff604c83fc8a5f189430d8a7a835b0f7c0d64417827e04d2167c417059d120629784808397166c29781ca86bf105c1af42998a5e0a62223c171088d05a62828168800f05c4282809d000e384a0dcc505037106f60b8809d037a35da0dfc505037d11862828460832b05c40ca417582e205d205fc09d02e202fa0b9c17102e506de04e850502e206dc72e417d82e2141404e817c885702740b88505085508b604e850502e208b20ccc09d02e214140cc8e3886d302740b883688ba702740b881bd1ae106d60b8809d036905560b8809d02a906b60b8809d0359056e0b8809d02b511460058450886f05c4282809d086d128e20b84a2857b105c15e4367882e0d9a246c59b0919122e2cd848a839b14bc0e641cf8a5e3a540e745cf8b363b322e5c59b1d9d11fe2f7858308fe0ab430a8008807f2bac08d803f01f117160978183060e10222e0c1a5034e04ba2dfc5571676156a2dec3811a6234e22ddc7bf0f7604d2143caf9026a131441982868617120c088810f012e) (ReplayFast.packedGroup 6 0xe8457646f3842a19ac578440f881e121c45540b181622bda378ca310d4d179654884b514f511ee23d85e507391bbe14d846e8ad728c42b54197832e04ba1acc6a306b103f607e80aa876f1d7c1db460f952a03fa046c82315221a9c0468677096a183a058ca9f0161096e51886e104b502c657b8a3101611ba654a86d48daf2bdc51886d71372096a1e0caf902da0f02304c8e10c1105e643281788a7714ec08746e787b2156a087c0ff03d6043a371c05305521b8a1b3cf0f06cd058e0b183c081fb2e6c47480fd05c605e2372c98f05c6261232cc1190cb11b8e24180588dbf11d422746d9893a156a1d8c9bd07611b5653f8ba714f51b4e08c864a8c6b173c31a46af835a1aba368c04f022d1a2e5758c670d151b1e71581988d5f0dc43654205840a2bb2353c8231129199e4e48894843b02e42ba421b9c120dfc35941ab880a086c10e81e90ccd052e0a581aa8cfb17ac0ef85c6899707dc265419d9a8a06720dfc1af037d19ee35286ae815702ac0468916812f0d0404b84b6839b39dc0e64637817618da336c5df1c29139673c81cc8433086420044cb8cfe22c2264c93d09c9070e26584c9026106ce0d981c28bbb1bac1f34005800a1772331c6830ea919860ad83648c6b38542a0ce2b064d0e3634483f50cc6109c1e8842280c3018417e840a81f303e4079843d0b660e32236ce671cf5117e23c83a3813618d2066c0cd07450cee09f81e6821f2dd448a40059a8a2bc42a080050cc10316062833b021d0036008800f001906fe22f81be82ef05dc0df446188be11820ddc17708c1052e0a581ba8367052c0d94199833211b22fec1991ca50c9e0cc8e50832b0654193417382e60c9a0d7cd7b035d083668a820c8bef17dc57843ff8a720ffa29bc5ff0cd910ae2158aec895b237c256427d842609f2017c02f15f112362468af285f3107c3128558803701c429b40198032006a147c28d051d0b5616a82f887771c141dd4499872a1262051c089014505a633d81688a47148c29281e687970f2c57b45b78bae16da1edc11b0bf9041633e810485ef0bdc1ed445188a205a2343c6c71df913f673384fc837b3514343419d837a067234dc8bf0cfe22da18fcd571ab20c7c35342cb85960dd233dcd3108a107860f181e101ad07be0f7820c87eb38a41fa4619842a0e3a002c2cb000a18640ff4601903a253c33d43cd95ee0f3459683c686db262c4cf898686ab1a944aa85b885673bf477f82b30a5614a41aa428786da1802125cd571ab2092c34d407380ea01bc03982868a8335146b086610a820f42127cd571ab20f44127824b0705074e6ab8d59049e092c0e946cf8c163bd21e5c3c916c60f2a2a0c541059510b6131829882c32bcc0618160820f041c1fa44259cda39bc212842d16051b366bc81ae8a333bf428c8efe8d97344c10646c9853e08c2344ce2707e90816022820486fb0d9416542019cda39bc344842d084a0802192c37d06491b1e25c8efe812f033404b46c5859634ea20bc2cb070d0e467368e6f085e105a14bc391052d1b0e6ff8e10882f255420b46c19cc21afe71383f51c991af66ba819c8d770b2c69d8d4c8d73026c01a46b78cae088235ac09b0745180618183da897314a429581328863208c54880aa88571d6c36e83b68643013c05b84b882fb0c840be405981361802010c487134204440f3802100b2102a02fc42b00be10c41c28df48d67109c21846b1902e17a2054caef0d4a02a41f846af927a16e21accaef153e0d62356cd570d3a3562324caf3042a192412046ab853e034c120465b8cb62bc2353c7b716090fbe576875b0db60fba350c5d701ad165e67b83690b2d12b640d84ac8d371a740994689885e04cc329ce6d085239ba2cbc2cb0b2e172a2fdce6d1cde10bc2fd80a6862f17dc2f583168bbb355c6b0457788f2150a0aec5dd0aed00e601c815c8c5f10ac21845d3942e04d214ac2950485173646e89a1130910fe21f82968b9317242e68b028b971a6c344862e813b194c34d8689013916ae34d86890b5510c63298430800f1a6c34485cb000d06f6344869b037911b6329846c8537194c14d40bf8d1202fa0dbc6530d121a6c2e581b688571a2434d842a845b194c34d86890b9608b21b4c68906d11146344869b0ba506d6344869b03690556344815482b71a240ad42cb8d360b2a21bc69b08a1002e34d800b1a5a350a16fc6530d361a242e5843682970b7c0a5429785be0a5a1fac6531c790c9e34d8d2a841b1a6c69441998ca638fa0bec327041a09920aec049079d050e0ae814280bf1a6c329868902fa10c421c8198805f17cc1fa4021805e008402f469f904619ea323c8e70c8d10e621c8e0885bf0b7c57843819aa60e0206dc0dd01b51a761278af08d37347c10a8d208b7b35146a885bc8d33180c77a469790ce21a4098469595e60a7c06582768083118c0204423884605a203cc099073201e21ffc12f0186077c1ff404180820d72349c39f0b82154a348cd5704963562347c2810b3d18661278d311ab234e430c427d853e064c14080b90c3609f2346caf30c4216ba345c68918ee0f7c0aa460d87b215521f6c1310c1a0fb20d6c1ad0d13314c05e8c548d0f34ec6a68660842b0854579465b8136196a342c5cf1c2919ee4c789168ceb159c24e85be882f10a44a784168a0b0c242f985d88833)) (q (ReplayFast.packedGroup 6 0x2c69f845c840331dc1ef80be83fb002c22e8d311a7907ee10081fb03fa10921d9c3b315d916c65238638831f1bb40c7454984ca2c1451f88b489ef07dc28f440b8a92199429042ab88ae13da02ec2fd00ba102a02dcaf101360a7c27c805a809304cc0f38049055516ae05c829f0cb10cbe05c83da80372bdc54989af065e04d45c7801a85f718ec17d45978172079c15c44278c76129c2e343f58d120fd421c84268b13116431b456980021702266c1f70412291c33f84cc8ac705cc0d6844689330d0424c42078c42081a2a9c28d04ed14fe0d986250295122603a8668855b39b44a58e6e811f0a7c2c284890bde0e72016c64b011e00b2004c2ad001114ee08d804d022d148e0c982ba86f733dc1d084fa86f316f4366425d8d060de412e428b8af6160c581416782ce0e1a086c10d06f50a2657c828b0511145641f8a470cbd11a66a28d4c82bf0e5c097815f0521119e233846908723852009c48301360c0c0094365835a0d92287c5710aad001600286bc89f733fc36544f98d722bc227bc09709a10bde54985f315f226bc17b4497892e158a271c14d04c9135623c85f4817b02f446e82b687072bc42f5865a85ef17dc2f58a8085af1a441c183d083f307e4052414785ae0bda0a1c1470285068e0d1850f0a2a175a0bdcd0b1a12355c6ac86ad0f7e05ea265c3190aa112ae29f8af888f7030c15d443d8636108a044ce110d12022470f431b8d5a0c6a117c567045d1026473859a859b107c4d782cc880b17cc2e2440395f21614253840287df19dc37843ed8ace1b6218dc3d115e2000c348813280df01bc0358aed0a1219e418d42a18542162c23d43dd943217721c6c68300a2178211bc0d10aa10096012802d805a08da1bbc5230bad0d4e14183dc85e304c441a83ec80b30a7c02c403b807610f20b1c39714f5035e57c84950b0e08fc177816303ce012e02580d6858f28c40604287890a0e72142c5690de9091612882328227263c35340c1848a2bda052caaf02262e2453c40898d120e344638e1c81070de41bb406795e223cc0528af310d226840338625130e263a033c8f315d62bcc05c8067053e168c576867715de291c0418af710d220fc4d08137036209dc18c81a5051a1a0416383ef116e07dc20283fd0b61020e579829f017223cc4d785a315de2bb454986771462020c0d8827706320a12041c61b0c4a044a034ca310509019e5798aeb155e08541098aef00ce1894323406795e62abc1a98af715de083c108829f10d220fc4d088f3026e02e410e8aed148e10245238af3053e087405c813704222abc1a98af7073e2bbc29c820f11e6026c0528869107e268414682570c82019c57981370a72268419b84aa80cf0afc258806715da19dc060808901060bc2033c4cb03ee019c1ca840480cf04dc1cf886913420a1c033806900fe1b92143c8ab0b620a1c41288dd131e14ea265c8b7116a1a0c1bb440985760c640cf8681058e22dc1a781f70b62101654a867a86ef0ddc085435388122bba052c0a512f62bc4579829f06a62bb42c48aea85e320fc4558aaf09aa0d4c3758aed031e197420f82f115ed029647989a1131e21a44c4807f01122bac52389a111e6262405e8af30c4220fc55788b7115622fc45c8339080a107c4d784fb15ee138c576834f026a081c0f58935014a2a54577440586722bcc3108aaf11e610140cf84f909be1bcc2654405955e23cc27b833915e6188441f89a1155e23cc10a840515da0d3c09a8207127a24d40528b8915dd13de5428a9515dd132e2e18a7889571a04163433d817a08c20d0c33d03410aa6255855083cb0aa402981e482d72be4184816a82cf06b40b344b38b56172c57643ad86120eb2225c6dd144e276a224c683053e042a204ca93135e10320cac1951a1205cc0ba8ce519c62cf4685424184822bca0dac1b50e010f160da862a877f01b426543b1936217a21d2c8df0d6108661d28218802f23b41d84015802e00540ff43ad8be6102a1a1caf30a7213da04bc34306822bcc29c84410892111422582710136025c34a861d01c62baa1bec09b0ca10cbe57b89af15260eb2183c5670b7d0b1636a8a7b15f2107c16242d1935e044a0b3c59706f900c6578829d02cd00ae57c83c5166a0efa011c02b004608da013c031004e08da120c29f0a720902148c07d065d0a3e18382d0840b2bb42b88204810f0a3c0438290843301f410c435986b22bba009c0130022077c2f5840889630f642a94161896212cc2e1816086fb33dc5768ce307420df2388c57b0b06175a2f4c8190bd1103610a82130405047e131883f0819044608f847102211c3e35183f08c77186c579462b8e021af2046c98f15ee2a44518869f086202320abcaf705b6055a0b1caf902660c440b145f99cf218aa126c5f915dd03be5758463007a03ba05ac0b5025e013c06b42458dc218ea0cbc0d1032d05260a48af680330064122824d1605136e26d80db02691c365778a9f075212d2385c85f03511c1e0ac835a8e072bac293843c87ef0e5418383f68c9b186c32644158be61052380c1ad088e33fc36581bc8dff2be418384a9005d1bf622b86368df7319c0b446f98b6601f42dc45999dd2278c77544ad8b3212b2228cd4508a11bde20f849d14f90da663b83df06d11bd624a85870ab1086e6fa821a899f23a426741ff83fe) (ReplayFast.packedGroup 6 0x182e00b86b68c070ca46a645ff8c5a0e221bac97712d613320bdc42302f605a2165c2cb074205ec672837485e70bcc57b45e988aa18f22e1c5c31da5115615a846c86d7076422a844e8383189457941b78b1e067c1b5409d813a06dc72182b5038102160678084885f05cc1c3436f9a1218f40fd84fe86d7034415f410b86de0dac085437d8136020a0ffc42f03fd041e0838e4c8553069415441ff8ca607fa069c29f01a60df22eace090c1d173e4e586668b8709d4318412581360b0c238861d010e0494343449989321702193c2f1064d167647d83fa89370f742de402795f2126c0974025850a14fa011c023004e009214ac27f0529147631e8e610859142e579820f0cd50ef628e83bc86eb0dd41ea43cd8b3a06b21e3c62d043610d2133caf30172186c0cf82a304ce2bc2086c4850a1502ee05d810c87670f341d983c68b3b167427d406b9cc201ac35f40bf82b6167405f43b5808e0ed229ac285036511de76e8476845b38241bf846a813b08b473c809c838339dc0e044918c161242251c603092111de3018ef688bb399c73e443f9cca11da216ce651cf90e1e1c3845c8017002c22e43919e76128a15ecf3b05790a1679d843e825b14d4216411f8bfe047a016c02d15e101d603a812c819b160c1c84011802203320c5c18b05090c8e1918aee8b1b173c578412b8d562bca014c0e30051049e09581268103184404040098be20022102c20515f10dd61948374831f063c57c4329835a0ca22b2cc7719c6056c5768c670d16170a05fc0bf0d95141e26285e90269119614d8472816f15e405b441d87b2156205ac1a3016910662af857f0ab10e761d4813086a7163414340818aca175423283528033020420e8018872317b41ce431d8ace0f642fe42e7892a17cc180850708310656005845d1a620652156c31d055a0e4433c88bf05cd18ae6fa8e0906fe18d22fec98f0e1512ae51683ea894b22fc44f40899a8a382472c835f082e37f40448e110b12399425240cd813611e4066443d887a086a207ce090cda17f208fc11f081d10b610488b1090e10b224dc49b095518a629c838e82c7239c0b141079bfe3844083460f86fe18ba1c9c39308f20242186cd590912355a035c06b00da0c322fec37f0a8116e6211821a87731a8c47185b882030ee408084da86471eec36d83228bdf2abc28d45e9903e276a165c2cb088d177e1fa8e4c8b2b33fc2ca435f9a8a0d7a2a1c4870a85024e36280928bbb1a242c445d391c2183a2e1c01506523532049cd451a9a024c0d7401587aa005422340b39bfa02ca1afc6c50b8505be36282ca8167158c0b740939a62105a012caf101261a7401280b2852f0a5c787835e803701b403880750035173e109803487cf21741f344699a6234e423445cb9ab21e5457745c786fe1aca2e1cd4d088d0ece0a883b281ff237407f40b785ca0d72024c0b7009112ce6fe84b280570c0401545258cd20fc2280ca31084107166ff81c486c30e641b04277883e26bc314819a84bf2bcc05c825e84632bcc1188b3b04ed12be07580e706b90a1e2f8828688732bac2eb80b90e0510662c3850087cf20642574327835a0dec67242ed861217cc2418418849333dc176416f8a820c9c21c8e10821b11f41ed4087813605ba042c0510319015612485250a2500a60148055010e021204ccaf90612161424a81c707ce0c4457980990906013404d810c81332be41848585092a05ac0e383e706222bcc19b80d10132120c14f80cb02dd0bee10982fa860f12542c2832b060d0f9e57585ab15e5046e2438475130d012e08d804a877f29ec10a838e841b2be41f383bf0ba506b60d686cb041a19541b244479a62111c6a284168b2b1b2c2ce815a860b105c2ce8370840b12a41828594838f2be42c2802a8087081402181c683a30a340e883228a5b28c42964009890a00220c4c053031112b6411898f113910de4d088f512690ec6256813082b7056c365820d0caa1982176c4d119fe08341bd8ce50cc10b5e5768ce307421aba0f7c3290d8a0e846724141886e07ba057c387076211742de82d6815b1ed405680af0f7a2c141768140817f134405f43279c5a0c9a2c4ce2d0bf90666716819888cf177c23345638bbe385a291c5cf08cd12ce2e78e16835f358c0d744479ac61af20cac1951a790f760ca8d3e80170654005417382e634f21d8c1731a7d0e1e0b9800a86eb12cc1ba437189660e1a194c4b31a7506b60d6837085e306b4223415b82b60dc20feca31076104b603881fc8253188426986de824f04a4093812d04ca217c28f41b58d2e0bc20cec1b50339063e4df818e840f0ce410341dd95e2026c0ee42ab86521622152c39305550a1e1528286858f0b1c57b43bf87ba2be219ec21506790a461cc8290843b087457942a780d60efa01cc0cf066a069c01c425d854e0972244c06d09110ec637084c510462a7c4ed420190c623c41d841fd8a121b6c39541ef88ba07ba0dec2810a4505de0de81ad088e05cc6b681fd02ee1b342238173074234c469e85bd0d96319c10043798ac635b42e18d3f02ee16f436642d78d9a05da0f7c37902ed06fe241805a837b31dc1ef8ce502ea05cc0ad81ef0b862bb463385cb037a0b5c0df44d182b6111a1d3c3a709a10b5e69f8d3b070103ee08c808101f5005635680150cca0b5a2e2c1730b87)))) (q (q (ReplayFast.packedGroup 6 0x2e41518411062e195c0188035004e012c10f403395ee014c16b839f064200ca029cd6d0076338c0cf80b904ce00744738a95005e189436a859f1a620b5c30c8ee9042a0a4415a827f0f1a184430b862115da08a41d080330ace1a5c57888e701720a8c0cf898f130e012c24385430bb60e8c0f181db03aa16fc1ad81e9069a178c0a185d7077a04ca027c51503f100ce0ba817311ce2a5436a85bd02821b3472c878d0d2e38245788e831bea263c00b837f0d0a195c345812507ea0fbc0448ed503fd00be01d819f0172099c00e88e7152a1bcc36a8abf15722bb401785ef083e26f401984df03420cdc1a18af08067217c1148a950a2a20fc4d08a47026222d4351817d07e100be0cf80b90546097c13386f303622a540278053090601dc20f803304062bc42fb809b00f20a6408b80d100ae00ba03bc4df03420cdc1a18af0809f099c00e88e7152a02e40cf86f30daa2afc55c825f051a0a8c01d8aed00ee107c1018af1013617dc5238229152a263c058801710be032c09b804f0262150c35183f101b205f4266812d04da02b439c89df095501de00e819f04be09fc14180b905461bcc01d8aed15e2142c1a980b50afe01dc0f1857f013608a454a80b1002e217c0f086a106ee178c289802704a21c3c09840b586a6026c05c819f0a16099c00e88e7152a1bcc36a8abf1572097c13f8283051a0a8c01d8aed09c2066c2ac886b07b20fec058841900ee02d42f18111160502d613380170162263c1ec8a4711ce2a5436a8abf157208a401381310d460fc406c817d063a147c0968537027a02b4412804b0e7e1ce41e183eb09720eca017c0e70c0d009e52381370d020d8408f401d807600740f28af90b0e099c05c82a3033e06c43798027036e146c20f84e103420cdc29c8af0804f067c05c82a304be0a0c13386f303622be42c38aed152a009c0cf825f051a02e415186f30362161c5788211005e107c24a864515ee04dc1ac86d7076100be55689a1152a067c270819b0ab2089c435853304c609b40a6817d117214340b883f0804f146c323841f05f22ae455f84e103360f6443583fb15e22bdc107821115f205b42c3810d013617cc01780270c2a068c20386d0803b2be41338a9511ce186400e8af90c322a54473864d15f20e3c13388e70c4a2a5457c83bf0bee107c308861705462bc4107821107821bfc05a401d840a17dc01d8aed030e17dc0cf825f15f2186454a8a63003a125457b859312160b1a0c3c98f033e097c1468af901720a8c13386190b0e00ec5768a9511ce130c162819b10d6061c11f80d700960e4a102c64714fa107c57c86710039079631286210ac5058e578816315f106de029819f04be0a3415181b115f2161c57685f715e2083c108816d036e03440f2820515ee183430387630dc20ed200ecabf1572067c12f827f05062be408680b9054618642c38a9509c2066c2ac886b07b20fec57b82ef047e10640f3807707ee2bc431483c1013600742778471022d0fee19f817d0959061e57b86d707f60d641f7813081af261c06b84870bb500ee1338a9511ce02e4151819f0502061c2d1859f0c4a185c308852f0c9a1b5420f85f715e22be414080b907821bfc29c81a30075158e4c782688aaf1e340fc4493839a124a1adcaf1053e026c1ad45558f1a23e453e43679c1200542a5836683ff18cc0ff453580ce238454a82d1036a18c2249c1b9004b1a642518024892338243368504833b122c0ce41ff891e07fa1d7c63d09410e4631e82f388ee0bca0ffc3910c7a07fc29f436786fe1afa15ec491004b11bc15e802485e706cc1b38ee904ea0bca067c0cf0d690a166a28399075d052e367849307220a140a544a1839e06ca1b3c4910a69032e57984a1093e032c1a141b38d9e124c1c881b3050b0a1423783670aaa15120ffc1ff050914d61c8846f0a69017e698805f15dd07fe34c846e80bf18b40ff805e8aab170c76a400b879a002a239c3dd00150f361e683dc888f11cc1ee416f82de111a217cd31085d14564d08514810b0a7c042450586fe0fd2245ce090d86122a181c3030a7113b60e285de80bf396431685f91cda39bc3298433129e0c6c02f418981360624331818c820f382408341558f72284c1e940bf82aa02fc1af8d6c89170dfc2ee43af86fe0b2a0ccc2b503310abe22881c4851f0ebc147419d8c5e18f2003c19d08a237fc003410d855e17b408643cd85e20f341934473849213442ca43679e120d9a15ecf07057911be783836688773b7421d443f9bfe158a1c8cf0f07210b3e78782ce87f31b1c21f429b853610fa1fac6c708dd0e06363847283330664239432986520e021ddc6c507010eae1fa8588860b0fd472742cb8d12393a126c5b30499017e02f85d483df07bc1654011860a059a007c00f002107be05f81ee8283050411641b594da1e343c58657103606d21ccce0902d2171a1abc657077502fe05f832685931a442fd41638dfe18a201bc09b0be61884282848b07560cac2c284830b820aa42aa80cb025e014401b83570591024619585710326169c166852e805b2bc404d85f30532021c1fc8301012204cc1cc841f005a07a427685568123179c0b18090829f2bdc2bc814e8c5318a457846358d06150a318c9af0c8518be72c82b509fd183e2fd84fe8013162c004438b95220e2a092c29f0249) (q (ReplayFast.packedGroup 6 0x10b431e82f30bf210cc10d8c6708a1050e1bf810c827b2bb4085c0b90379020e04d810b0106062418c82be819f0a7c10984f30aa60c642ae40ad86fe0402001c0ad15e2000c57680bd817a06f2001c00f074202b41c488dd15e2263c76a8af71bea3a0c67b8d6d152a217c05c89a10b9a0bc419381bd0b8a0f7467181bb06ca0eec366852301ae2be4775849504ea04f44128003131e02b4578885f15ee003c2e680d715f209d47758df51ada0c9c17885c503760e8467b83dd017206f4671836507761b342918ed51d0631dc1ef829f1a6205bc2598c6708a207141d581990c66034410d830508aa18f406780248007390c2e980030cfe22fc299856f0ab20c646338c7707be0a7c1e28d310166114423281c50bbe18cc236848f0c7a009434c821308de154c167822b0a7e054414b83c91e060c442a285ab078d04f626484f68243152c1d5821b03320c142f4807681af268442f883f148e005c1148aaf00ce1a6c09881eb014210da056caf10c4a02e40908df5001e33dc0ca8d6d0376351442f86251cb22bc44c78ed515ee3a0c1d08ba115722afc54a82f101720dec0de83dd0b7a338c36683650a460d7c35d84b3023e390c059829b0c66035c69880ad022a02241b3863d1cc204f404d829f148e189453882130bd613cc0548707063218e4290413d85e618b42fc8e6d0ca610cc300843c81af3b5474186331c862e8454a8d4506fe39645788af71bea003c57c8eeb013209d4704848f0a961afc730842d0c7a1a6423782cf0a7e0a5c78185450c5a39b432984e90c020c6c06b4121837a2bb208ac09b053e02e472c8e83002616ac08a84830a76020c08586870242112415684ff0c7a00947748495075a16fc1aa831c823f35b40078cf705e20dec1ee85bd0d9a37d41d080b9037a338c1b2835f096606540dd852306fe396474182b505f60fd4319810d18ee03441ef8e091a62152c044863d05e618b47308c670509043657c8eeb013209d40808e090a95004e04280b9053e123400981f50616038c1ff41019cb217741fc80770c7a18bc2168e430d81035e57b8af904ea3bac76a8e830c66123c6b68aed074233dc671817509f60d9435d83d506fe37d434c807708de100c1678e090a7e152c14b86bf1e0639842a285f908661acc2118d310159033e27981f5034e033a068c2dd00f2170405c80850481033e2e881d7092d02b667b8aed19c60e841b2841680ff069c0d2815e803b092467b8aed19c60e8433086ba801f00743108af1033e031c285868d042212dc14e8243001e117c23c818301d6113a034c3671cc1012e19a8331017214e42d14023861a1a44307863c803b007457b802304ce2bc414e819f104602e402586250642058c058804f0d1e2bb2025caf704ee15d41638aec806b239c02780670aad00761338177003a239c7418af1053a3514721819f1ada263c01a862500961b8c578404b9c120bc442f837f01a2158c0c8846b0192261c57c8ee91cb231dc02584870a862694027801707be026c69886d30d0608542cf8657014619bc0b986870b4601ec6338aed19c615943018371029a0ca40d782ad081e124427f863d00ee01a476a40778c66009201ac02315e200d2011caf100462be403b8267135e0074267898f11ce0a7454a807f0c4a14bc112821505c6032430585a307de2bb203fc267135e239c578829d152a067c2d78215081a166c555885f01722ae4121857509ce0fea03bc0231dd22be400e898f1bea099c4738af1053a3514721819f1ada2bdc76a80770c4a185c308804f042a1e2c3c682e305a603244c3833d18ee168c243827f09a234c45768ce3085e05cc0a6815b037616f41a486cd0a4601fc3718af080ff18ac2b18017134a026c72c86570c0a19bc092829b00fe1a2c15683671cc2032a03bc2671ada00747218df500463ba476a8af115ee01dc2d782151a620a74473885f131e02e42ba8aed19c62a540cf8243051a131c20582f102e606b42de86cd0c563824342837f085e06ec2358283052a3a0c6a2804b06a602b406b81ad06923a0c1c484650c661a2c067802481af396414d8633004a18f43458088819f0d9c27e4023803a263c13388e715e2067c01184cf019e035c31280d081af1254011858715e20a7454a819f0b5e217c20e818b042a2bb405c80d1029a090c55f83fa819f0234576828101ae189442f80b9130e167c243859b019e058a06bcaf1053a02e42ba402395ee008c31280d1931e099c4738af1053a217c05c85f301ae1864027402395ee12542c3801d131e239c578829d152a067c2d7885f0ab2062c10a80b907b22bb412180a9035204fc2868af102da0a742f982e70046012c09940cb885a124a05ac63d0295023647386d705c60232056c687058611c42ed40778b1e067c2d782bf041e08440684035864202e4151819f0362084401a4057839a0092029c14b08ee3ba413a82bc809f239c374403b952618c201ac39f0a161902019c621054900c605c85a3041e065a017c88f10e2261a013caf70dc20fcc51886790201007600e86e315e10076133801d11ce2a5401786250daa1e340278267003a239c54a802f0c4a1b5401d8aed0452067c05c859f1a6209fc10a86110c2e18841d08ce31ada0ad430c82911dd200cc133801d11ce2a5401786250daa1e3401d8aed04521a5c578809b042a) (ReplayFast.packedGroup 6 0x26940c8836d1d06291c00b804f042a11a432b80a30b46351403d8aed19c61594633826b074205341f7834f06ca01ac1cc831f1daa0d9c31e8435013a18cc02940fd817206fa06fc003017a2bc447380a78c3617ac109898f10be02e44c38487053e13cc02d81f5034e077a04fc98f05fe16744dc809f0b9d01ae72180b30a96390c27f842d00d6029a05ec0030061024e57686790ebe13c4026408d811a2bda002c0050006158a026c0bd15d900c64d0885f131e23744c34005809a3b5457b800515e2000c0078cf71ada31dc1ef80b9053e092401882fb1a62024c2d18215009d01c667b807102f5024e74182b51cb20dfc6fa84730376382423584470b7a1b3434283f50c662bb467183a10cc205bc2a585dd0c5e18f4029862d1cc20b2c10d8c6708a100c66fa8d6d001e33dc63b824908e606ec2238af101720f7c0268ed515ee3a0c2d582ed09060f6c774868705f600c46988aed19c616f431183a10cc21b340b7852318ce12cc157810080630a7c03c82dd00610136002804d135e000c04980b915e20a7c2d182150441024e002804d00062bb43708a310452020c43286770225020e4d78a9304721b54541878d0cae070c40c8580809b2bc413e800515da2bc417d80b0800b03f41bf8e091bea2bc457c82f1001e33dc1e6838718ee09242de846108d635140028af7092a020404d80b9053e044404980830be635b410e85a30d9a34c430b8215009a0d241ea8d5705d2091c111828b0a9d00160078c7704922bc404d829f01720f7c049808315f203f41788cf7079a0e1c42f837f1c1217cc77582b51cb2000c6fa8e831ada168c0dd8d31042a11ac2de86cd0d0a0fd46a28349000a217c370898f0de20fbc06f8220800b33941b280050a961774317898f11ce18f44c381cf0296121c302862d0532319c730830102ce0b2c12585b881bf1c7438640bf9ada1b34698868502de0432049c00f00063bac07e808315da0bc41bd8cf719c60d941e683a107760dfc7048df5070e118423583df18ee0ad472c8e8318ce024c34283f51a8a02fc2a585dd0c5e18f40e7814b0c5a3984165821b01bd020e578827d15e20bec57b8af904260e5c2f984270c3e186c42f8aed0dc228c405c829f01ba154c1f9867903ba016c24380830f7e168207ecaf105da2be206fcd6d02d1034657b8ed504ea01da038c3df02cd01366fa84b31dd62be40018e8315ee3b5413a849500da120c2c283090c8e176c10b85f70212140c188804d0d4101b66fa8e0906fe01b2001c00315da2bc40e080b9037901b62a58100803728c454f898f104603f2001c00300da096c038837f1c1237d46b6800f19ee0c9c23981bb08d60f7406f806d00363bac001808d1da62bc42a383a103823a0c5378c7707be02e40de8d3119c616f43458c670d9a05bc2288685024101c606f806d0036000c0468a9315e228c437081c1131e208c36b825b02f2108420f813915f216142f9816b024501b66b680d115e2037c186800f0742000c0e08df51d0633dc0368eeb00e2042c704837f07ce0c9c1ee8473037611ac63b83df017206f46988ce30b7a0d9463386cd02de1144342854b0436122c182814319ee338c1d08c6708a237d4182830d1d06351416f845d0c7a04f409341439a8a0b7c22e863d027a047e518811f00e904f626781990bfe1282093ca31096a047e27586770855042e578800301be0344036809881ff28c41cd881904c6112c0e3407586ae04c2038c1c101b901b65498ba10eb601c40368a310dc226bc3758aaf040213141e9811f14fa155432b879309d619dc03a40dd84fa04f2068c00301be28c43708ab9157e2a4c093800315262afc57880df14621b840e080dd0006037c578811f1ada3964038806d001e0e840e08df51d0633dc15a8c7701a20f7c05c8249088e38240de8d3106f20dfc67185bd08d60d9463386cd02de114434285050a960eac10d862f060a18f473081cf0c5a06cc77589af03f90376267898f1046042c0bc84b50a5a288406e8a1b10be02e425688bb09c60a7c10580ff0689049e42f898f10461b5c12d84ad04f2049c53683ef084222ec0be8a210d46082c3d8412395f21614084823709ae1704412834a823f0704085813c82132be42c2827281ff054c32740df9742000c06f8abf1572217c5498a310dc2263c41186a5095a049c48c812302fa254410585a0811b133c04640df800628c42fe40bd8cf20eda050c98f01fd020e09a881f01be09e42c88109080609b2001c1c115e2047c0a1811f07122bdc0e0800300da01c4313800f0a622bc476a8df51d0633dc05e8ce302ea35b41bd83dd08e606ec55c8abf01063bac63b83df027a198469883bb02de1b34259852306fe02840e283ab070201dc31e846d0596026410d4143817a2bb2050cd6d19c614c467b8c6708a1020e54a86db0eb6263c3758229155e055405c829f10be26842e68067107e005c523813101420ea421b87f7126e020c2a4413d8172033a08fc1c115e204f400781c1000614c45788ed515ee37d47418cf71ada31dc05c8249088e06f4698837919c616f433086cd02de148c25980cf0286003c05c81bd019e35b467b8c77088e092469885bd0d9a37d42988ce30cc205bc25983790a460a7c1ef8af71daa1d6c72c8e830dd60dfc523811f1c86150414d8633010638242a586bf1cc2))) (q (q (ReplayFast.packedGroup 6 0x5c0338130805308a400b809b00ce08d4098803f07d9002e0d389a1001617041ff885f0df207dc014404d8dc228c44c78823009a043a014c92104d900460078cf718ee111c12480b907be390c6b680031d0639645788d310b7a0504366805b1ada003c67b8c77088e09245788d310b7a1b340a0809b01720a7c0888e59006a38241ef8a951c863a0c1d0802900221b84633836902de103c14d805303822cec30b86111a8a105c02f829f0172239c7218d6d00063a0c14080450b46027402582151dd6130c287857b0c26108c0838e6108ba18f40e7814b0c5a109408e80f880bf338c22881071cc2117402f863d039e052c77589af06a2166429640539cb2003c63b824919ee111c6b68af11a6216f40a08e430d9a0e840088c6706d205bc207829b005202e41ef8e83037a3514029405b95da339414080450ae2064c0de827d0cc207240e086170c2207ec04e86ef1dd6016c20784ff0c7a073c0a5862d1cc2041c6338d3107be31dc0078d4500e1016e6988c6703dd014e67183a111ce2a540598eeb135e104426784dd023e027a008cc671a8a016c0e08ed515ee00a400783a11ada33dc63b844704922bc469885bd0d9a050472c80351c120f7c7218e8306d200440b7840f0cda0a6c31980651dd602746718451020e398422e805f0c7a014a032caf704ea3b5472c80ad01a21b0c31e842309fe0c34164405b9daa00a400783a11ada33dc63b844704922bc469885bd0d9a050472c80b907be390c74181bd19c619840b7840f0536351463386330166029c775402995e2026c05c829f022200d42f988e7152a35b4001800f0c3613cc13e8213091a129c0fa8319034e0a4c2a9828303be19f405a86e107520e0c0ee805b02b20194243848508260a2c18a8b030d2e156c0a2833107fe16cc014824d03a20ae453887bf0f6e1f04341898703e229343aa88ab115e038428440b59cb2003c63b824919ee111c69885bd0282390c36683a104fa338c330816f081e0a6c25382130c36077c141829f0172154c04d81110be638241ef88e7152a000c7418af71daa09d4005815d0c660ffc14585b300520fb463385f5057221ac22884870d06041c730845d0c7a128c6a2858d0706077402f8159064611dc2fd846f059e14fc14b8f030a8a10ec77581cb041216c421980f507a2175204fc6e1099e28c428384eb012500d605c8af915e202d46b6800f19ee31dc22382490172027c5788d310b7a1b340a08af90136019c1c48ee907be390c0018e830742028c01a81c1037a338c330816f081e119405e8cf718ce114205ec0bd036a00ea05eced515ee041c236863d00ee3bf477f852b0a52165c34185e0816b2bb404e81c10379028e57c809b053e20fc0338aaf031e291c54a861b09e6005c10983190cae04c42a981390d460d641d485c101b22bdc0a882db02ae159c1e585a90e0e16c40f5820d0d5210da04fcee9001e33dc63b8447049202e41ef8e431ada3a0c72c809f03822bc40de8d3115da338c2de814107421984366816f081e0a6c0518d4518ce02ce6988e591c12390c22881071cc2117402f83ae814f34c472c8e091c8611440838e6108ba017c1c840a3838202e40de8aed01360a7c0078af9148e2a5427982130bd629bc5328a710632154c38380e9058216c406d81350d4a149411d400583260584002409f9cb23ba457c800f19ee31dc223824907be390c6b681771d0602745768ce3074219841dd86cd045a34c40b7840f0536027c57888e7014d027e6a28c6708a2027c083851d0901027e6988e591c12390c22881071cc2117402f80b4813b02e4578827d053e013c047c2150b450076028800c802b35145788cf715da338c00e8661002901b61368635116101ae6a28d31069100fe09c81e880170cc414740058c3606aa001c0050006037c473806b15ee133c005886310ca195c2f2400b8006001457880df00d62bdc267808d15da0a040c9809d15f2002c18488e7131e03244bf811b037a17d414f808f0c220cf40d184c3038d002e001800515e2037c0358af7099e02345768281001e064c04e8eeb1bea35b467b8c67001606ec1e68ce506ca0bfc2d988e71da602f44c78e831c120dfc42f846b0192261c63b848707be0a7c01f83290da634c428c86cd03de1a14036409d809e1e2c169829f067901ae00280df11ce2bc405e8e591ada263c72180031bea3a0c0078cf700d6026402782150f161e346a2819505c606ec63b80c902360f7c14f809b0492111c02c832f0b4619bc69885bd0d062bb467186cd0742053463385650a46114405984ed0536398422e863d039e239c4c789871d06229c4d2851f055a208c3168ed500a501ae5788003000a263c06f88e710be0a7c05e8987090e01ac57c80cd1dd6390c72c837f1c1237d46b682f1001e33dc1e68387037611ac63b82490b7a1b34315829b0192064454a8e83013a2bc405e85f3000a037c473898f0006217c4c38487053e026c33780c9089218142fa89a51cb23a0c0a682ad09fe18f40688823071610c451881f305d60cec2b9409d95da33941408193037a0d9419e86110a5e027c76a80d106de02fa03dca31010501ae0028e43017a39641bf8e091bea35b406f82f1001e33dc1e68387037611ac001898f11ce217c63b824915e234c42de86cd0c560a6c4c384870192026c224829f07be) (ReplayFast.packedGroup 6 0xac016802b15e201e400186490b82000428b86570a2a2be2016c63115f2145c2e0829f036100ae578807905062a4c479800308c6070430b825505a22be428b85f3005623cc0e0800315da0a3437089a10f161e3434b802f047900ae2618593067e16cc04d81dd09f20c4c34e8251025e00f401c80f70266068c388802a8027000c00981c106620cd40028af1048201e42e0401380060cc400280130b8201e457840138016004c0018331066a00140168af1006a0a345768af1053e000c3708079013607a409d831315f228c41f986770105010e57c8a47135e2bc457686e11526239c204831708220ea4383823b0cae13ac03986810b6a0d3c2dd85a1026900b630d84f315e1004e0018331000a004c2e0807915e1004e00181771ada003c0058aed074233dc63b822d06620cd40028013005a185c5788015006a00c413f8e0919c605d427d83dd18ee19841dd86cd0cda2bc414f8335066214e46a28af701023b541ef8e8307fa026c092862303d20c4c77481010d86319c0b4402f805e223413040358a721b22016c00306620cd41208af08027000c19883350c3609045784011845208e436a400b8016239c54a8193000615c40228281000a118c05c8511005a070430b8611013a2be4009800300222bc2009caf1053e168c10a820f09860bdc2df8013008a118c1f883e901e60f8c1eb81a3048a1c42009c043131e217c0188013130d00b605c81bd15e1004e243802c80230a7c025400b800a004c0e0809d15f2000c57b8495029e07042318045050202e4473801115ee125400583e8802302dc4c7885f130e2bc414f8010802702e40de8af08023026c2f9802080172bdc172857100fa0f8c0a481e8800f161415486e1152a0c64382800709961e3435184a90b2611ea003c7090ad500164738a95000602e4005832b00a60044001800b0172239c54a800715e20a7c002801315f200d401487090e0a016a029caed0ae2064c029405b8dc22a542678500806b023c048402991ce133c026825b004726dc0934013816200160028af1053e001c0088003001602e454a8307006a2be431886090f1a07040a989af11ce080408f804c800b2bc414f800b000e1b840088003065602e454a861b000a13cc10983190aa6008c00980b080472be427a83d901160604050401380062bc405c861b053e084c14981f500160074195849d0cea15f42c58012800f008c00181771ada003c1d08c77049233dc223800b15ee00d4671866107761b345788d3102de119c14f85ab060e2be47748ed500220e241c280b907be390c7418483010e319c3438451087e150423280770c7a11b46a280068047000c0058af715e20a7c00e832b0172186c24e8675042607d42be858b0526004a003ccf70742239c72186bf0052001a009c09b0cfa04442e440118006002c19580b911ce2a5402d80110016120c05c801315e217d401181c10c2e184402f809b0906000c4738a95062e013c10a84f903ce018402e82fd064a10a434f405f95f202642f981a30212107c12d40239ada003c67b8c77088e0924005801100262bc469885bd0d9a120c19785ab0a3202e41d08e5900060e141ef8e4302ee3a0c0de8ce30cc205bc2338d4518ce11440118013135e08a44738a95099e28c44c7882309ba0b8c0fe86790949008e21f8eeb01321504769829b020201dc011800680b72bb42b8819300a700d457b82cd15e20a7c0de86730b4500d605c8003060e2be404e81c1037a2bc2009c00f07420044005848300060cac67b8c77088e092405c83df1ada05dc7418af71daa0c1c2b38af91dd22bc42d5829f065e17d469886870b7a1b3401a81c1013a013c67182150cc208c46a2835f01d6039c2338c6708a210fc056800703a6004c12540359ada003c67b8c77088e09245788d310b7a1b3457b800b0b56120c1978687053e000c1838af91dd23b541d0801101720f7c0bb8e83037a338c330816f08ce35146338451006a2afc55c800f1d06000c6b68c7707be002c0088af71daa2bc42d58483065e1a1c05c81bd19c605dc67b8447049234c42de86cd074219840b784671a8a0c1c7748e59070a239c54a8e4308a210fc2a080ad0536001c319830d022900d621f804f015a08540a980070aa6172c115824e80270b841ae40118016186c0098af08017002c57680b900222bc40de81c10ac5002e008800b0382158a005c011001600d429a8eeb0712003c63b824919ee111c6b68af11a6216f40a08e430d9a0e84633836902de103c23280b907be3a0c0de8ce308a2041c236863d039e06cc3168d45086a338c1d088e719ee175418684cf07ce13ac0264035802200d40e08562806b002c6b6800f19ee31dc223824915e234c42de86cd02820e840088389006a02e41ef8e43037a338c330816f081e11946a28c671daa3a0c31983a10712239c7218451020e11b431e80d11dd60bcc31684350baa00a618680d7056d002e6b68af1053e004401a80b90c3613cc24681f50632002c0148a710ac500a610988e704fa0d1c026848903b9002e30d829f042634c40018af71daa35140148eeb18ce0e240078c77049233dc22385bd0282390c36683a104fa338c330816f081e1194741863304ea123c1ef88e7152a000c228810708da18f434c846f059e14fc14b8f030a8a18b421a85d5061a19ec005403f8452)) (q (ReplayFast.packedGroup 6 0x3c67b8ce302ea0e8427d806b034e06941ef8d31003e2bc40198000803f002c2208445068212dc29c8095080216b4071861c80170e246b68ce302ea33dc57683a109f602bc24d86cd045a390c315846513422be424a827506fe217c4c78df51c123bac6a28af104de174c63b830d019e19841b38c6708da002a00cc01310be263c54a8af915e2000431080c7037a2bb43708a3107de12b415888b900422bb44c786f107de208c51888e7152a000400c801f0886133c05585b3096a03542b4811e8033000426980971462031c046825b08ae01e400c841f0b8203c41f084c080430aec146870d0a5a192426d401f80f21262009c0010c422be422c833300262bc400080c704e20ccc22c8a9515f218840de8aed006612f400884cf03060aec32485a5026e0a342b384b5004d004e57b84950c7e004631084d30979002e0dc82df00ad001657b8a930002188406381bd15da0aec2a8828d083e0b1c01388190cad000e57880fd010a0c0c2ec400180162bb457880110006000400280b9053e120c0c685f50162159c03c801d01720cac17282dd073e17042df803506c612ba008c00115f21614001832b00220aa400984a90186107c578800b15da0c1c57b8005058e22241f9828d003e0aea009c01115e2000c0008af90b0a001400f819a80232bc40008af9000a0bb40e0800b15da000c0008af9060e2bdc3708a930022107c25d82688023000c5788001003a001457c85850a2e01e40b5812e800302e40028001072e186c007801115f2291c009800b15da000c578807905f617ac1098af7152626bc2798383091a0a7c04d8319034e01fc0ac823b0c720c3c16c80730b76098c19f8a6b07c900060088af90016000457b89af005500362e08241057604dc146839c800300bc00181771ada003c67b800b19c605d457683a109f6126c366822d1a8a2bc40088af9148e3ba400080131c1200140168003000a002c5768af100222be45238013135e0a7c006849f072a12fc131802115722afc42f806d110622ec45e803080432be44d78aed0dc22bc452382291462053442f808300da197c33b88bb117a2694018400d95e200140058013002200bc04d8af9135e2a4c001856700f2291c57682290b821a4c15d8649001a00840a6885f068e080c3418abf02fa17dc096402d9daa31dc14f809b0cc200540168d310cda105c01c849f05aa0e5425f82630006159c1728a471c123a0c1bf885f054e01b445c88c10636010421182b30d86040201cc56705ca01e423185c10d260aec15f803d001a217c1ae86831182018c09685f10bc6149a018c3f30fee0a22017c00b00222be401881c102ee35b40078cf700162bb41d0822d00022bc40088af91dd231dc1ef829f002a00b40178ed500723824671817509f6126c366866d0c22185c6a28e8304fe0b0c31181010df61b0a01cc231042a013a018caf7135e00aa017c00b00222be457881c101360a7c017800f03820a3412c8042805f08c410a804e80431b8409b807a802300140018af1003e004430d84f28023000c0bb8d6d001e33dc0058ce302ea2bb41d084fb09361b34116800500022bc403c801f1a8a145c15a8e591c12118c741802115ee3b4c008856d0ac231dc14f809b0cc20054698802d0626105c3368505025e04dc01e8039005e2a4c77589af0452136411c859904062a0c0e08648805f00bc2c18286805f184c0178423033a01da017c32d0a3209fc07d4019851a2bdc370870d005e0302008c02115ee2a4c769800302ee35b40078cf70016338c0ba8aed074213ec24d86cd045a00140008af100f2007c6a28517056a39640098e091d0616940e086170c2231dc14f809b0cc20054698802d062619b42828417025e04dc01c8011083e00aa008c5bf0af6184c211848b0c5e18f400c8235042a004200cceeb00ee006428c4021800a004c0018af1003e08bc2c1857b0ace020417280790be6145c231829f013600b4189812f007a00341ae8683006210e4010841b00a900c62b382e508c600f41ae885f118215ba017caf71526113448586570b2500ae5768af704b50006001800115ee159c009802b034e0014578802f00062bc4015801f000900be57c802f0b7e069c41f802f034a26841b080790b8212fc203825d00b100be03c839e8057000c0008af70ace004c578802b0c7e169424f8af904820e34006402d81360442015c1c100610006015861b00021234578402b80022a4c001800515e20a7c11882150c622be400f800b15da2bc401580010fee1fe4549829f0462085447982bb0c9a217c5568aa7134224c4132826c80572a4c0008af1053e08c410a863115f2000c002801f00022bc414f8231042a002c57686e105ea2a4c3188af9000600142d980ef0a2e00d200fc0790a2e1702000c00b15da000c0078af10002028c000800515e2186c27980031526007c2c985b3034a069c28b83fe803f2bc4000861b00162bb400280030f1a00fc57c86490432145c2e0400180162bb414686e11526004c001800508c6000410a825904ae164c31885b315f216941ec8261008e03dc5768a93042a1b84146825704b218c457c85a507b2098402380030ac20cfc578820f0422094c14185170be614e4303801f013604640818165019a012410f85d703460c0420a825104660f0a000c00b15e22a4c001800500f2) (ReplayFast.packedGroup 5 0x5798aef15d62bc40008621018e06f45768005000e025c001800901620afc2c5857d08ea031c31082bb04e20a7c04d800b030601441e780e7022d002e04d829f08ea09fc06384bd0a7a03ac2f1811706e61762004c001018e188415d8097037a2bb4114800900660002004ca9511ce263c00b84d509e6192409580eb009e02a410883a706ea1b6c006400380022bc40038097000a188406381bd15da069c269800b08ea004c22d845301621354001829f0012026c08e80e50bc603542a685b7073e15f42ad400b801e0c640008af1000e025c72c8621018e06f45768005045235b467b8ce302ea0e8427d849b0d9a01ac0578d451c1208b4523885f06fe00740058e4318ee034c26a83df003e11e404d80110cc2005408c8d311dd2112422c80eb0cda103c3438c67069e37d400d848d01120fe41cc83671daa006200ecaed016100660dc843508661394012400b80660002003c00515e2000431080c7037a2bb44798aaf000e0ce4138829f00160aec279864900762bdc00c800100662bc200cca950bde013c37b89bd12f612c405d85ab018a008427583b9124e05fa005c01d15e20a7c003800108fa031c13883390c4206f45768319034e00640468a950016084c24e82a101ba07b40ae82930aa6028429e806f0afa1b9a005c01d000a2bc40008621018e06f45768319000e0ce413881a7003202ec2d588f3152a023414f8aaf0452002c20f802106fa1b9a010c33915e2188404980a1027e157409985530a72060c0a3401d800e00040638af104e2188400e81830555002e052840d0aaa25ec4bb8553074a157409881050141001e0028af10002031c14f85e10d0615da002caf10002188406381bd15da2be4005802100162bc40138af9000e263c00086210672161415488e7152a031c0de8aed1462208c0bc800500020ce457c8aed0c420c640d380190052133c0268495004603fc03a402781322bda010c207013200dc046401983b21bf2003c00108fa188419c85850552031c0de8aed030a00741b58af7000e00a2002c27b0009004e19c812880173bac57c8d6d001e33dc57880010c42031c0de8ce302ea2bb41d084fb09361b3403580af045a004c6fa801915ee3b5413a800b1cb2025c23f80331c8618ac14d801f05761694279828304fe157c21280cb06ca01a200fc09b08f2031c1388621034e0044202821101aa03b42d6400b80322bdc76a800f19ee2bc40008621018e06f4671817515da0e8427d801300d6007c69883df04e204ac10884b70066002a00fc0191daa2bdc0098af10002188406381bd15da)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000820a000044080005000000000000800008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000820a000044080005000000000000800008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000820a000044080005000000000000800008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 107, 156, 158, 175, 182, 186, 205, 207, 213, 219, 234, 243] 0x804000820a000044080005000000000000800008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
