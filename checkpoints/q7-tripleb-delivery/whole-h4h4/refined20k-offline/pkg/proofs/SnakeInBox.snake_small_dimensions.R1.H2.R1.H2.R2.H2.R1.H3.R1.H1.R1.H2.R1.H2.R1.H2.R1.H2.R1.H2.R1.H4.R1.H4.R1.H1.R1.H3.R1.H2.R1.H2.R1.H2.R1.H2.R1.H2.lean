import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21442784d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446784f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x20238460881)) (.fork (leaf 0x1aa25449815) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x1ae1642b817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2022043c841) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xb615c29813) (leaf 0x120810))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e434859) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b839)) (.fork (leaf 0x1a21842884d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239454869)) (.fork (leaf 0xf21dc33857) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1b21642b855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10a16d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b44682d) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1aa1742a845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xba16c2681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14224447889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf61dc39853) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb0d5a2b2)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1a21842884f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de33c6384f)) (.fork (leaf 0x10aa13) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x117197) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca334648c5)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1aa15429815) (leaf 0x121892))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21c434867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1181f7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c678cb)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1a615c2a853) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfe1dc33837) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c31827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642a849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b454831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1141bf)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1121ef)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1742a81d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f47c881)) (.fork (leaf 0x1a626c49883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb4d62234)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc214427849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c678c7)) (.fork (leaf 0xbe15c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1aa334628c3)) (.fork (leaf 0xee15c23817) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14622c41803) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba16c2684b)) (.fork (leaf 0x1121ab) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe616c29843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e234466851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d63346588b)) (.fork (leaf 0x1b616c2981b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x104139) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021c436851) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762d459893) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722d454839)) (.fork (leaf 0xb615c2a853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3b4758ab)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1c619c31823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1b21642b849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15626c45883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x10c145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xc21742681d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224446889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1181df)) (.fork (leaf 0x1e61dc39853) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc214426849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf21d42a835) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c4784f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x79072)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e638c69873)) (.fork (leaf 0x15226444809) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1da1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1622b45288d) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xb215422815) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1111a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d636c6584b)) (.fork (leaf 0xba16c2a84d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11318f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be36c6b8d3)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe615429843) (leaf 0xc758723e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e234467851)) (.fork (leaf 0xee19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba1340e80d)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e334658c3)) (.fork (leaf 0x1b61742d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde19c2782f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xc217c2b81f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e470881)) (.fork (leaf 0x16a2744a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb6d66234)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xa213c26811) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x85)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x20220430841) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c234466851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c668cb)) (.fork (leaf 0x1b616c2984b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822e45a899)) (.fork (leaf 0x1a21c42884d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x10e1e9)) (.fork (leaf 0xfe1dc39857) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13a26c4681d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e31c61847)) (.fork (leaf 0xc21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13623c45883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0x106605262))) (.fork (.fork (leaf 0x103145) (leaf 0xde19c17827)) (.fork (leaf 0x1131a7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ba1742d81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1a224447889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141df)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0x1a21c42884f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021842e851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6704e)) (.fork (leaf 0x1762744d893) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b42682d) (leaf 0x134838))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1aa1742c855) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c658c3)) (.fork (leaf 0xc21742d855) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x11018f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe616c2a853) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234467891)) (.fork (leaf 0xee1bc33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x19222424809)) (.fork (leaf 0x15629451883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232462889)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2744888d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1622b448831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1161ef)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba35462895)) (.fork (leaf 0xf61ac3184b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1742681d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f470881)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb5d64234)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1a214427849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b45588d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1aa15429845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xe21a433849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ba36c668cb)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xe615c2a853) (leaf 0xc4581300))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0xee1cc2b837) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xe61ac31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744681d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0x1b21642b819) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15a2744688b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x10d1ef)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635c69893)) (.fork (leaf 0xf61bc3584b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba1542681d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc70881)) (.fork (leaf 0x1a625c49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023846f8d9)) (.fork (leaf 0xf61cc31853) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11a804)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1a214426849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd619c31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e324638c3)) (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e634c59873)) (.fork (leaf 0x1922a444809) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xea1642a815) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ba3446684d)) (.fork (leaf 0xba16c2a81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x110a1f)) (.fork (leaf 0x11718f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1da3ac728e3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1762cc5583b)) (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1bc33847) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1b61742d81b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1101b1) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1ae1642b847) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea35462855)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20230440841)) (.fork (leaf 0x1762b45582b) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe21442784d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c6588f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0xbe15c29847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x20220438841) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1a616c2b853) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x420740c815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe214426811) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623445883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be36c6589b)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea15422815) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3945686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b435863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1111a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1742d81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023fc778df)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61dc39833) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe214427811) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d439835) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021842f859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x6604c)) (.fork (leaf 0x1722644b889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13224444809) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xba1642a845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1ec3986b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x10d18f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746689d)) (.fork (leaf 0xee1d439833) (leaf 0x1378be))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de3ac678cb)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xb615429843) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c64851)) (.fork (leaf 0xde1a433847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0xf21642a819) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x118a2f)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x114a27)) (.fork (leaf 0x1021fc3d877) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61bc3582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f478881)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb5563234)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe214427849) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5602c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca334628c3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21b43582d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b4558a5) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe616c29813) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xf616c2581b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c436831) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1a233c668cb)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0xae15429843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744681d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1111c7)) (.fork (leaf 0xf21642b819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x10817b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742a84d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc78881)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61dc39833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb355f2bc)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc54839)) (.fork (leaf 0xe214426849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe61ac33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x10f1c5)) (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c59873)) (.fork (leaf 0x19226444809) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be3746d89b)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45688d) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1aa1642a845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433829) (leaf 0x131832))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x1131a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1742d855) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x10ea1b)) (.fork (leaf 0x11518f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe615429813) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0xce18c23827) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xda1341680d)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744680d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10114b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x10e1b1) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xb215c23817) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4778b1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3446788f)) (.fork (leaf 0xc217c2781f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e460881)) (.fork (leaf 0x1aa2744a893) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11b806)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1a21442784d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ae17c2b817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x12622c41803) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212423809) (leaf 0xa213c2684b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe615c29813) (leaf 0xca58d240))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466891)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x10f18d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021c436869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1a214426811) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1101e9)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1c61cc33863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11620c05803)) (.fork (leaf 0x13a2544681d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf21642b849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23bc758cf)) (.fork (leaf 0x102a03) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61b43582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x109145) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742a81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16224446889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x116a2b)) (.fork (leaf 0xee1cc29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb255d2b8)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822e45b839)) (.fork (leaf 0x1a214427811) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a472869)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x73066)) (.fork (leaf 0x1b62744d893) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x19224444809) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1642a845) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21e434867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10f1a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d636c6588b)) (.fork (leaf 0xc21742d81d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x11218f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61d439853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0xb615429813) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xde19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e22c456831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0xee17c2c857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba35462855)) (.fork (leaf 0xf61ac3182b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233c6384f)) (.fork (leaf 0xc217c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2644a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb6565234)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc214427811) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5b036)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1aa1d42a853) (leaf 0x121812))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1101d1)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x112a23)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c434831) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1da3ac668cb)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0xae15429813) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfe1dc33857) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0xde1a433863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10413f) (leaf 0x12222408809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2744688b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1101ef)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc60881)) (.fork (leaf 0x16626c49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61cc31833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb4561234)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc4c839)) (.fork (leaf 0xc214426811) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc39857) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xb215c2a819) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x10716d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc3583b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc3686b) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0d416825)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1742d84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12223c46889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe616c2b853) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e3346588b)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1de1bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0xee1642b817) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x2022043f861) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0xf61ac2582b) (leaf 0x133836))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba15426845)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c460881)) (.fork (leaf 0x16a25449815) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15762a28b850a8d14ee4b389db136914e64b782928a6b23145204533861e191a175cb11063a0baa294c2eb162114861ce83970521145e58681850b5a0d12257c3a7095d14560c2853e8a2708b417542e585d62de41724511893e126c14a450584062c32280c82309f724b449382c6899318a42ff44c793ae277459244bf938226e4592444b8892112c14844af87420a42254cb0f0c52027414b44898c5218ac4014487826604d414a44858bfe12062238445052111f64908b1488f313b4233c08501fd119621d843905210d864a8836088c70ffc202829488ab3ee47e44349869237e2228c3491bed113e1a48df488870d246f94433869237c20ccc1991a19106e0cc8d0a87f3066468443ef8332341a1f5c1991a090c861908cfe87d30c8467e43db864233ea1e7c32119f10f361908cf6864f0c9c67043cb864e337a1e3c32719b90f161938cda87830c9c66c43bd801633421ddc33b190d0ee619d8c8487530cec6414395867632021c9c32d18c90cce1998c5487230ccc6294335866a311a19ec33518890c9661b833d064a30a21c7c33d18490e3658488a887172c243b0438996121b421c3cb090d9d0e1658486cc87072c143614381960a1afa1b4c9af17a226ca1b3cab70e0a1fa21b2c0a30a1204921b1c96706c3276c4d6435188820a421a7cb150b560d361be83f0815f02bc148434b859a1bf44ae86f2869337b40008dee868f2024405880d101e0b1c4a1894716490d160ff8b0c86870494015812a866f021403d433193f627f4149432f98ba024462f432799aa0b3c66b432199e633d40c3cb0d030e2c5a18fcce316c2339218dcd0f1a220c4e0df8b0c8333340417b8d02823733146618b5d1941002e0058cb31981002e1a1811b0676322419c8c7b066e31ac1998c5b03320c6c18f8321064e0c4c0058fc71f8a2faa005c00b17f10c4e1898c06864f0cbc6084321864e307a18fc321185d0c6e18d8c3e83330cc4626411b86760ce41968333066a327464f8c8b191a321c63b8c7918da319c62a8c4702360c9418f8c271852308c60b81991829046e61b811b18610d0e19d8339065a32bc6588ca1067e32646438c7918ca31745a48c5e867f32846458b5719190cf619e8c130592305219ec31f182d0cee63e82e118fd0ce6196833718d10cb619c833b065a0c9418f8c39187630cc6138c291846305c0cb8c1486770cd462443398666315a19bc337066a0cc462543378666316219acc410006310a199cc4f059a3142198c31b065a30f218dc321063630b2190c32706423072193c32f064e303a197c32f06623f147e18be88663002c5fb432f86263012196c31b064a30aa18dc3210636306a190c32706423032193c327065a3f0c7e08be6865b002c5fa43278626300a192c31b063e306218dc3210636302a190c321064a3f047df8be4864b002c5f943218626300218fc31b18120c7c1908fbd1f762f82190c00b17dd0c7e1898bfc86370c6c18f8fbf1f7a2f8a18fc00b17e10c6e5ff8313960e2fea005cb0317d900260048ba700150c460048ba500150c3e0048ba300150c360048ba100150bee0048b9b0015001e0048b7d001500160028b35000d0bde0028b33000d0b860028b31000d000e0028b2f000d00060008b2d00050b3e0008b2b00050b360008b2900050b260008b2700050b1e5848b0516410a565838b03163d0a4e5828b0916390a465818b0716350a360058b0100110a2e0058afb00110a260058af100110a1e0058aed001109be573800a84cf2b5c005426595a6002a131ca790015097653b800a84ab27b4005422b93d6002a112c8b7000d087e459800683f722c400341f1915e001a0edc8ad000d074e3b88006839f1da400341cd8e7a000a0e5c6ed000507263748006838f1b9400341c58dc6001a0e1c6e1000d067e36f8006833b1a9c001419b8d4a000a0ccc6a10005065e34f8002832b001c34c80048327001c34b80048323001c34a8004831f001c3498004831b000c34880008317000c34780008313000c346800082fb000c345800082e7000c344800082e3000c343800082df19d4004416d8c8a00220b5c6410011059631f800882b7173400441598b9200220abc5170011055628a800882a70e4c0024151872200120a7c38f0009050e1c6800482470e2c002411f8712001208bc387000904561c2800482270e0c002410d8702001207dc34f000103e61a5800081eb0d2400040f3868e0002078c345000103be1a1800081db0cd400440e9833e0012073c19d000903960cd800481c7066400240d7832e001205cc195000902de0c98004816b064400240b3831e0012058c18d000902be0ad8000815b055400040ab82a60002054c0b90009029e05b8004810302d400240798166001203bc0b1000901d6057800480e702b4002406f81560012036c0a9000901ae053800480d301e4000406780ee0002032c0730001018e037800480c301b4002405f80d6001202ec0690009012e0338004808b0194002402f80c60012016c061000900ae02f8004805301740024027805e0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2d7c0f147a98c0e2e6430147a78c122de430140bb85c202ea29fc53f162d1e964028b0e8f472004587479b90062c3a3ccc7ff161d1e5e003887a8f2700044424791861e2b62338c91b16290c4618886708f1f2124588478d908a2c421c5c18707150d4e00083528f1723ac589478991d22c4a3c3c92316291e1648f8b148a330b3c0ae42fb85f614623b9c2f70ee51dfe166807a87bf0f7c589477d859200c2102c20516191dde1ee8b128ee3150458b45498a922c5a2a3c547162d15162a28b1683430bdc0d0420184022c32038c00300e11cfe167873e85370a6c587429d853a2c3a14cc299161d0d060038340853f0a7c58743f387e62c521f3c3e716250f961f28b1287c30f84589476f91c62c4a3b6c31115bd1dae4738b1287f70fec58a43f187e22c52004c00915d11da64258b1085d30ba45884767859a1bca33ec8471621154e4218b108a9b002433e43c78a9a154c5914335878e0cd46668cc50276330a19accb306691d96116831905d9190e75786431d611d864e1871b06d11d7e1d683b305211d6e06c80d505211d664d68bcd13651d5e5868179041a08223aac32300a604923a9c0c3027204023a6ca43179e28f2367c6cf18690cd619a8cba8d671acc7c6474b8d663e2a197c32f18c11a863508c708e832c4c01f806307c11cf658780a306460a5a39dc8e516251ce65248a4f0ae9101e73084071cc510de166843704051cde6ca88111b2d1cd675789911d611cce6ca88171b2d1c9e195850d024d1c4e47480428e232c4c1ef811f07c11c3e46c83af135d1c0e6e9832b1ba11bfe6d18da51b2a365c6c48b7b1b011bc6730892f1cc51bbe3fe8b0e87c70f8c58946ed81fe1bae5a980fc8dd30df42a446e7830a151a372cb1307ce2ce41f146e394a61a52370c9d913591b7e26e84f30a720da234cc4fb0d320b1a368c0db0cc20bb2103c20716191b161958b0d0b7201641a246ab83022c32345c6ff0df2137407f4543820e2ce408143f78b6606a42c343cb8d62238a1decadb0d890cae1958b0c8773093c126829087270fdc58a433f8f021e0c149433b8a862c5a19cc5b90d150cb616486aa864f2c4c45e8a5111d50c864ae895905250c7e0948b4f025d066624e84991645042e73084171cc503864d88bd51359002e18f83cb03320c841998cf1064e0ee41c9800b065a0ce419d8cd119a60cfc0858c8b1986038462e410b98ca31e41de8c8b1986042c63643bd990e31d46428c9b195632cc65e4393872632541de811b194d0ee61de811b077232ac65f800b19a50f2e18d8d1a863f34bc69683cb063e347a1e5c33319da0fa420d83a986363462199c3cb07520cd465f8333077232b21d4cccf066a32cc65d4335866632a4653833f064a3242199c3250726325a192c3a90da21b7c19983350d9e0c9236fc32f18c51b463508c728d9f30c402d8c328d9b377c0038de08d8738640028e1a8d83389c46c8e288d7f3bac2868ee88d7b1af47af8a611eb91af65898f5d0b323d7a359cf890c2e3e1a356cfa906223eaa1ddcfb100123eca1dcc39319360eec350833918ed0e4e1dc86ad065e0e4a356c6a118e90c6e687831b16221e1468846a99c1a2c5c1bf8e0a852f0a5c58746a7961a16b435185110d4b05ec10682068d472c34108804d0a090b166ca82c51b2d1a8663680a518dd080e043807a83ff2c4c46389c70d5e238a059cb0d03fe02cc101469f96261ae434ec9c70b351a6e1bb83ad06a51a6644788ea8d2f203440584fa8d2b290c5e98a3e884b10944978b128d27283c5e38a108d231a3c412856a8d1f209c41584fa883b109c20e82948cdb2c3c336843d81360a521a8c43d06a10a861508b0e8d1b122c08a84908d170df429f468993e627d4149431386261df45884231845e08c41484687890e00f408045898b121634591468590ae216c02081008d0706a40b3820d03c91a061538167050919fe2438295007a042233dc23100f519e646688d30525016e02d8b0c8cef031c06582908ceb14b429582908ce7162c2c78b228cdf25044a582c68cdb0a5c14e80b50cd70aa414a4669811e03fa333ca51118628fa141c27f168a0a0a332cb11063a0b960d282e48cc715245b285428cb727644ef8b248b3b18b42ce465992e21c7c4d645c9961a2c542e485b30b3e0fc40ff811301660a5229cc9710a71194646082928c9f25bc46089ae8c8f1c5c4b889ae8c7716ac31d464590ba2112321c999132a0b1a320c8c311c50fd61fa8b148c7f352c6b0463d9b2a0ab46cb463b86fa0ff22bacac30ae9172e4e385ca85c70b8c5884639961a08245b285048c670c7409746318eea1d1c39f430d9ee20c347b944a19d5e1284758462b864604ba30dc42d0c0518667428e968bd73bdc17d8ef88b8f3e4c2e345e9863a04a22dfc5bf1625179e28d85fe8bab2e5430345cf900e2c3a2e6cb110e3621222e5c71b117626c22e4cb150b660fd22bec57d1f39171e2be8f9a8b8b26c445d8b148b87231447145c18c122dd42ff45bf920623fc47245bd8ef6290a2d7c615046618122d0c6150c09167e58685b30a091676119860a8b372c4c4718bcb11c115f67cb830f1f3115e652b88bd0ef629022bbc7df0fba0a4a2b7c96d0add15d65638b248ae722ec29d456f92d60a4a104c209161915ae494892b1649159e451891a8abf2c5448e8bcb1235) (ReplayFast.packedGroup 6 0x3d9c2dd8f6892ff1f9435f857d0fde0ea42e3841a92fb2c44179866492f7228c44589f30f2525e640682c692ef35cc6c4497582a6198a4b9c6f90ecd258e0e981cf0f4925865898a51129f224c0e4c76f03921e2a4a5c6150c01251e58986b914be1dba4a1cb0f0c6a061439e40c981920334148494194ce292452249399626164402083de926f0a6c5b1829c926b03240668898801329a4004421d848e0872498ca6714962912495c71111060782494c62d0b81249631685ae9247154c5db878e92431abc196491f961e0a9c0bc82a0923b13fc06184d292370c5c17649038ef21dd414948f78d620cb2475c0350cd123a6148823111c1149e2938b1691cf27c42e08627162d23960b188e383021462220c0c91141028622080c9014123860b181a30a3122de44587928f7321543bd884c8d331a64589421d819e1ee210bc217043a144245ac32b062e1e3a459c211007e1eaa150cb0f053e2d4415048b18ef6294c523466985fe19a2457c35906a522b601a80cd034e1df2455c37b06a502b605680ab0bfd22a630a85af0c0a1f5c58748a78a620812452c24b04920a42450c2ff010603fa44ec20d04221442185c2f306161e3a44dc17f0a31226629285230521225e0ee8b6703bd22160f38883841a084414a488181b613fc26947b9862e0bcc0d282ec8cc7198c58b40a18142020c3dc46e38ef61b8a43fc2ff02c6077a43ec03703821df243dc3b5076e0a4243ccbab008621c404780fe90ef27dc4fc829290eb27dc439c8a30f2521c627789c9162521be2508ebc90d3041c5a3810090cf022c08148659e323cca430cf191e59110e7858edf0885212e75a8ec890933a2c75248479d163a7a3f1ce671cf91f8671d8e508d9b38ec72b46c18d9a1b023efcd9b1b611f6e6cd8db68fb30fac6c247cf9ade36123e6cd6f1b150f361e68d6086370c6c69e47039a4634f2361c31b1a6d1aa66918d36886710cc3f18ea0886710cc3f08e8c88670f3c3ef8e7e879f0e443818e6887230e443618e5287231aa41c883cf0866380a354c6a91c790e463e683910fb637223e6c7bd0fb236ca3dec6f70f9e367237bc3eb0f9a361a1f5c3eb0f7a35c21f5c3cd0dee358a1e6c3c107d635321e0c31b079a34e219bc2cd0026119419b431b87820c6c6924687803a006c06186868063003c00682c900aa148401848458a1a278a318c2cf13f21f7431846dd90e61b7236dc9e70db51b6653986d88ff72b3c4554763959e1d8a36acadd14dd1af656e86d48d672b744a746ad95b62892192c3250ff50cf61928cb7067a1af466543c1864a0f043568cb8861b0c3435947f5861a1fd23f2c7e50fe9210e79d8f4c907f3ce47a6483d9e763d2a41dcf391e9520d67898f2690633c4c792482f9daa1142415cead1d85209e7558ec2904b3ab476048239d563b0240ece851d31206672e8e72902f397c73948159cba39d2409ce5f1ce920461fc8e46869336f41a448079b7e0d22402cd931b4d200e6c88da69003364c6d447ff9ad235ea005c00b1ab11ff60058d568ff732dc1e043258ff60c9464947fb991e32921ddcfa10775106e7cf83ba87d33e847d243a99f3e3e92199c3331a810e3e1998d3e80170ccc0058d42866b0e3c69343338ff60ea420d83e9066a0ccc67747fb871e34aa3fcc38f1a510eee7d183ba8afb3e542be46b39f0a1aca3facf830d651d2e7c0874a8fdf3dfc3a5430d9eb60c323f2cf5906191b3e7ab86ce8d7f3d5436746a19ea21a82228cee708a1113e772844e8bd73b8c2f586bf1de117ae2f58efe8fc73a243f0ce7b0fbf3994381ce4f0d871aa471c43f99c120fe21f7ce0707dd0f6e70283da8d8338041e746a988661b043618dff0d52383a361c6c31c391b063608e2a8693373c1a443c59b9a0f121cacdcb07291b366e3839088671f6c21986cd1b8a1c0c6ea46cd8d9a378a3edcdaf0fb336643e7cd830f9b35b43decd5f0def35241f5cd35079b0c6c69043c199920cf218dc6bd06360fac1e68ce7198e0f0218dc31b1a251af665a86ad991e328a197cc23065d1156610832e877711541dd86ad1f5d0eee1dd8fb688ab115435e86ad1f591af61dd8fb4861b0c347b786bd1ec90c361868f788d9f1b3c7b686bd1ec51b3e1868f768d431a847b586bd1ec11a861868f7488a3114435f8ef488a317ac781444f889e1afc779444f8bd63c02221c4430d7e3bba221c5eb1df90fe61fc84430d52385a221c6c31c490fe63608e3287df0fbc1fc86a91c290fe63618e2287df1b0471843db87b60fbc3548e1287df1b0c71043db8d8238ba1e7c3cf07b61aa470843db8d86387a1e7c6c11c590d261a483cf0e0637721e7c6cd1bd50f1622883c50e06376a1e2c6cd1bd10e5622783950e0637621cac6cd1bcd0e4622183910e06375a1c8c6cd1bc90e3e1c783f9066a33ac1ed438f8636345a19ec33d07de0f3c1e28ce8867b0c6c68a432f872a1a841978391067a0e3c36743dd9626010408080ff07ba2d0c20e44858c4e121233dc2cd013a19ea0aec2cf037205fc0ae46f3859a1bdc3794701859a1c04379407b859a020c03d46e9962e189c374469b80021a6a3ddc2cd017a027403d47b9859a19ea3dbc2cf036e06040ae451396220bc428947b389222e14249420381a60b3404f842f0472080a3d6c495169e123a173cb1105c62da417347ab83c2))) (q (q (ReplayFast.packedGroup 6 0x58a3a0c7110e820a525e4ced11e6a113c5e3caf11e412efe2fb85f1161a238c58b4bbb86fa1eb242dc85510b62ede0d78b7694b7216452d876c976b1bbc5aa8294975b023c5ca4ba98c9e26bc4638576974f0d7414a4ba596fe11b25d1cb170b5a14fa5d0cb170b5a151a5cdc559162d2e5e390871f05252d4e0928b53024d238e0dc88e2972b21c44df846c96db2c443908b6c971f1f545c6cac915512e161bf87ac912b12445c0848e86bf0d7c44a8b12968f11c45a3846a97072c44481864496db05f40b88b6d16212df643889ae96f3028c24845c9961a172458a8b0d00a216cc1fa80630b3d2dde2c88b6296e7287c001829496db2154481878c96d71f2c55b8aa8965b2cb45864b69941a2ed45094b638082077a5b0c1810a7d00f601e8aa496bb013414a45a58b4a0662104cb0d009a0c541044b5b95662aa25a6c369162927de4fb8b3885372c3c14f8b4d05352d5e5868205167a081a5aac32b0d452d260b182ff04f92d1638d8b43938e26ba2e4c0590b912d0658984ed12712ce646088b6845300f42768104844f104c5914159844e08a40cc415782ae05645914b3596220cac1918ad7124529de149887714ed2cce43889bf08d12cc646087928e471c6c3918135020d2cbe19587a4965b0134595c32306892ca63c7832b04112c9e42a885b03c12c862e6832b0a092c7e094806d02492c7658c83430d1a0a5258dce4b162a39ac73686f11c6e1f8258cc133013204aa585c0ff00ea040253cc429019e13f453c4b078a122c16051848a9607077c05c81e0960322ec57fc9c71361035e13e80d705012bf609b813916452bee215837b115d2be60a982949527137427684f3136a22ec58949e3885a272630a8468932b21c428684b51369263e586817b041a081217bc2f7058d25fe4c789c9152639c47418e6b13290cd64f18d33161a347c51283351a76353a417c98f12fd1fe64e4882e88872a4c4e484428d43263c35045eb939217aa3dec9e30ff11b064cf86c087b7267c1ed432f93c60cbc3de8db687df267c1f74811933e20421c7c9e3071d2bde4f1833486370cbc4f1831a8667278c199439193c6267c19783908fb3278c19787d88def278c19786f688670cbc4cf89e308650f3e19789e3133e0f3c73e46c3865e278c3614af5865e278c3de8db0879b278c19783cc8783278c19783c08237278c197811a87d7278c19783eb1b151ffe00587fe8fcb263c3f2430d931e0c323fac98f0fe91b3e4c786ce8d7f263c35f4835952620d2418ca931061113e4e4844e88a3272476b845095e72a4c7874af195263c42577c7150e320a4a4e9c9d30ed92bb609a803b020d060e0c1851895d72c4418c851295d30a441a88ae786f6122a0dbc1b703760a42572c185053d2b8e31e8da2905b29245278b24905320b441482c686ff0dfc58b4ae1820a2cdc0814adf8b5a06041a24add9b2a0b0c6cb44ab894a12ac5914adb9626101401e83e495b30e7c1d2829095af1f5458742e796220bc417343259d0e12841924ad5961e18d40c2829895a73d247948f3095a33cf450f8f3e942f3cf479f8a17143a131a567c32f13c634cc1e64acd956a0f82560c2ff01fd2ad6200840316452abe4ed89b69557231c553c9bf135d2a960808b4502092a8e02084ed0cd12a860c28206953f101c72a8e351c7d2a6e7358e6d080e38d43f048bf8afa1fbc2e38a8e917322e445f82929533033c178866105cd2a5e2ad8b168ffb2944522400b93c61ff40058d311449002e1c7800a95273c142938f0693c7338c0b48ce4931f2c5c4c78b0c933f267c4f18b12951f3e9c1dd4a8d83662a2e2d585869513032c179803501fd2a1e58b837d144316ac29f433986722c5a50fca21143e0b1a2ddc5bb0b5a2902542c4e709e22c8a540c1bd037e28fa4becb11018225f253fc5bb0b5a291253ec37509361eb253dccc50276330a504cb1311221e2c1128a0894f313742694a779116282a068c0d1019e26ba539c05514c929be4f88aa894cb00d43be4a63806601243be4a5d8b5a161a52ccb130f121e2c35d8a6103bd087e39d821f0edd29561bc835293ab0d6c1ac8a0b14a22c4a277c9d509de2c4a04ac09500f9266658984fb13320b1a525c53f0a8e0dd407382948d332c4c27d8698932b3a0474a8ea7132928de58984fb058e22443c549dd93ba1e2a516c40d0529088e6a282231a8d0cf66ca881b1b2d06860bd81a0864b3a3c7518eb882370c9408d833c88ab022c441432f88aa010c1974a279c7e39523d8cd450f62351a022c103008a03fa512cd45042a351a256ceaf095a3ac219dcb1706762e0c2a34a199e3a3cc250ac0a30249281e6b58d7293ff0df4313849493fb04b4346848693f7365440f8d9693df295c51f49ed86f614fa4f5c8890f25279e2dd8b0c848b0ec41d582908487090c1228290847308dc11c82908f0b025c05d447d962a1e145e4847c93c737ec44a8dfc93933b642798eda932b20ac437882f1da220c42278994934b20244d2488f93922c5a34cc2c70d32223c4eecbad0f11275e5898893064d0536078846e828f33146618147029a0a524e6c73f052527261bd8662935716dc2a649a7863a04924d2c80f1649268e7538ebc80fb01f43bf499f9bf60d7c6fe499b80ae22b24ccc8910ed5265641d8f1112fe3c844c8cf351e8d12c62588294931f) (ReplayFast.packedGroup 6 0x28c5c94c97872a367c6da4c95818a21c425e8368992710ac1484c9181ca0a52647c42d19112e4e2458b93091932262888a7d0922026414a498193861c144c0439598960e52360cc4b0d810f1662583c4900f312c403434998960d221c8cc4b07210f3e62583ce990f0a54288835d08dd123e31a809b091d2986530859916250db61b6835281b30364029877c88ab11c4236835d08a93216306861117f5320e58b837d0dd202dc29f4c81962208ec17882e8862318441884c7f8902180a63ec03b10d12e364b38b8c98f706142a54c79830e2e8c5864c77892a01cc245491b85de246a63ac059134d30764fa8c1c80f70904223809f00f5281e6d186ff0e6e281a639c9f50dc531c602c831e97372e6c54b82948f6b35143da8d469277398449d8e6298df18f46cf4b73952e2dca309c6130621164e2c98a6116252ea64df88bb1369042e7308e63021628b23eecba90fba2e5a428c85110be2c92636c005058d2dce5cd8b7298d702240844a21962e28842d58c69816e1522633cb970eb130160448c049443288458b4c65962e06145d142ab85560a945914c63988e30f2630c0b105052cfe58a83fb167e0e4a62fce610cde398a62ecb150b72316e02c83f098b30bc42a1c1330a85315e4628aa698ab1c7c19f4c5198a22c5a1b0c8cf06c1314e2dc8b1498a316e461e4c4f961a0c5c0de8516989b028c27f848a901f203c3d14c4b9b860c1c6e04333866634cc69d4c499cf210c473b4c4793ce2c5a4e6c7191241147e43b89cc86971c5c1a5422f845e147c0c14c45811e0bfc13e8b7104f521e6589876b10f21e2a271c4dd16f9135e26984e309ae2c8a08ac10d022a11ba621c153028611ba620c9bf10e22e54091846888cf0a440648466987f0dbc1a94c3d962e18a428a4c3b88ca252a0dac1b512f530e627680410dd900365e5800c941b28345e28a10983f2c5402c850307e12fee109820f164515de4f8857715511bee37d876697a30a54335808d151f30246058a8f01750d0e27f834296f73a9c79a8ebd18422f1a5accd1f0e06353c6a88a251a621aa25a5c32117a1222644483210f25246e116891a8e6b3ae475d87351d36211a578c08f04f9033e58882f1019e0b8a110cf430d9d086610c82210a212b362378b4b08e10ba658882e316b20ba219ccb170c4e149c19c480595721e42400c805100236546cb8d8d1b022dec6bf499f9566282a4a4c8d7147d20d6178823b05d9099e5058267141d20c6062878c8b633984731840712922c4a2d2c5b10b491626589858915991146228883487b711444184395872a0f6a1c7c38f1aa50cce1998d54906b2bc441a444f95e23c8a1fcc44f1d6a3b3a1f7c3ef133e0fe47244af387de39122f5c3ef1c85113e2f58af281bf3b4c22740dd81ba037a525ca4b162d2cd600a8c1e95bf062c5fd478580421e124aac13517960412473c52711cd1f164aa87c494e70c7459a497b817e29ca4b5c1b915bd03ce07980ef08a612521adc35916260d6c528878a91cb230c4bd421d8cc2087243ac96b10e921f60d188e48e270e9c43e46e7962e18a437343378e262c4a006c00d066d308e1d68c2294cb014c5324bdf8a462f7a61bc3a10a3a2bea17bc933083a24ec17b49f792de27da471c51f11c5248e4918b108a832c5c08981510a811d163e387450eea1cfa381c7bd0e05306604b812a8f871f0c60c4c3591ae23541494c33912629443b74c318cea1802617c65f0c0130b635a8788985719d41a94c2991262afc4c04c278a362c5a612c8931625308e28e8a5498433b44227405780ae1df260fc89914a9037e06f8290983b1d2439f4c1b8476306a3e2cab70f89306e17882808f8b1f145c64c198dfa208260bc50309a530560678ae0967b04ac59e812c8ff31fe44184c13918a2c4a532c0bf034e2992608c12b167e04ba547c06b00de0a022a1c0890a85219678a88651e921fd42be8a8f0b8e1fbc3678f451e522182607ceb9181b2bcc76685ea97db2174601493780420064587866b012e24da387c39b17da1c3a2f4c0590bd1302e03c80a90501302603a80810501301e3e987d105253016010801f003219ac3c24141998a05046614ad39e2a3c7479b88430fca15f454785c70fde2b4c35f4abb95761db2181cb110606300e33e8bc10f1930064678bb297ff0d7c3c94bfd9c9a24547254bfb8d122e46446879290972c543788b12884b39845c88e62882b109420a8b148887212c22148c791aa0cfa328c8c70ca12fe6588886b10a61e3a5fbc1e7167607925d8cb110aa62ec43b44bf597c20a4c46a89ac8df31f0c386897283631c5c37c87c3104106b60d681b105212fce0a7829497e32c3c6bf873717df36246cf46a58d4a2c325a1c0a70f651c7638e8b4297db26fc5894bb3936a2ecc4d64785890e1e12335c2a70cd52fae02082ff01f92fa630a860a97cf14fc08b854697cb137406688ea97c718a411987a897c325944b48292904325a438687668d571aac36247339b2a365c399882116492f7e21c8359072e29525edc13702720f1c24346ff9b4a1bfc6bf8d8897032c541c98b8107e92a9e4ad8aa697af14744554bd3867a27ec1634bd1938626ba069c0d317992dfe6d682df1b5520a66ca88291b2d0f8e17981e087c32c4c1f18b7f07c12f3e5e58868979b027c3bf4bcb817a02fc1484bbf977e)) (q (ReplayFast.packedGroup 6 0x1bb226fcb17161a16e44678b148603192c26f83008a6f189c29b8d6711311f4e16686270fa61bec67180a5113223845744d099626010468441cd962e311c0e68ae31aca35ba629cc53161935964678b150b722c320e6cb1716262fcc6b481cd167710fc5308c47161a35ec6238b0d087e298446688d311b233946b288ab1ae208fc59d4d7b948a290429389f30f060cfc1668d7b047e2b644558b3a9af710fc43e8ad9115635c65308ce51aca0b3443e8a65052135961668a651131339619f868914852cee1668ce5052107366b48a6117e62c5c6238761119e29145208527039a27c44f98783067e2e5c58682cd01c226bc2868871167608cc6b280a306462b9c0298b5296772c4c59d82ff0dda024428682cd161e301c3b380a51ae208fc12d8ae717ee014c0f98b529ae3189c30d4ae78c4e0a442408ae69ad32c5c58a85b916192fce6b488cf188e2fcc5718d6e97e72c4411d8d711626010417781e1018214a40f98b0c80c731dc0318bf29ae329846b48c471ae22b8c4678a409ae32c4411d82ef018214a418e8b0c9a9f353c6754d6f94822f7451e4d6d95b222aa6b4cb15162e16e45864d67888e352a6b2c1630305186e30a861a966b120459a82909ac739ac6774d6180820f8a383c0c518ad1bce38386f29abf26fc5cb836896fb34245be83de9abb10641554d5b8d5218fa6acc23f04820a426abc06f015222526aac50d098626d26a9c16703cd353602180410edd1c5e38b8b4a95d72c440608aea89d313a41f24d4b813e122a13fc27f16be0a026a4c63f1ae9350e346866a8f9f18fc3e7443d8a2210f24a2ce611cc616c44a28b249a831d2c2e34d3f9c82395269ece6b19de3a3a206ce61081a398a54dca9b19dd34e617781a517ed0016678800517a525fe72a897e99b735d466d4d37872a35d46da8cdb9afe2fc46c48cda9a6b3a8c607443d892a12441b8843c9a6336d41ca407f80fe1dfa57cc49518ee2be2697c377091534b6051875487cb0f945894d2b842201743d54d298c3e05ac24a46138c3e183c30243e798ee118a180c3010c25037606e82ec87cb0f9c59d83e49a4f035404f8124932326444174cfb85de08ec67d4d258d6a1cea691cb170b5a2c32690cf3d143e3cfa68ecb9706c1346e43884f49a3311145eb4d179d223a8c2508eb89a2b21ac32d4d1385fa0782688c09916791c4e02980bf0e251a3e18a81288a031a3c28048e1847e238235ec6bd0d8d21964328290806300dc0184d0f81462d4a27ac9db119e26d2182c30509ea184a3b2c0c105e21d92686c9bf118a26da685c4071c691f8e3f087e2910310fc27088809a132c4c27083de923f2314523466d96221dec3e5878c894b247c336413f813204fc25280ba9a0f10fc270891c9a0b08ec3c64cfd8fa633f2681cb110ef61e32680c235048e1e3267fc67910e533f638686fa99f70c743684873911a27cc4394cf9911a21ca110c83b178e088267bca51117a291a67ac23f19152a6e7268b151c82395454d469192a21a42679c65b136d088679a8f1d1e8e3cc411088be845f058c1174cf19b2a0afc6cb4c8b82c61462625c43f0b81252e21a894a98930b841634ad392660b1a432c4810d351fbe3f785c68dff1bfc4324acf8dfe2b4a4bfcc490dfe25fa3ebc7d719162b3a417c6ff105d1f8e62487e2865f322c3eb832e903b312440e46199892186218dcc8b06351f6664587d70fb11bde64587d70ded10ce62487d71916312c21946c399161b0a57acc8b0fae2bd21e6cc8b0fae0f3208dcc8b023518fe3eb863e87d71f5c64583ea8fff1f5c3ff400b8fae002c6b48d7c8afb1bfc2be45c78dfe171a677cc491d0133b63eb8d6699d71f5c6b24ce198923a0a348c8cf19c1140634885010ad525e6405897899d3270c38d89ae99cf031406d878e99cb00e406c4ce380720362670c9c30e362aba1e7c71b10990e463eb8c4919160e443f18cc1079d22fe37f87f5117d337e31e8d7e943f2e6c1708a1e99bb170411f848099b736846b587ce805300a41fe4cd994a61dec51f4cd794c207825b1ca51162629845298b6298cb18d463249e793ce16b451e4cd5919e26c2669c7d719161b0c31f8a2499a30aec59146218c4218bc5fd47db8fb60e52667c04301f933365308a3e999729444f88a3e9993054c3dcc0e90529017e3df87b8805700ac02f8638998f029c0308bf2998b27c43fe4cc381ce038c0f3417782ee057c28c4cc19c96109472646ff962e3e3c31b8f9085a7363c37f421986560b4c3c74217842e08640cc42bf85860afc14a4cbf8cc21e32571c1ab16191f5e6ad82351ab908f65878d811b1a2b8a11ac23d16221f5c11a8b0e997b00fc20283e099772f1c79a48d1919623441494cb98a2211aa65bc7df0d812d4642384428927124c5a8849488e714442168472996b022c2768ae099630c640d982f30182197c1764caf862e2c421e0cc8b196629ec1e04cad85262f843c94ca58c5a1cf2646cca51917322c0628c8c98df35d46c48c6e995717ac72c4b3192ca2cc2461c8c311920a4a2d7c62d085a18543018b9f0b5d32a63e387c90525329e23182b915693296659811a994719840674b61962e22641be8b608f6f22643db473f8f021cfa3c4c04300821e2264fc13518f92c1631a8b04960f0df431a8b06993b127c04c87b29937398420e8e629933) (ReplayFast.packedGroup 6 0x1c7c3a14b61962a2c5c2dc8b0c85031854047828085c72c4411d82f3188e05bc1718b170b722c32171cb15119e03041718d6e819f033c0e68b61162e16e45864b618d222c523aec5b916191d0e67f8d86819f2c4462381cd02de08ec5b08b151802033c57188cf1add1cfe4fa87d10e861d7439f48298c4e17fa350cd63194a24ec3f08829196d15c60d28cfa82df15c40b7430d9e3e3cc47a486bf061a0fa41dd8d410d423d1478a886097c738d42544b3b80f62192585cdaf0f592bd64ed8ba89597027c09647cd9ad635cc3e68c4a90e73aa475e457789fe028c59e44a98d9a358c65286f11c9a1f820b7c16f1b7607346238b1709522ba458685b9162a22f42744535961e18a41198be304da0a6a274c71f1b8d132e6b586f7196e337c57a44a9988e294429a4395961e338c14882ab849612a2004cacb001107f630a8be283e72c3c4398b0c82df2c4c6dd81cd162e05bc17f8dcb0f022b8c5868b650b72169c58a8cff059a062c68e864b173207cc6e48b13039a36ec6e58781162e2c342dc8b1519fe062c68e8b990c96169c5b28ae30f0605bc2bb825b09962cec68441f3961e18a4439823305560a7c0f981fd17ee22b40b1889911560a4212dc4e1059a0bfc0208b0b01fe2a9457e8ce3113233d46538ad90522096c61f888485572c4c1ca84e90555372e6238b171b0a2c542dc8b0c994f187430787a8872b0aac20f8394956b329c15b8ab499ff1e0467f833e89532c3c19184a89b9336ec0e686911b9121ce46c83a5073e21cc19f82cd113223a26e4cb17162a16e458647eb8fd61fa267ec71519f915de5588ac90aed33466ca8d97058a33426ddc97d161935a679e8b731e7d33865648a6e99472f7c23c8290959f113c5674b61962e16e458648c18892295222ac4ed08a91ede009800f16c1093612680130f6d0036009801500192226460818d11111c5e0b88716900f2c4411d8ca287df201c1f7434986920fba408c807102115f61a4881087d315f41f443a98afa0ea240ecce1103935466708e9499db3384749438f871e33b2199c33319d90f166dd83c499d7354467546378c6e2c5a3aac755161d2206330888099f335a45884cbd9ad22c424a9c95319f132c665e8b1298cb091c6584b0998ca2c5a56fc17d15bd1e1600f87848603165c1804031817e00c210cc0c5043101ee05e807a8abb157458b496b92d62c321c6c37f07190e1e02d8386870b016c1c246cb80b62c243654d5d9aba336a664c0a9199131be6378cda8fbf00ec09a8211009a01c2360c7df0d81371e4df8aae8d1f2bf43478b22988b18546224dc58e9236d26e1c36b06a504a624381289b830c1c179878c99c70e94671467b810e19ea03fc09300fd27464e88aba9237069448d4dbf834e068c1484af595ea1b02671c1a719c536f604680ba947b233c51e4db99b5634c26dbc29700de0a7a6cdcd9f0fb535766cd8c6e872b3574335427d82d209f2197c32f072936d652888931415129631684a49803276c600499190762642171cae305c5359631f87cc93032afc4c047df8fb218f43ef4cef937e23144da45c7978e3c7479a8f311e8e3d0c35f85c6966f327c28841e595d235ba023c0470529078e0f28b3703c50cd619a8cea96b32d646754ca59cda33ba574ca510f021e0c4618d648d0b01043428ae8989b0cac3b44ae982020bcc3b447558c4e10fc626837b09fe028c652824904961d6c3aa8ae89b67220c31c4d9b9b36367a031c063092936c61ba87ac9b5f0dd414a43e786fa0f9a6d4c8c50e9727c43fe45c7861a1a842be874b07d2171c1dd4d678a12359a38bc1890e2d26e64dc89d91369369e18e82ec9b4b0b442a94d9d826a084403849eb8f020cfc46189ea9b371cdc6c04d7d9afa1b025e6c085179936660f381691415364e19181249b23028c1918b529b17019407f4d87919e35ba6c2c8cf1add344e1078d129b07113c79a438980b60e226bec7cf0fbd35ee0a8829495a73984731893b15a5187e30f86029ab7347c672cb0d1a6628946ad4b1b99de109458d4c539caa358a174c5270ff907360e68b170fa60ba2625ccdb0c7a367a3e9cc4713e21ff445e8c5285d30ba40e68b17188e312c6bd81cd188e339457187d29af70bbc6b84ce5962e07341748c4b188e29446b8843f161a16e45b28b1519ea22f45228d6f13e61e0c67282cd099a22ac53282909ae329446a588c50e3e1c846b2c6891489352e4df88c5135d312e623852714a2231452242e996220ba40d28b0c92ff13fc6a54665962a392c378897e85d3199417442ef8c4e312a174cb1105de08ec1744bf38076079a470cafd154919960e688c5137e2c441778661135e03143328b0c8fa723146b7453789fe14da380cdb90789137e5008f3e83eb3cf45cd8f3e839b07345898c4709be35bc57181f51ae207d427f81f517e6311c58b84df1ade1e0c5718b0d16ca189c58987d300022b7c1bf8d670e02338c29b88e105211f4e6b2878115c62d9419f8aef059a1c043e94d7180821384684887f08822b626b4c7bf10ae1e3a6b2cb0f0466250a380cb65074a2b6429b88e083eb2fcc62381cd09be35bc5868b1315c633a417f804110fe1eac0fa8995011e1bb20fac1f503e62c4c674804105fe311c6b78b53014a028c587870100022f2c551470199d21e0c3c0833f172e301c38089af10e2)))) (q (q (q (ReplayFast.packedGroup 6 0x254457a407f9ab22f2c03f425b863a096a089c3f502260fc2636c85d18d924361bf890d07e11136195844c8efb02fc3be416f85fe05ba704c2331afd341630c882290fb08d4682475d90fa0d3c2d987130eba01ec23088649c0f19ac20843058c920c12702c50d0a060382701c4e10896342255ac3ff080a2ad2700c3290a9937fe1b983ff07f921f658988930b6601642848b1706fa21f26fecbfb040d37ee0d48df59106082a162c1b50521089e6ca8d97058a33c415d840f044d258e0e98baf12c52ad615e8ab4929f253c5894def86e60a52547c66b151e0a526f1c9cf0d72166a6f0c323161d2e8658b81851741086e10d82949783050c5e0414b82960a522a8c5570aa22c8a5e0c10d0ee12e0e071827a93bb2e5c0704903852a118c02883fc90fb2c4c4df887c8a2f0c8c28b47c38e3e1f0a470c1c11bc121f658983f107fa22ec49784a48b1302dc0738b56894b2774589444d830e0d12160c8550ed105563478afd02aa2a9215ec2c1057a0a521ebc9bf07ad0d3e226834e882305e415143d7918a26d21eacb0f06460a5a1e5c23f10f90d3e02c834f06be16cc6fa86530cba2e7c32483d511b20e6c63f8b1314be26fc3c5850900f61d7c16783cb135e26d406288fd0c1e10441f9837d162d0f566fa865d0cbe0d3c6fd88e110ba1c6c1ea876112b225745c18903046a19f45e085af161d0f562d980590a1237bc3248b9f0cbe194c6f18b8107a20f5420083d70b121dec33e878d046a2f0425248e191c20df458b48e19bea37ec28485b300b20ff432f8de5173e1dec1ea83d1161e37bc47083030dda02246418462882b28946a7441180b21054208868e8b130cac18a89230b1208d43074c83962e189c64148e1818a23826fdc50900b20d7c2d98b1314be26fc6f9837d162d379602c83231bc937ce6f98b129bf321446fbc86b0ed10bee09c82fa91c32c5c3248b9f0ca60f441ea88e1154a1874243817b0aaa2e826facdf50a362c5a36ec6dd108937d61a785c10c4e2c5a3ccc7990f462f045874df387e20ff445d892f0f1537c607783f091c30f5420188e09bd302240834d6d986a26da547c089151d2a1e52f83ca8ca32c5c3138a8687972c4c5ea895d064219441e54ca9846618b43014c7f847e09043af4297961e18a40c2829695cb2c3c3148ae497df2154654878c894b12945874b9b9ae62fbc698458d8b220fda182c58d06091ede3168c7e869f0d3c28d8b16869f1c3c3bd834e825302cc094470f8cbe03046b6434f8e1e1c6c390871f069e2c4c3db87d500b20e6c1af85b30a1237a41958769156221dc1838b170dd22da4403837d173610141fe47b780b22c3c1918de4869f0d3c2d9807b0ebe118658b86270f6d0d3e23089bf00b2256c1af85b30a122c5c1a7837d175222ec1fe88fd07ae295c3c54def821a047c1fe470f88c229cc62b8b1312b61c3c6f4c0590b662c5c3138de89bdb043408f83f29bd7043408f8b3e9bd32c5c641850906fa2d4c1fe809908c5379e38982909bcb142468745c79d36345c4378c0d01be171a6f1c051080a2e026f0c1b9052111861d7865d0186118421f84fd09a5367e02c8503183e24bc1fe4d6d837a0c7441a4b8f93e22e3a60cc133183120c616f883098df215c636c71b0f1924ee6ad8c6e902b392c58a8819102a3984731893b1cb224cc2f58bd30fd7367c1e242bf903631b415f4749957e1d243f58c1c8c3f35b4148427784ee097c301460f8c1e187a0f9c5eb03e5377e35e83889bbb14dc1774ddb94a222f45224dd992b225746ebc33f1b0904c657e8b23062a04c26eacc0b05290f0665083c09ba739bc40e474b917a1d2a6e7c4cb0fb2373a6e8c6f11c6d373e39b8cb69b9b08345fb4c25984a1dba476c89311d92dde17f8b769b972c5472586f10fc5341e1d18d069b932bbc65e4dbb82160b8462f4daf962a39342038c5291830eac4604da797a6000c67843e983ea3d1a1ddc3e90775361e4628a40879f215c1e7412d813204b26b8c3b909d1348e21f8d229a830f141f74d2389fe2d82274c0c109d134260618c1699f72bcc72c4cf580761eaa3ddc24b0f7532061848310989719d4432497b92f601ec1484baf975e173a5bcc72113d31c7c34446dd8dba27a2117c1af045d167630a842d0b392d863168b7895971d24505495384761682067cd23019d252e05e8aca90532c0c14a4807818a150a20dc7bf12f21fa21d4c3a908351d7603d87130ce9168621685a08e9b189c66e84848e872fc4698410192962e7408046d1973a1802303c9f312a514f617f82610dd913a617981a51b4d0b8e08d86a883e739640e6ce6f19d906b621f8828820310d42d040cf839a311c0678101035a2c5445e84e903c906b658b85b9161905be02084e101fd04060b78b17188e033c0808b11100e2b8c3a68d6f0a4e27d446c88bd11862c5416688c1035904066b888c51ade2b8c64040cf988e2c5c0e68b1305c62d840678ab113e21d745c78b151b0e2c345b281f31a1229844678a44819f073462382e318962c543a18b61019e2c5c0b7810084b70ee43684101859a2c4c29e8ae3161a169c2db8b650202033449a8cf50192112c56c825a8a7b311c6c2425b86a614f42e0410186020bfc16684e10082040412d8afd19c61874307844b113208fc3034c4b962e16e45864b6185c6311c0e68b6106c2) (ReplayFast.packedGroup 6 0x76c0f8876a9c5b140c02c8b1e92431c6449086af0b7d38ae0ec81d501fd219e09988669c530d7c2524e27988604542a24c3f86ae30fa5d5cbab0ed52736464833f13990f862c883e09c2f0b1c3378d24827b0c5409e83409823304458b4bbd815201cc151402d840e00b41a2467d8cfa2ef42a94deb889a08065b382009abb0234695c49f08d9346652880411625034e04280d299eb031438d8aa2927f2c542dc8059127e317263cc9f119b130ae61582908f7702143dd4c698a12049a62dcb17113230461b98c50956b118c55a808d04fd27be3bd89ee979b25a46004bbf9d5220ac3fc883b0fca0eec3f786bf176b3d1c79a8bc718422e9e2508ebc96b7143427f89b095af0cac18e832316222b5c5d84b4d98d214fa59bc103022a121a578c2f10c2a08ec57849978476185406b49939326265c592412b827213e409543ff96262c546f583ff0dc927f61aa8c3e808f1a3402389fc8f9b35743e64b09961234c2597c50d13b61242590cadd0435171e41d85c68acf276c2b34b03869e26fc5a6422986b20d745e58295090e08a2208c7cb16b50a9e1538410953b271c5894045808a144252acbcb0522014c18f499f961a0a5444180b516ad219614a846306e62cfa3eec8710a222e94238808d174d1e1658681a90b5a29f435185e48e4f33d414a46a785fe2bc22f2cb0d11060a540bd8b568b4b061419182a28ae72c0c2b9457f8ea2267a2b9c48710d115b64ad876088f70834441848708eb022c5704079893e01e423642c5913a11520bcc75f0589024e1068179040d01f6049807c825b04cc0964353810a2b820adcb17041a08440ad888282d72c5c0adc3751c2d003604f800c809f1604586804f0bea17dc5df80b7979629945e68290809f013c58b8d19173e194c32485e50bb217d452a804f01f215b42bf8b470a7e152405b8b17161a05ac2888499042e00ec0268bdb00e2056c59183150d4d08264ec89b082b30cac185404f8cbe013c2fa85d90bca19743248653173e023c1048359162603bc2d2849f08a60d5c07781591619082607880ef161a2c542d9820885871e1415882b51645082658a850918b5056658b81a911062e8c33185ad02f60a54026815717b600ec376807105fa056c0cc415796221f2c42b8b2081032c44427886b0f1d013e0478a550bea17642f285f70cbe2c4432e86490ca62e7c13f815704fe000407780f106ae0d64589804f04fe2c4445d8081153a1f543ee8b45161e21c4161408184fe38ac04088bb1622006471483630f5a114c0ac82bb0b962d1445d8b11003238a41b1850d0916028c05287ad04fe2a541048b0c81032ed414a404f962a38ac04082950a12013c1f885b31619055e2348e2108d621c443284ed16262cdc2b98a95153a126c1a988711626126c58888bb04fe05b423a847b05fe035c14a815900761c8c4d88487161a00ec0d4804d0e4e2d4c0388923062a055c69543539c4e0d4a432c017002200544328b1485870aec3354081962a2c446ab80a901020aa403782c312ce2e5458787dd159238b40628c1118f22cba716c8c5135d2ed605485a58f5a2e542b942bb85fe00ec376420983522ed42d282bb0412061c3d14e2b85fe035a714c71b018a0bfc06b8aed05292cde4388369192a1c6c59b4e278ada15fc7138bb5961a220c286848b014a028c5ab8187016a2ed2713c8bb0b9626c40628b3785fe035c59b4a5594aa0d647134ac18e3603145604e2794aa03bc2fa85e51c4e116c3d64e278cba2c4c52a80f101de0fd458a8b170a1231745864a558bea2e7c52a8017002a2c4c25788ab162d389617f866b151e059c1414a558cba256c2fa865f16222e7c4df8a550d362c543b088bb06d2355406282ff011e2bb42fa85e5173e2c5c68c837b0ada14fc2a48dfd816e2be252ac017002a0fd458a8b170ebe2952239c35d08e5379e03d8de6970f0c1c42b8c38927f2e1c1f945c3962629442e1493d8c4e22643d34347927e24f41a3469b8a561a6a0a2c08b09ce051407e407980f201ac24840a7814e01b424842e596220bcc17241b78522148402bc1b700ad363e58681a51bf92e965d2846a882b1ef45868d331a7610526b9cd73047a363c5034aff918a2bfa711c01f0032026428884909c4302a403b846a85970c1c11a82cb0f19387e589835f14a2166a215c42b06f61eb205dc49f013204cc05d4e1d8c6a125a70dc37d18ed386604c87b3014e049a70bcaf90cc52c2664687bd1a76353c6ba83eb1aba0cba28ecb1706f614745844b0586f62c1270acf47117f1afc45f4d0989ba3422709cb0d040e2f9c4414e1194a628fa117c0a1045e21ea49dc93b078934460998d109b2702746c946659d361992707c29110f60362706ccb314f61b0a705ce351b951c26384876685d310b44ad86270c11088e28d82e8843735146a38b0d0446086a66fc0a502491cf658781790e792aee2888b469197023c17f8c388fb70da44da88cb172d132e6508cb314f6132a37bc9c115750cbe64687bd1a76353c354863f0f9a35ac37b832f19be1f6a546c59115192cee4618adf052524fe4d2893f068d1d765898a5f18490d3e1a78b170a350d3e3ae834f07662cea6e3c133090e28b41b983f2967716cc2308b3a99a318a43014ca99176371a57accd10812089a4afc95f12b632a2516c417145901fe03f829087eb)) (q (ReplayFast.packedGroup 6 0x3ba61be849681ef03dc18f49fb8c961954591433d9626271c45d833c8d2f2c4c40586971dd10cf6589833d13f63baa779c0590a062d4a778c71b19f13bbe38d89db16013bb6243854f06ea198a775c4fb1dd3349451b4b2b961a06145954ee78642033a749c023003a2aea19bce93066d04be039812e9dcb091c3c741df84b2097c0ef48859b2a2b7412988849dc7043409184949dc3097c12c88969dbf34ec6a74ba986422ea26dcc701047636aa5f8cbf11b7134de11d82331b5634da76ec0fb12393b6e43689a48eff02143bf4c7d962e0a54288837508e2050c3314a4b805a292c1034339867228fa2a8c375162d14ce59185330aa22c5a0a4c1990a220bf40a48c7c995b2e5c1b14461962e16e4230489f97be0a42443c89f110e32b276cc9cb1d393b5e6c68da28f4f189c21687a69dab1a247084ed39d3a26cc4b48c34927b10b449e4ed1962a392c3788c529d9f299c2ba449180de02a42484ecd9c621792765c73f058d3b26435884c8f6b0cfc4618cca8f631ed43d84ba5885a18545d24ec793863b0e38287308fbb185469c8ea50fb93b0646c88cf1849241e02d88d906fa13f42dc890707e10cbe6998b0d1a3e0cba5f4c46307f916f652985bc923f294448f4ae58c4e2fa2556c6270ba90a8615082a9161d274e1ac83508ad715ac55689d2852f2c3c0c2802d15ca0a5c0378c909d7700fc10881e098bb2c541bc8c5c9d5b3ab458649d190c6274275bc89117553ad60d8833f079d255e4e18957186a3a72759cb0d00b23ac658681811d5b16e41a24eab93b6172a6e1c3571b8533362938563199934e6011801f02ce220c69c4ea594c2294c45943df94c234641ef4ea1811e185471c476d949e218c4e58aad0ed93a7e02d8c4706893a764d88bd9135d1ebe3a887ae9d33264c758432f944a0cba74bc51117493a5629c8b449c672c341088e3297b7235c1964afd98423034567c451159d153e5ed854f0aaa2bf2658cb130b220e6c658464596221dec3224d2b811634aa749cbc50e753a364628cca9d170b140f049ed93da2c5a350cd630d42398a744cc8d1ab53a162c8820d0f553a0e79a883d1c291f6e25d88710fb53a0658681c100a6145a73fc02108e939f606180c513591e263c4878b0b26225a73dcb170b56146c3744497885a144424b4e798642357a2f3c6270bcd378e5898ab313e21d446da4caf984a2c5a624cde3162517262e48b1480af032c01b805685831efc16047b18f62312410d4a9984762a62294c3130ef62c3465785288acf159c58a4e778526228c6564e75846a1f2c2644e738d1222c265ac133196939b60d28d60992332440bd82949cd706a45bb4e6993b6399e4a88cee951716441cd8a8a9ccb1c3c5864cb981ae32e272fc08f132d3976313842d14f933de3448cf69caf137423a4a8995121192729c04d063d15fe52f857e9ca3139c6c74e4f8b2212bc67e4e498ebe0fda022c04508d91d5e52a82910eae121a612cb150a120df462e4bb5962626fc6124757961a069c19180530ead20be7478ea910561fe441d8bb5105d24ce0618aa48d43358c35089331cc1391e2508eb89c5f0cac18e867c9c3f1de447b4dbd813636f2466ce311c5d181e46686068da31b443024e1d935a2ecc4da80c510e211d270bc37d0a12125a377c187030a1bba707c627162d380e3138b16827b0ae409e4dc9886a34226e3c51b0cba0bba23ac48708ea0a520c4c18d031205a428f4aa1961a16b45504bab96262eac3c54d4794c60a4267ec1a914b92dbe5e5854292431e343c78b0d065601641a281aa88b318f44fd8b0e871f0e3c6a2833315ee347c5b78d468703010c1c0438380860e0a22bc45908ad231e4908b128f83371c58a47498f821d221fdc8c707f5338670b8b128c3f0e64701435186a2187a52cc4a514b1015e00880569613238470743cd879a2c2266fcdc9162132a64b38ce0939b05c44e645178a2e2c32049c093161932061ac8e1e92c7073c4b14c6d98da2c42637c95119512ebe6378b108b1b0e6c2c64a6b89e23202403c71b100d1eee6238a6a8307149412481828bab17542ff467d8cfa2c4221dc43b0f7501f605e807c8177022c05d4095888e093c06380948f4b2c3c5d787a48d37111434d4c038656337a486c50d1219266e6018b10903f0ec44cd42bf903e0afa0dac3b30369230629188c092af255c67e424d801e0932444c17d111112c62588eae9a8702345d24b91803a006410d47098046007c10d448d8c6a1232262c04110fd0fee3c1833f0f020c845c8422f86ba126c56640fb899e130411784c501f618d458b40fb962e2c3405183fb0b4a19ac01183750e1103e607c80fb0a7d24a65288694845f1304267822f1a5a2c32117c4cd098a08c407d892904620e7c589822f161a03e407d85151b511c261fd80a30a22387228acc47162e18d428a43fb86460d0a117c22f162d02be6a182a2804f03ec01380ae805f0fec01783f08687028c1a146f58dea1c225f1cbe316252fbe588877b17dd391658a83e706fa0fea521cc4714853246103802d1921115e1af845704fa282a721c35506d911a630a8233011e11a423680d702462a3a025c04b01f938f603b806b053138ee0548073053112c675884ad096115ce02085729c730d642344e3380a21412718cb0d063a1a8a717cb11067e2ec419586a283b7) (ReplayFast.packedGroup 6 0x175c586831d01821c6c71b8aff138e23142868e9d135e10c4659811b19a6091c31680a3054e2c72669cd33071e10546bc8f25118a3cb41f78d411b72336c6ad89ef0a4e2c5c313861a8c8b36e41f745d78e3636ac6698cb302361ef419985d70f7e191457545d79e4a175a669ccb30236105249dc65d1a0d0c666998b0d196629ec669422d9b5634cc1c78b0f1afe3c5c6468349082a0c620ddc93b1a660e3c5868c8d082a3c9467281bb045a36320ddcdab069232cc3808a7b0376334c6138ca09b1b1c3c5864ce5845a34cc1c78b0d1e4a05fc1f787011b561c3a49dc22d161a2bac38747b7866a34cc1c7817f191a356a116c7b7127608b40738e370ef627c4134493b95d603045514529918a1962116cb11191a1054699838f1af236b479283490e020bc4796822d02fe356c0738e37018214a474647b78f6e039c7468e36913734cc1c783351af23c946bf8f2d191a24ec1f747b78f6e2c340738e370356226c3c0878312da15c4575cd33071e0cd47928dab06921c04744817e92db231474a489b9a660e3c19a8d791e4a36b41a4870115d63cb23dbc7b706261dec6d68b111a660e3c6598f1b02360d2420a87011af22bac79647b781ce38dc46280e7199638da2f6c4ff1b2117864b686f88907200424145d7869206ec38045158e020d22241ceaf069109a652b82688633281c3804269918a28fa0ddcd790479039e07381bb1022347c57b8333066a05fc6468ce48377039c68f8af706660cd479240e781ce34cc1c740e7801606ec18c8f3b102209a479c80e7161a1c3a134cd7f04d2281a18ccf2710223cbc6bc8cb3023610520ddcd771002204418c8d72806f00dc0dd80d9874a036218ccc8d082909b608d87bc84d3323420a417f9af23d2a073cf3b0afa36b43bd8f39045a35ac6c683191e822c344678f4d05ba039c6c6857d1b5a17b40bf88cf018234b424185151add05fe2f085ed0bae0b7418c822d014605fc3db40e794a633641348b170b76149c02681850c52081c3738cd117ce039c136889b05293d3621688cf11ce336244dc0970b4909a6467877b14a62c5c2dd8b2a82ff05fc44d826905453d2e6ba82d29e8327c43714f3b9e4a32cc08d84149e7336ac2be8f25191a1052799c51b19f93cbe5878d810c7a3b5a796cb0f1afe1cdc76b4f2b8266022c0844d8d9b1a2c32793cd81161e002c31e88029e4b002c6bc88009b1b32343de83331e4a2c3c6bf8f1710221054503cd791b1a281a792cde51629255e38d89569e4732cc53d831a9e43121c0844f1b81823c5c18c85129e330e3c6b5800b1aee200278bcd7f161e002c40188010e6e35ac6bb4679962e0b3c0c081a30a4a19e47838e128b47168c2ae4f13874a3c4a705ce0b16251a867258e55162a1a8458d8e349e2713741cf804108cd3c464e3871b1d3919b642a866c820713cc0814d938a06364a6f5cb0d0656061c6f54f0f811e18545a4c23f1691230e46189ee9e1b23642908efd93de2c4a1ebc50d07ad364e02c8d928d4f1a9c17f8167052a121c77e44c7897e131c4da454d8652189432a854c9e1703a41414789894a1e2276ec31514a934be589876b0e760d7c599437186e2121a39ac8490e69318e26e8edc8c570134315493d80460dc220ec41d0eed08060da8d2e83a7318c5864175961a16e40c2893d06460164100416182c205d42968518839f073c0e985ce979f008400f8487179d2aee2168aba9e133a6c192482986ba16444144e479d0e2124723435381920d4a764c7bf109e3b226d7ca2516192c6e6d78b1b1ac536f6154849f1b79029e04c80a716791f8630a87e0994b254427a47e18c0a013c28d860a8b6b358c6528cc10fc1143e28785b50a9938e67818d589a5f14246974c5189da38e249ecb0d00b216e459541b7962e0de462840dd8c2a24f201cc291007206da009c0150026198406e4c8b810605ba613cb110ef61aea5f6cab30da12da63a38b6911160a4a2c3c3a30cba161a40dc51b0cbe206a5b9c1a90046007c00d85ad0bc9288e2968c8a8d772c4438d8bec8d030bfc3404651984e194234ecb130d761a7240dc23b15c9036e28180db086a134a132c511052a154424a41938326063c0c8826504ba2dcc51142ad90360ab45874ae5885a2b92783cc470b5a35ba1a2c20106893c1628d8a3e9a17393458a88131032342c2f54371803a0dc424b4e83978e3a0a03bc0a900ee11ba781c4ed1d410d3658a84fd069930ce6198b129e03023c77fc1351dfb00ec0844a9995322c4277dc9f10d293be658a850318b931ae0998c6a9deb2c541bb8ef49def2f2c0844ef5875a0fc276dc01d08e53abe6b987008ecb08f45038d8d0eca35fa320ca51111619025f8c323063a2fc2302c605173e180a264c8a5099116a64d28edb0011168e2d185a91645191e4e386469d3314345a94d43803200845e844918a22350c14a443d885a1f644928d7e853b18b421e409b961e026c248829c887b10b421e486390a6218c5924e5995f2152208bcb0d162e1b9c61e8117052d0c4674c8eae85eb0bd4326859706213826286899517662b821e5c5250795205e21682910772034a409c813102e330472c4dc9848a3722647c627191d368e6d18e091b1934de659811b16b2356c69b488585fe33c401d88849d270d5c7494d2f8522120469746a9991a1aa2775c1851d59))) (q (q (ReplayFast.packedGroup 6 0x377e6ef8380868f21b41a349a7962a0df4284893e8e63271c38d832b00b61cc409d80c1063d03360668a628b3f06a42cf45af846616ba2e1ce71134e22742e18acc934f269c0d5832b00b618e458b4e7180b6269c19581ab045e18546ae88830c722c5a4d3c32b00b62ebc58b89a7159a170c02d832b175e069458b8639134e2b341ae88831ce1170e58989c706be170a73bcc8f1d822d6a738c6151ab9269e58681a5113a18e2419c0a51806269c65e46fb867e20cc37d4d1b962e189c44c8548980b21c426e89b4977b2ef46024b899712346a315c01d0036121c061862a9cdf2c3445e8d6f035618e458b43e187c22c4a4b3c96718bd158e293856314c21a5272dc799162d2aa64ad8aa89afb2c3c6c0863d1af9394e09d8ec6953f073454f8a56973718f45cd4e1b8c7a325a6ffcf29140e3a9c25088251d7a37ee3fc8c211d0535466b58d508e6b1cd46064de993b62a4a6d8c6230c3a2c8a687ce9b0146343c7538e9909fe20ac4378ec517523c2457e4acf864a2bf2424c8490e6a3afc06f83db1d050fe675f8eb907f2037c56749c9826637a2366c08f139112a671a8b130d9a12a452b882e9b5b14344ed80a30d1936961ae8143021a2c4c3fe8527162e189c3314da18f0228fa6c6cb1507e616e45864d8b91b221c425c89ae9af3084402880709aef0c2c0844d179e5a35ac6b945c9962a0ebc2e445e9818217a24e6ce3f1399326e42b8ec2993335640804c71863a31c2649ceed162d31ee032887a886f027c21b4c5f938e06ea5f6ce410d992efe0cf876a8e6b1cd47234545962e1dc45ce854497070604217c42f19252b4e0748b829497185c5f64a338b5a31ea515c5b900b2140c6ff4875911621d23d1c79b1bd61e8a50ec1a90b2222ca425cf3d143a3cfa2c3c5910b0d1a4e74d8d168b0b189c70d457b98be2b4c58984071629042e0858c9b109508e66e982391039144e1be86350a1232621d3c6cd0952295c74782e79e522efa154c1cd14ae08e66608e5480bb2c4418b80c70a25015e02b8290805301740144231846216041d08b0d05520e9c588823901820b9a118c231161d0aa658b85810552292c15483a307362c545198b17146228ac5868a6714d216142bd8b8b188e26e46bb807b095e060447184c50aba05a44288a1d0d2535de5198b17146a2c342bd8c470c4e1c3c03d899b095e1c8438f82cf03020a4c29f837f15bd292e4ad84310bcd0aa61d083a71ab108c61d083a704622c5c31a8b0d0af6311c2c281850646292c05182a90b491e666238b0d064606140268344889b1e6c22687989aeb13743344ceb962a005c00a82451df12dc609a8e52920b2414480878a95ab2c3c051894316e22b52381c8d907323bf217dc2350656369213cc15305f509ce3818ceb1a661aa207fc27304f203fa1a2c3451619356e288846c9aa3359464b89631a8718f45b240b3961a016418e80b29a83353c5124d318f9e2892581ca511be5129e58a875f1849128e4418db11106128c2538bfa950f2c4c5438b029a0f0cac5b943d5961e22941ea4cef8c4e0df46b34ced8c4e14241be8b9299cb10b43138d590fc1336e313861a99a721c415d4c918e02342a11ec88704790bee1e3815105f51d8631482330fc1190619087608547189c586818501462d84151868d177a1902646c50d13b6323a631c893137e1e2a543cb1311262a1a5b9cb731619316610b8b73840e14140bd804d0a212da64ed896913592d966bf87ce917322e445b4b598a1a13fc3ac4b1d8b5a37ea579cd890fd52af64ad8cee8307058c0c14aaf80d2362a08dc11b19d634cc1714a5b9a9236ba241c7ff090514563eb888710023cb428a47dd885a1f723abc75716191a5e4068696863709b418d4a579ce233b2511ce711aa12076738881c940f39bc6a8481395e6204a4e9caf31cb517ae2f58812939b17ac72d43c59b420f124b1cda11a610e3e1c78d7691a30e3c6bc400b871e002a199c3331aed221e1998d788faf0ccc00547cd8fae35d2381cc8d0e051ef664687bc8237046c3814765910e0a4a08bc117161d19b600a89d28c8b1efc75a4297852e2c32320cc9116190d365b28b15069a06041224353802a0d4a06dc66101b518fe5b48a0c85830b04588418982e606222ebc8d11ced1536285854c82c306e40b04013849e004a0d7c1af14450cde19b8b128b7b007c6a144eb9de22c4220ac42918c50f7e52883de87d71c6c57f439d93e216f21a4cabd14b5015e1ce805681a710bc06943198cda2c4217ac64116250bb65b98b0c836713ac17a41ad82fa27320bfc963161d039e0d68ca1191a1ef41998b0d144a039c68f8b591e4a0f0431f817f1aea35043e68d330365039e0d68ca1191a1ef4199841501ce0c640bf40e7961a0d240d68ca1191a1ef419984151e4a0c7406081a505e6039c71b83ef1a8236e4176865f14ae1dec4628b1713de16ec2938319162e0c740d28cdb18b218a40c28e12869306b465082a79b5632343de8333082a3c941a48701063205fa0d9ccb314f60faa0d6c5d7035a197c0d98cb318ca046c3de8333161a105478b84e91af21d9432241bb91762aba0d6c5d70376039c71b8b0d054e23143308d33071e08745878d7f1e2e2c745878d33071e3c5c6bf866113de32342938b17082a281c1f78db903592c7619a84e9140e1912153c0e70376) (ReplayFast.packedGroup 6 0x13bc18e8e5d04aa01e46d9405f885a189c4a98981119e06fc29c831d04aa18e470c815a80731c0c2e187bf0e3632f458a8039097a0d5a01ccb15162e1c0c2e187bf079e0674036837d08c2189c699871b00be0cd446889671e5a35fc65e81bf00b616e44c787370e0a3ca42168f15049a17fc01c83eb138e2944286849507e6122c63b8645113a28b405287490eb6173c3c540398a363d3c291842d09423a1c3138e9b162a16e44c780c11c9a34cc005833511a220047628b131c6e101c38a8039102220646c4824f0c321fac4118cab0ff207347538ebd18422f1c322850d09ee141c4d685391efa1b444c88c85114e3cf22ffc703162e170c3df83cf033a01b42168b1506fa1184313871b197a06fc02d85b9131e1ba42ff80c117be33bc01c45ff96260fac422850d0bfe2be41688e328b9f173c44889788c8b2c541be83e707e50936462824d162501b638d8cbd162a03042dc87bf079e06fc38286210c8a2f8458988d51766143463a85e900da24fc1b98ecc8b87215c381871b161e1c6458b86290b862c5c2dc8b0f030a016c19183448b872c5421685c30f9622a22e1cb17161e061438d870310ae016c3c783cf116a06fc6db8e9f0c72313c44185c314f926065f08c0092cf1c6c42b88b50e362c5c381885700b61e3c1e781bf1dd5241e45e8907162922be29c89ae849b233c61a8b15059a03045ef8038815b02b412644bd918a12f2437c3211a192116382896c8eb7016c0c382048e931d245e2875a905f16d474747a19a7635023cac1a5035619f23adc1c718591d260e38d248e8328946a447318f8e1e043b44719846a3b92238c8ff123211c225ec3cf033a0d9638d870516950d5e060836518e20d5c25e436581821c0c38d805b00be2c3c18b83648e2b289468f86a91a911c163e38781079d1c0e03587bf046a250c58b46fb8eb6364c14846dd8e321c5434441258a06091406a81248db322f466546af9ac6288a092c06702491a5e06280c10f191a365288689147d18864628f108bcf220c3ad8e2c81ef23fc48c80f68b930e7c45745c398022f344b28dd688e3398c23844db814a0f5226acab31951130667d8a9e855338fc15444b59a923592248ce4d1c822a6c11c8e5514463a9c415886f1bf511c67258c52875f0ebc381434b89fe349c1a58ceb1b7d0e0658a8381162d0e8e31c8211191d0e06612846104890d5e0cb83568553274c154434d9d0e20ba137ca67149a290212ac50d09fe2eca075c6dd0d9501ae07588c500d5047e313878480d710b438d806b138612d438280eb07020e2436c89e516b60cac02d811f112629441d18d0d185209bc2488255130a21144898ddb1cde2c5c293862702b50d2e58a834d1d59047e03589c30e362d6c38280eb07022b34195805b023e0d2c4498a5117560e8c686849111f617221d1cabf12ba0c843448aca869701ac075871b13861c141c08b5b10ae016c5a587810e920d2a1c0c857033a1abc3988bae86973644587411f80d6270c38d8b5b159a03ac195805b0b22047c6718d270cba0e8c33a8a5d162d047e38d870510ae352c38b8959067e2ebc398819716962afc3448dc481d710b402d832b01d6135408f8b130e3601ac4e184b50656016c5ad834b08e20e941cc839f1a4e133c58a8291063e0b3c25e819709820e2419086d3136e0ef448983810f2a2902238ce8300d611c458b434b80d6270c38d8b5b10ae12d4195805b09b6247465f84d1033a300c1c48781142a0c841a586fb0db22c3c4db8689111a1e4c4f2898110da242c4c682551089136e0358e8308e22c5a26acec1162d13060cb87a11bbd12f638d88571ca512d60e1819f1935047e08f88d916261644020832b00b612d408f8509119e2c5225ac4bd041a12d43a044bd8656016c2cf88cf162912d604c8b52823f047c58b4491865602645a9411f80d6270c38d8b5b162616440d480410656016c31c811f05da11c41d187410d223862238c9c30e362d6c07089af1d3a2c4c195805b0c72189c70c811f041a220c489868d06ea3b8c04f806307ca37644b584ae80d701ac216411f962a0df449f406b80d611c426c8b13118a01ac23884d9162612f425d84b9096a047c24884c10e36259c65744c1962e2c4c5b384ef00b613045288b130e360cac50a8c03184a2c3c62f86970362261c2268c4703c91246035847109b6135425a811f04e22c5a238c471118a1242260c5e716ea01d2248c06b09de047c38d8e9d041a084458b8e7688e301ac2768b1286af067c6ef4271841a08443108c8883df027c72740f79cc6392c0f940eb81d603da0d7c8ef11f626c208fc32b00b63a0c31c8b1680eb189c28d860880d7185438d84911626047c03a81ef113a311c56689c70b86010c035846d08e2220c1af8357098216cc58a88bb04e2021c1308275035e296458488fb160113064628da4823f016c1958acd0c722c5a035c49f00d611b203acacd09221c6c195805b0a0a047c30a8074823f18545898a51118a22744e3805b08da11c4035835f11062eac6d2811f021a23fc5c083f30982143457f4b2f965e2c0203ac32b00b62b34282889d08da098470187e1162d01ae195805b00d601d46348127162a22ec5ad4acd835639c2248c6151d122b341ae8211041a1242566ce89113a2b32744c32b00b63a0c31c8b169d072b8c738c1a5175d)) (q (ReplayFast.packedGroup 6 0x4e40888ae1027204dc58b823506120c2c1958639042611ec6d88c41188604542ed866282231a2c01a889906de08e431c832b051e0ca408c81110f1e1f9c24487a50c121d6c308860d0b4e04c206fc8cb1c6a01b465087bd1e4632cc6a088870e6e368c6dc819f1d0e1dec69b82a91c7e347c69981ab0fae200440885eb0c3229ec5898b17144a08d402d8e9b1cba128441181af09ba030c2f684ff03de04b423d8d7f1b5618e46e7832b17c60c2c64f85e503ea311c2dc85ad1b52372c7a780de835f067c25088cb1c6a01b465087bd1e46350444387371b4636e4743877b1a6e0aa474d8ea71d7a10b458b86271cba38fc4e98d1f03561e040ce87d7100220442f5861916262314528823500b60e1c28d85ad05da098443884f109ce1b7c0d78b5b0c121cec1388e0107461834021832b062a19cc18581e084c32c5c036819f11963a1c65087bd0fae3c8c6a08887100238d439b8da3102236e42f58619033a1e040d5877b1a3e34dc71f89d31cba12841548e9b1d4e3af41c385ad085a09845ba8d5d0576179211ccae1027204dc58b8213041a075c23d8b3714d608e21b7cb17077207bc1b78c411886174c33143879d8a128474d88231a661cdc53d8cb31626231458b8a25046a328402d8f4f070e3d3c7628b13118a294479488710dbe06bc66a8f7d0f16245c4898f150cca137c522438783de36ac04083c9115e27144628ab313e214e45378ac312820e1a1e4cf7d087a2bf465b8be31e110e1e32d8758849b3c4c4568afb052108e66d88c430cc508c602d8b270ed20cac31c41ef85a20b6423d8638833f01b40f7806d033e08cc58741ef962623145288bb5032e26fc4a781ef162a0e1c36983bd070621543bd834f0d1a1c7c43e41ef962623145288bb5032e224c4df878b11fe23ec0f789f513e62e5c43741ef962623145288bb5032e224c4df88b10499067e58b819f134d07165cb867c8387069c018419f80da067c27080410a79067e03681ef033e071422680410386164477041c380da07bc58b82390c4e29940e1852713e233720e1c06d03de08e453281c3038a1af458b8231047e090444c874c877f216452786f685fb29444df88ec8473067c0e2844d008214f41e48ee08463233c4ad87051372190a0f7c06d008207bc270853c81bf3df47948e911d523af434980df08a2264478a8bc683df2c5c11c8e3705fa1c4c2c8851b19fa0e841188d710de6247c5bc81ee84732c5c03683bf0a36148c11c8a651ab10efe58b83bf0e161644799470b877e29940368b170c4e01043858cdc8de706743c08a3917520c8473c890b031627aa17eca51119e0bf44fa89f3172e357c07089131bb10bf66ed82fd1b42244c5d443bf80da08e438983a11ab108e60208719047225445c4853c84733a6c020870b1efa3d3c073873719421ef47918d41110e368c6dc85eb1d8a233c11a8d371c7e274c11c83bf13ea27cc5cb80e111f6245c4898e631c9637646eb8e550de6358c5688f151bfd0efe0738ca10f7a3c8c6a088871b4636e42f58d371c7e274c11c8e9b1e9e233c020805b0e2a29841df8a451e2a39846ce84711a4237fa38cc8cf0ef633646398d8513e6244c4ee471580823b82385cf410e0a2984770470593e2233c5228a3f121e244c32c83fa8d5b23bc47f8d6e8c871ce45b541ef919e016c070867d0a1a244c1958d8512d62d4c28d81ee8bff28946e78d7f014616941358ac08b3b03fc22586d08a53352469986c2892b2c5c006842d08c22f7c24a450786b20f7a24ac521016d11365298506880f190c60743858a361632036c06d11962c4a105c5ad0352082a064c43509da0f2c0478ea1019205ba17ec19d129101b60368b1684bb215452f87ae83272c3c3df870b101a1132036c193118a29440368b0f0c52016c2038a3f14fe06ac595419380da146c2ce8b0e80db01b431381931176097421686270fc1097652884071b422914487891304ba27dc32c87b484bb189c2d041938bfe10b4525862700da016c58a85b906fa064c21686270fc1064e52888c5080e368466c8a45147e06740d5898f0e0a14e42088ac7032605a428484951b1a1614132889d0076104c71981e706120bf419481988327294458a8a1114ee097429487bb0a1a29b453a85850d5a1b6c0c983848e0b189c2d046bd909e21ac40487968c8b06740cd884c8b9f22ec3bd85870d1913be45d88750b9e13ba2ffc7bf09aa17fc5ce85a08bff1efc26a8aac8b9f27e465645c39196382a2c3c71f16d1141e42a877b0f5d13de4ed819d0f022f844728c6689df1efc5598b8c897b071c5df410182860434331406d8202016c5878629080e2314191806c880f149c4f885d486cb27c43e24357972e31ba102cb6d17dd040610281010f7e13520fdc25d03f6243c3dd838d0ff629c2102c1010f96189c21f86150c1624d4102424f8352161a102c4dd13e2241c5288a7f087e189c02d84ff123a003472e8e2308f6093c0d4887b03020812127cccb035618e410285e50656060464f824f061505660ac8c9e849f2944522800d1b921c7c4d48b15147e368448788b9067d09364a7876f07121af41c1407980b6311c1a2406d94a2061453f834480bf36dc6fa40398b861c0c38d87050f7e0f3c0ce8039119e0d9458b8627197a016c02f89531302189c38d842d119e06fc2ee8539115e) (ReplayFast.packedGroup 6 0x75e6cb82ad1b2906460c781910af5042e00c801b0215071e0e68dd1055106be3198c4d063d067e71f88cb1c6906766318b12833708fc2328e38832f3a1c2508b50832708d406282d91a0505fe462877b1a061c7c3464159983a2e5a0a6c9c5069104de1ae847482632c5458b8cef070104962cb8a6a822b27b46df4111842218e206fcab30ade2e3a036c42d0a222252034cd2b18f901964658b13118a38d40cf8e87162e01b465087bd0fae3c8c6a08887100205644658b13118a01b411a80df022a01a40cd871f0d1a1c3c36586d30db60ef453a81111626066c38f8689123e231434681a9018a2c5c58a85b914a208d402d832b10da37ac355859f0f7630741318b970002222c0bc84bd0f161dac03288711c560e0a088c769162a2c5c17681a90b720c1c0a68461162a189c284893d00ce129a034c11501be232c0cf806d00b60bec58b8b150b7239347438ca10f7a1f5c7918d41110e200471a87371b4620446dc85eb0c320d140c0811100d210d40928d0880d338d465087bd1e4632cc6a088870e6e368c6dc8e87144a34cc58b81751afe04dc1548e3f046a13547be82fb0b720d140bd8ec90fae200440885eb0c3229ec58988c51d8a3a744e2806905ae06a40d387951b56266c7a78b8310da215468f8dcf17c63a3c7548ba710562bf472387e31cc616c44a28dbb068e2ae45628a1b0f222dd44c98bac80d32c4c4628e9d10e23b1439b8ca1162e1ef47918d41026e08d426a8f7d05f616e41a2818105961f5c44388011c6a368c4088db90c721a8c0bf802103ea04c47a7851b036a2e0c0c98b170a36075c724806900ca08e20c9caaf02f21d7c61f41319d0e32ac20681cd0bd618647948e3f1caa358c098417f962e0bec31c85b9068a06041658b13118a294423d888300d202fc04588990dda075c7248a3f162e11ec05f8b8311cd044665087bd1e4635045128d331c1a352458b8b150b720d140c0817b02ea10b41a58ec5022105665878d81047a06141918db9102217ac30c815902fe091c6d58323162e061453d8cb31c6a2c4c5128ca100b606743bd8781035634cc28b83451a3e34dc3608f4f0fa638fc1548be31efa343c2f684f682ff05d458a415980b63c1c1a2414d818a327c58988c514a211d42f2848710e20b84434804305ea1cec10f8b97038e3b2a09bcd3710aa21f2098cf150699045658b80df162a232c58988c514a201b411a819d0ef61e0436581750da61b5c1de87630ff6045438f8c55106e1a2444584bd07060bd44ce8b3903b60e344bc87a507161d3c0bf8a0e822b037c0368b15162e016c0d5823501ee135408a8ceb103e326208ac05b00da067c4658ca10f7a3c8c6a088870e6e368c6dc87d7100238d440880df0ef606ac69b8235162e2c5407b84d51d8a2c4c4628e9d10e227140ce878117c21d6408a8f4f0a1a16e40988c7f022504c658a8b170a1a16e44c78487162a2c5c612846112961d7a094c12902b211d208ac50d1efa393471a8e3f1caa3a1c1548b15162e05d46bf85b9131e34cc65585eb0c323ca408a8f7d1a3e29ec6598f29144a08d465082d11b5602046e78a171e2a12a208ac3450d463acc5a98115004210340fa8d631e2a0d3208acb150b7211d42f280bf179601cc0458b83029a317207bc5b9131e39746768509090e323c1d1803b06560474185886881bf232c58988c514a22c5c036823500b6037c78380f7018a066c38f86890d1a33dc0d4851b0e1e243c08a843509ba26a44d08b390b7e2e5c02182cf183a37ac3ad876908f60c1c09b411580da232c07b819b01be2c4c38f8cf7046a23143468b1700b6244c47f82ed022a13542168b7500e9045638780c51cba064c243832b0ed20c1c64f88691c3a010c4ce833681ef037c03682cb05f6232c58988c5162e3c1c0cf805b068a05ec0c08115086a13740618c9f08ea03dc0d4851b0c7204dc0eb823918f633f207bc06d046a2c5c0cf811509ba037c16580c3193e0bec4658b13118a3c1c02d834502f611d472e84d51efa12c443381f5030a35fc65087bd1e4632cc6a08a251a6638346a48e870fae221c4008e350e6e368c4088db90bd6186453d8a511e523d3c6c28695123203dc4f98825035e232c5898a510d2a149c356806d046a030c0cf84dd086a0b2c46281310d1a065c3b5835f0d9906be31c82d71b5608143a18d1f1c7e373c2388dcb1d1e3aa478a88488327397418f8133090e05ec58e413789ba2abc584887b187d04c626e84351042024411c868a822b2c5c06f806d05f6232c58988c51e0e016c1a28185046a061c60e8ca10f7a3c8c6a08a251a6638346a4818102f63b240cf8e870fae221c4008e350e6e368c4088db90bd618645288ec5085a04444ed8ed30b0e26b44e289bb17ea065c3648115035226244c387a30326202c4cc41159626294402d81e50d5a1a545338a690ed62c942d48a01158a20144c187a2822334cc39b8a7b196638d45898e87162e328474d8e5d0c4e12842438823063e03045e58dab133610ac3a18855093e38fc1548d1f0f0a3a9c7a78e8d1d7a0f2206fc8cb16262314528819d0ef61e0406f871f18aa1a2444584bd07121b4c1de83830ede1dac4ce88f51171037e0d58781033a232c58988c5033e2c5c036823500b6037c4ed84d509ee2f846028435018606ec4728293059a2084386809115c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2148037162e18d427f8b05005a215c0518323030a1f2c4f884110eaa1fdc67383431a5a2294057400d988e3612003c02d006e028c1918b170c6a061458a800d0f96233c38d8acd000e10c44b7897114fa0cfc5d780930e36233c0d68b2f0662127c4f38ecc81272c4c77d8d6f1e0e29a43cc83450d4a3b340298c890a22046427c850b16b63b244de882d03660c3c6c74007805a1f2c566871b162a233c42b803706462c5c12a80071ade3c1c2168d010f320a8a003cb17006e18d4051802d162a233c12a8b9306f62d14589871b0dc21f2c5668323030a2acc4f88411085a2d8444e8639040e014c2db85a714fe0f5439c81ef000e06cc0cc402d805a2c544b78971067e1b644658b12805b2c544658b13117a332c4658b13006e028c1918b17035600b421484ff0c56030c60c81ae805b06ac58a88cb162622f401b8323162e06143e98e5d005a024c6468e1c840b233c4dc4157867e07120a4c0590b721a941d140f7913a1e3c3c6832b03562dca01bc037162e03dc3e58acd085a189c2dc80590a12327453e888302ae142464e8ecc81ef081401b8b1706fa16e43e58059134e14247608b1307e6332c31381ab131e03dc21683a3191e03145dd83290826327c1848148843f2c5c1be897f0186016427e85b908c2153444c8d1b048a2d346948af907fa2dc42078413062a27ec26b42058f962c5c313803706fa14245c9809f00b227c44678b1708c2029c58986d90e961e043c181ab122214e407b88b7172d029e0e1889e8103328413986a91a921d0c5878d7f196629ec0cf8dcf0fb21a8201bcb151e8200da015c04d00560c7a01bc9f1006e2c4c0408b17014e10a427f8205034a0c7410f4205962a0814587421f993a1f4c71881ae814f00340d6896d0f023a3201bc21f0ae2087c0608081006e2c5c58a88cf1cba189c38d842d034a08ac4678e5d0c4e1c6c21681a50f021e0c457853904aa029c76687dd14fd08ae34a8f071d9a029c3ee8b5a843f020458a8b0f040b2acc3e58baf03df1e0c3c0871b119e1db429c8bf9128229bc5618575137a33ca01bcb15010215b427f843f162e030c68881ef034a0c745b88037035e2c4a0f7cb0f0f962adc5548ac715862c540408857043e02045878b1505fe15b40618b170c4e10fc27f80411a2207bc77d8ad714c22dc41028264843f2c4c4e788bd14a2275c619856b0e4a2fe2102c167112d07be55b87cb1552215c3c081ab03de220c5fb81db02d222341b387ed19bd07ee179886714fa3b320edccd71b31020658a88cb162602047a08b14810302040d586d8835f1f4c31386a504c9020658a88cb162606bc06184ff1a2210a445e8b170c4e29f417f8080835f06bc2508e9b162a232c58986f11d0e392c71a8ca10f7a3c8c6598d41110e3cb458787371afe29ec68f87cd1b121fac65581cd1d4e3af451287d71006204440c861910463ca458b8ec51842114478a87d3178e3cd442181db063a38c43e986d90d4a1e043c188410a722d6464741db89423a1c58a8b130de238d47258d7f161e3d3c74d8dab0e8638fc72a8d63064a30342278f35061a110c4238e0b1a66373a0d7c1af0186232c58a8b13117a29445898893137e35346ba41af91962c545898c570e3e1c841988abd1d1a1d2c48483fa82ef390472a8b1a806f0bcc0d2803711020e7c12d413b909e37da096c42909fe322208cc2a1091e0dec12140eb80823a2a05bc4e106b2119a040c9f1193e17943e98a7f162629842b9406b92f21e8a006c7cb001a25bc4b8833f010201ac1e74081801a25bc4b8833f162e3b0466588cb162501a64138ebd159d00360068b171d8231e2006c00d162e08143e5806b10ae076c02d85cd1d820c7416f8255163e18e44418e5c801b01a400681ab02621b645898b170346069c10285f70bea17c4266866d016d01a6659826d1a3e046c4438a7b19421f34169800d034a36ac38082a703562c5c10289f10bee250c04087cb0c4e104478a8a251e523d3c74d8ec51d823a346b78a3f162638dc68c89a70bd634cc48986ad121e24641e689ad136a19647318e4b19f638fc39088711ba6395423885ff14461f8c75388270ff2171c79e8f3f0ab2280c5028a97090e1e4c28f87f10d09003658b820513e217dc4a1808108222b0c56385d90bea17c43e5862700b604b45a78509162a3b044ca8d55128201a458b82050bee250c040812d09fe14347608995135a17c402d8c5500023974006847b047a18e41488119006a2a92034c2310422083410a8069097e213c404886b0f2e04ec0d7408193e2104456387cb0182030c06280811d8239f44d7822b043e1ce43c18a45122603aa096c2050bea17c458b862700b604b40ad8231040a17dc0068b171cba17d42f887cb0c4e016c096815b0c720cac0fd8177061608f42668c55000202da0bbcc9f052a17940bb87d3049a2c4a0fdc05b040a27c42fa85f1162e2acc313812d02b618e42fb8943063a0cac2088ac71d8208e438f8c5515462c4c45b81e514a2222c0fd8a12847b06040b1851884733b044f884110f9626b44d780810f1e03dc1158859162a25042ba423193e21f2c7608e8d147e2c4c2cc8d1907c608c210fc9f108221ce451f4205962e016c3e5806500d6215c01c84ff19ce076c2148627014e07bc4418639063a17320f7ce5d162d076e0d281ab1761) (ReplayFast.packedGroup 6 0x3a1c6e784a1038e2f8c01640a1962e189c21f881f043d00de5898a51112600dc4df89051b09025658b8cef0c4e0df42dc84610a12016429081c307fa22642408c8307cd004e0098095048e2c5c31680a30b4a028416f831716e204ac21680ad012a02840098247162e18b405185a50c9a195c0c283171b1e169c59182b1055e397414a40ad82da0acc15a8b0a8143004c04a80c1123502560098b17000e025458a82330dc6149c66d4095815e004c58b8185014202540568754815f004c58b81850142001c04a875519c61efc051862d087e13fc58288a50b4a348c44e849d0932061442b871b159a03dc59485370b4e0134264812d055e27ea050c0950026001c58b81fd17ca028444c40959b56347c57b8cb30236221c5128b151a660b8c6a482d30e02004c1918aeb1e2a001c3168f7d1e9e3a6c58b80af10ae10b438d809b012a3a1c2508e5d021e204c30c882303de06ac0d940af962e36ac68f8af71966046c4438a25162a34cc1718d4905a61c0457588cf1d8a3c540098e4b000e3df47a78e9b194229ec1e6881319f6128407f86f114a2374c41188cb1c6a38fc0578e55112626fc01b8d630392361c6ff87991a4106ce680899b1285043e191862d1a6e186c1e5852308761d5a07fc8cb162503ae07087211751026e3e38781175d025638d88cf138602540708b5b046a1efc6d6832301361cf414a804d1b21039e5d787810129035606a8436812b2ebc67487830641004e04a8013000e2c5c58a86e30a4e18543d34095961e2c5400987bf008b21546818b6d13d21b8a009c007162e189c00980450cc2254a009c095161e004c0228b17015b13fc0038627087e388c72e88830f7e2c4c5668baf09d60cac31c804d00a6179462385a70b6e14dc57482cd0796377430d8ae70522192c12c8257021e10ac1a08198812b004c58787bf000e2c5c72e804509fe189c21f8e231106338c56684eb065618e402685e50a6e0f2c30d866d1ab1004e02284dd162a025458988bd00262c5c78380c3087e189c05681a503f502b60228b15012a2c4c3788e4b1afe2c3c39b8d1f15ee1f5c4018273110e3cb471a88111032289445e8d330d5235246c487eb1956374c74d84a11046294406180071efa3d3c6d58081140e3a9c0758e87112626fc6a68d74812b01140038b170c4e338c04940139e9e001c5878d7f0e6e347c02281ab012a2c5458988bd09423a6c57b8273110e3cb45128d330d5235246c487eb1c9638d465587d710060fbc40a86f11ba6208c0738e87039a3a9c58984dd1a6610fc58b86271efa13fc0618e5d1c46220c0758dab0cc20bcc0fd831d015a311c00986390446014c3d38d7115ce10ac087845d182903ae53d8b1516261bc42508ca104e628943548d491b12392c74d8c97033e39546b18e8f1d460fe44238e0b1966373a073c045012a2c4c4498a51162a2c4c06188bd137e35346ba40b7911e356204acb17008a010426e8aa305fe0f2c5f28441126a02dc1a8409381860104270853d191603fc44c87a8808b2c5c3138b0f0f7e2c5446780451b0a3c1c5348a6701262b3438d8baf079e3b241958e310d4a39746468511191e3b3466a83eb085613e428589bd13962c4c59281b3061e363c243809503022952049c045162a1edc19a889b1a66233c58b8d851e2a3b145128d1f000e189c58787371afe392c7be8f4f1d361aa46a48d890fd612844658b131c6a1bc452888151956374c34a88230a4e27cc4fa8b9700d202bc69b861a80d3067447c80e0808b3c5458a88cf1d8a35fc58787371a3e2bdc3eb8803144a001c58b86271c963df47a78e9b0f021e0c0d58d33066a221c79684a1085a011438d8b4b1d0e08ac7a78007144a011458a88cf0f061e0438d8b4b1a3e2bdc19a88871e5a3c547628b0f0f7e1cdc6bf8f7d01ce13b402083351a6606ac5128d1f162e189c7a78cb31cba0b8c6a48d890fd601a46d5883901820bcc18e802b0126220c14a8ecd0c7235845fb8cc3188e014c530815f148a205c293888e80d313b4743842d09423ca458b8e4b162a3a6c64b881319f6071c30c8ea710463af43fc8c21178e3cd442188bf1e8e0bfc1e586151aba1b34750807b01d607d45e58069052108ae5898e350de22bfc40888191966143430c8e5d05c6388c4118d49110636243f580af0e8634dc5f88dab0c72014c30d82031131081e026863883df3ca476284a11d363a1c0d78ea71d7a30845e38f350e362c5c3fc80af1c6e2bfc2868e23110618e4421804d023106be7258b1519f6071a08cc3e9117d02be3fc8e4b19563a1c7948b151d36071c71f8ea71caa3af457e8c21064a2f1c6b18f35021606444218d211c29024e04581331aed01a61e18a62808b10b42508d1f15ee0cd44438f2d1a663c547628d7f161e1cdc3eb8803162e189c7948e4b162a3df474d86a91a9236243f583ef11962c4c71a86f10bd632ac6e988230ff200dc74381cd1d4e3af457e8c21064a2f1c6b18f351caa210c71f88bf0e8634dc7a38dab1e7a3cfc06082f30ab6155c4a9808f0c2a186c32b864d05aa0114298852f1ca100de5898a510f061e0446783211cf22ea40ce89f311e22ce2016cea700d1001e00380370a262c5a006c8dd07b9001e003809308522c5c01b80a309fe1ecc44e802d0646061458a87cb001a1e043c18538801b003456682068127)) (q (ReplayFast.packedGroup 6 0x107210bcb13162e146c2c88cfd07422f2c3898291001a06a40fd87bf175e001c26a8b15008216b41768217060e3aec105895117122abc24242178f7e2ebc58980410ed20cac351820b12a22e244504117961e0c8c4528116801b2c5c0d48b130b221c4c28d8cfd074207ec3df8baf00ca2c5400388cf0b0e276c2d6885516da340c34b876905da1a2419586a3042e0b3c0c08be10526175c5ab84f51712228c1af81d5001a1e1a10bcb1300820a44105895101062e24560420b962601042768cb508ca021423a82290eee053c237420590aa0c1c58984ed170e022c49541fb8cbe35c20f9cb15146a28ec33888a3067d07be5878d7f0e6e2bca0e9cb1314a21c6c4e38c5f12ca25a419f8dd7118e1a320e3c857035a1c0c32241b9961e09246db867883670eac1d886fa8327215c00383990b7228ac38d8921030a2c3c0d885b900b2215c65e899b12420cac0d5833f030218e400085e682bf11f43c3837f03a5047e0ba8b1681ef13b46434007800e03dc3874119809a2c7207bc007162e146c07b80070a3a2c5c0c286350b5a2e8408c81b9038223845e5842f0cf504665f38589165a121c6de829481ef2c5c00380f70e2630dc672800681ef2c4c07b87cb023e21540af8ab30ea2046452f8b6d000e2c5c2d6851b0632031438f8b7110ee29dc31f857f0c620d7c0c3855d0c2a2a5c55d416d9c6a2c4c58a8e4b0de207ca08cc32b14e61da438f811882bf047c003834f162a2c3c07b815f12b605b455b87cb0ef6294c4f88205119e29bc1df813b1d9e291a0b6c0071275057e08f8de301ed047e58b8e5d000e047c0d4851b0b5a2b9417f825f04ae02ec4418bf30bc90566288842a82570a541ba8e58823f001c02780f7885a001c07b8761162d03de2168007162e03dc313851b0b8103de21680f7000e2c3c58b811f0e261efc28d86270b5a215403d8277025600044f681870ef60564681412b9ab2238c148411f9b56001c07b8b0f196609b46998d3b1a82221c796870114f608b432e8ec50c92194c58b851b10aa3df474d8b131c6a17ac78a815f1d0e128472e861910461fe408f8007161e03dc58b86490ca6189c2d68bbb042e1dec2c18d070581047e58a8e4b0de232ac0e68ea71d7a308430a8cdb0256095c05d811f1c7e3b441928c0d0ef6160c0c982c11e520cac110802b03e9047e5878dab0e8614a4650871b19f20cac08f415f962603dc52f8751161e001c3df8b6d10aa0d3c4df8abf11262c54505859b11761adc504841b0dfa1a220aecca11c1905267068d3082572c4c45d842d1a8a2e4438487b10436085c55d892701162e54714411b9c7e3b4207bc00703522c5c07b851b0c4e1c4c2c88b77098a120413b40f7885a2c5c07b80070a36189c2e040f7800e2c5c07b842d0ec103fe497892d0fbe287a07bc4a11d3605247438dab1c6a347c57b87d71afe2c3c39b88030afa05747258b13162a1bc440c86191046001c32e8ec5144a3df46598a7b0236221c7968701195607347538ebd1842114478a8bc701ee1c6c65087cd01fe067c7688325181a3c7479b88430dfe110c4238e0b1a66373a07bc0070cba3b142508e9b1626057458a86f102923a1c71a8e4b1b56347c57b8cb30236221c7968701195607347538ebd18423c545e387d71afe2c3c39b88030afa206430c882308a229ec45d842d0f7e28947be812b0e8638fc7688325181a3c7479b88431a661bfc22188471c16373c6508857197a2ebc38180f682bb2c5c216862717762274003842d162e146c31381a90ad209dc0f141499626052458a8007117626fc2168b170c4e15a44498a511a9a3b843f04149800e194c58b837d085a146c31381a900b206d42848d671cba2eec711888308be116c24c849d0c06312c0c080ab0416078c18a86728263163c535412d945a0fca095c11b1a9234cc171411994be1dd43bc8a76821f378456a40f7800e06a458b85ad0f1e0cac35286a3162a189c64680f7170a28d433840ff8b5e1d0a009c2910cea057c0ae4007802603fc58b862706fa16e406080070ef631c42848ec1026a294c70883390a4e05ec374842d15f103fe00980ff1bca2c3a07fc0070f7e2c5c3bd88551a062db438f8ec11da9001e216800700262c1c58b40e78a1a13f4070409593e6199a016c021003e00640618e56800f001c58b8013063a06942848148800f00b400389a7162d001e68f8af71966046c6d58515110e3cb4380802d1a16025474386191d3612844118007085a39340098509144a3df47a78e3501ce0f046a487431c7e0aa472a8ea71d7a3c541ed8b171e5204c42c28ec518422bf45e383251e6a358c421810b0231039e0098b0f0f7e215c2168b170b72189c5dd871b01ed025658787bf005a025458b8131184a236407340af931e1f02056c4050fbd02560168e4d1a3e2bdc659811b110e3cb46d58701144a0f046a4874319f629ec65085151a16004c2848059161e35fc0038f7d1e9e3a6c58b8f29026202542dc837d184a3b1458983f311b226fc78a8a5112c2067420b8d21092234cc6e740a194a2067201bca2b0bc900b60098b0f0f7e2c5c313802d10ae10b45dd8b170b721c6c07b402d8026109468f8af71966046c6d58515110e3cb43808d7f161e28940038f7d1e9e3a6c65083c114f61d043a18813012a38d471f89d31ba6028476280371a66) (ReplayFast.packedGroup 6 0x16b41768aa10a2e2cb458a821500b6276c1fa88bb0b0e07cc63286290a3630f45d08be71c26057c1bf8e1d05c2025c27d80ff0abe2594218874f146229a4280877300261cfc3f981c48027004c14c80ef1c42185c5064065800e00340428621118a2944033806500b22c3c58b85b9014e224c4a889bf1cce1f0c6a68d4b0a1a0314390868d0356027a053c065162e16e4003800d010a18844628059014e0694060831d1c6202cc75881371d3a21c40928474814f3a1c003800d010a188465087bd144a34cc69d8d4f110e3cb458787bf09aa3df40338a7b00ca35fc6d5822d0e02342c30c80a71a3e1aa46a48743033e32cc6e780d31d0e3d3c72684c11d8a32ac0574137918a1c8438f88410d190496438808f0c2a2a2462040d3919638d2057ce871c9a2a6c7478ea9174e20ac57e8e470fc6042c0c88d211e2a0e9a053c85516da05fa042c067162e0bb40328084813f0bfc4658879015e21a2042cb1700b211842848627094e252c04f837080cf00340038eef1176161c032808503ca29444808125026e2c3c3df8065162e16e4042805901a6263c05684610a121254313837d092e019c053413785fe023c30a86ed008610b469741259176161c4ed84f3180a33544b2872118aa1a3208bc6230652143a069c041000e00345ef81c31176161c7778ae303461a345e58ca30e423702042ce65162e0bb40038b0f035201942dc800d1176161c3df80850b0215a40698e33042200ec1958b270e6204dc3c740d380b22c5c73d85090c4e0df424b863b013235ea042c00d000e019458784ef162e146c0da83cb0e9901960328a7b001a001c58a8eef19421ef45128d331a76353c4438f2d161e13bc7be83f51d0e22ec2c386f11c961cdc0058d7f10061efc7628b17010a2c5c032800d000e2c5458784ef07ea22ec2c387bf035219245cf865f0b5a0bb42c0856914ca045c06986a3042200ec1958b2702720782069c08f0c2a10b466d8ce50a222e5455d81df00863202042cf4f03ca311c0928d1f0d5235240f78d8907de206430c8cb30fb2366c0d780851b562dfc17981a51c620b6c4658e351c7e3b4474780d31e2a0b9c0fa80dd006a2722042cca10f7a34ec6a788871e5a1aa46a481ef1d0e35fc6c48b0f0e6e32cc3ec8d9b035e392c005880307de206430c8081010a06de6508dcf0b850496003877b0b9e011409286b1034a0c7402d825d042a141209cc30b0e6204de39080f8822f2c5c003800d1176161c77787bf10aa1dec5b688310ed21a2407c832b0e8a061c5ab8213041e07540ec8869026604e46d88e1280cb01946d581a501820c7441a4065944a34cc0068007162a3bbc65087bd1a76353c0328117024a347c3548d491e9e29ec4438f2d161e13bc7be83f51d0e1bc47258d7f1d8a145438088190c3204dc58a8eef119504de71a816d0e8638fc7688e8f1d522e9c4158afd1c8e372c6598dce824b22ec3bd85cf0e4223da08bc00d000e2c5458784ef162e10b430a807481f32f84472829281172c3c562880e80bf01645878323162e017c58781850555017e62d8b0f162e03e40c286290b72068c124805e801b022c0068b1702ea2c3a006c00d0f06001c3c08be116262c5460088ca81f32c5c44c81b70521003600688cf162a022c6f28b0e801b2c5c0458b0f000e003431481851ade311c191834502ea014c58a85870372022c58781850c52311c21d889913da0a42055c4ed08760a4407c850681172c5c04587830f0206ac00387bf162602ac38d81b113022fd458a850d00b216e449f898f06e6121c2f480070326026c5d787831302269a055c8cb1625022e58b87bf001a001c045871b10ae06c41e78acd1d923704381886d0156233c61a8b15183a061c36240ab83623b6474e872d137a1ca45ed8689147e29245b1882d134a05a455c87e881172c4c46540859d1e391c7548ba710562bf201cc5b900b206940d181a7162601042768bdf014e2f2c0428479170e25540e8876904160cac0bd8344801b2c4c3898b170b5a146c0d4800d00b202ac589800d00b20e6c58b8591008216b4003808b147628e43c0878317c200e438d86f917662df419f890d17fd00e658b800d0f7e0bb402c8b130736164402081a919622f7c102803904323ac45e540ab961e06143148323182206dc452805e81172c5c0d48b130b2200341c2865f05da0e6c02085ad040a022a006c007162a276c467800d0ca61924092800d162a001c467858713b602ac2c08a39067e1e043c185d712ca1f6c08b4125962e16b428d8b0f030a18a45f38c3d06fe0c8c589859103521c4c14b85171542384c1258249114a016c1098e3d1c7612bc0778787024a0b0a009cb0f064618a40c281a90b5a0f544528097013a017c0098b5c824b1084372411786be24e2055c00d0cbe2c4c58b81a90b2201042d68581040a0bb4045c7bf175e1a5c3b4832b0d4600e658984ed026e2d02006cb1703522c4c2c88b15000e146c467858713b61c4c2d68cfd0742003401c8064801b07cc08b8b13162e06a400387bf09aa1c4c28d859119fa0e840fd8b15119e161c02085ad175e01940068d1305da085c167818116ae084c108821f10b602ac1838b130b22010428d84ed024a2e1c2ea808b1b62179441484190eed087e58a89db16261a5c4cd8721172e1a245f088a30bae2e243c3835f196a))) (q (q (ReplayFast.packedGroup 6 0x17aa056c8611e8902ae2278f36814f2f1c41e409f978e3cda04ecea91d7d026e7538826812f1ffc40140939efa1f92048cf7d0fe9022e7be87ee81031434195812680f304ac58b40778ebe3c32035c0170cd9017e46282fc808b19240984039847e0582009c4c1035d0036041867e80170c6c6a740078026001c006800b023e1a4458a4013961e00340058b17000e1a4401c8b14801b004c08f805f008a2c4c58b800d117a3092006c00b008a003403584e500be2c4c4498a51162e004c2dc878b06fa367a035c00d00160114589889314a226fc4628d4d00d5017e00684cd008a003446c800b1626294402f8b13112626fc6a6405f8972001c0058b0f001a004c40f80c306ca017c58b406b818619a2022c013023e2c3c006801307322c5c0618503015a28ac022864b0caa016458b85b906fa189c68883fd052a1004201817b0d1e15543b84045800e002c3e18951001a030c1cc84e1162e16e440f8c170c3e112416781a30d5635c461a804512a2181c67f81c4808b307c1bf8adf02ad004e003800b162a0114589860700261e041ab4013800e002c58a80451626004c45e8a510c0e28fc4fa8356808b0034022806b162e18a40c280c3046605bc135829a80d701140068ce3000e2c5c314800b06ca024a022c0130016001c5878b1500d60114589406b801a338c02084e10186002c0038b0f06ca2c5c035864b173219541e582ff02de150c645809312660a44343875304ea09ac44c8ad90c3a153c4fe8bfb03420a52035c00d19c6010427080c30016001c5878365162e017e1e5853d0b39011630383570f8627d405340378c322092005c00d162e002c01b8039103e017a01cc013001a1374061800703621efc38d85b90a0601640ba883300720e6406d819280732c4c0e386891626271c4628a5103621efc38d8da117c20a4c3b28d6d05ea2ce435a898b00d500de006800b0072149c01b8045162e33ac02c85b9103e01dc006800b007200dc58b8ceb13ea27cc5cb80590a062b8c6df8e2f1a4d01de4c78078808b016428180c3162e16e421a8373022637b41f984cd02a21024205814f022e198c5a3861d0c221a3a01bc03913ea27cc5cb800d0016030c0038527023e2f7440f805f0f7e01642818b170b7210d426e8037162601dc4c7812906e601143c1833f17c20b343868767037602447138c431882060433185d11b91011603b800d0026001c3df8037162605344678059103e13747648d851b8238bc533890114d23bcc7588ead014a061c0224077801a004c00387bf006e2c4c0a688cf00b2140c06185b9103e137457181a3034a1e5409d8d851b8221b46018deb14ce2404022c08b164a26ec482873b06be010c4608466806f00b4061881f008200dc57181a31b82328a01cc00d162e00e467580130016207c02c85030b7201145898a51118a28fc0d5898f00ee01e601684dd1106121c04b8353052101de21a84dd1bda1b32022c9a7162d00e60038013001a002c40f805f0f7e00b402c850301862c5c2dc843509ba01140098ae3125200e2022c98f006e2c4c05382cd0e3e25a43868767025202441b98c431a3500de2dc8399015a00da005cb170016061400380130c52003410e8b15119e0c8c21d809f03a60114671889900ee2f744f98079046a1f2414f8db7067e375c2dd879917ce1ee42a3407981361c6c42b8007175e1e3c3c18a2f0e062f840574077800e004c005843b162e003458a88cf013e074c6718899043a026c0228323030a18a421a84dd00ee08d43e48e751b6e133404080ab07be3c1c1af87830bad01de003801300162c5c0c28323162a233c04f81d30876003467188990e3601e410e804510ae2ebc3c7870301920cac00387830f0215bc0d58b1319c61f2c26c842d013a0b342f089730dea22645878183014a0614314829115b20a642e480ef07ca0dfc4ed8691119e1e1c03b82f6813b1e0c3c08ce3067e000404e80df000d027658783d5030a027444c88e881930f2c29a8523072902be38d8b15119e001c4ed84350ace19c419f837f12e6172426d409f80262c54005843b0646003458b81850c52233c016809f16262944055852713e207f2055cb170d2a29fc0d583451c26014c44c409f801a032458b408188762c5c44c8323030a18a404f8e1280f32c544678a511bb6029c6d0807903162c5446789db02be237c46e89b712d22f8419f8bda80172c3c006800b0ae20112005c00d0ae2002a022c00703621efc58a800d086a13745d7809b0f061a242eb835f0d99002e659826d144a004c58a8d331a76353c4438f2d001635fc5878737100632847068d4903de0fbc00387bf09aa3a1c7a7800d1b5601143a18d1f035e204c04086191d1e3aa44158e87035e3aa46598a7b1a66289468f802d01863df426e8f291e2a02ac0db8848815707d401d8668814f233c5288da1010b021434a409f962e06143148ae3034602ac34a4097834606045ab4067918a1a32032cb131c6a046a009c00d0cba004c20a800c8027003432e8013001a10d426e891c802700341da83b7161e001c58b87bf09aa3262006c065001a001c0098de5118a0c8c58a89db0b0e079458b843b188e06141a2807900a622640af80670f0202163c180f880cf23145288a3f0d1a27d43908bdb11b63b4a009c1a900ca0c8c006814d000e2c5c0c281751d02) (ReplayFast.packedGroup 6 0x311c58b87fd0b5a2c32014c23b161a069401484e9161a06940608b170cc217c416a85f50d4a00ac0308b1900f100a606082f104760baa012cb17004a16e458640258a1218dc58b837d000e015c0148025152a01dc03d80c70076236417f8b17011e020c06884cf0e3a04d407e40d180760bfc58b8083026a0422063cb130a4211845864077805209645648a83152218dc0688295000e0bfc58b837d0a9201e42ac85fd088e177c03b8b130a42118458640839b161c8c0598b10804b0bfc58b8b4d02ce020c2ee85fb0506226401380e5004a079a03bca0d011e09f2014c259159218dc014850900ee031a068c259159218dc2fc8264818f018c586407781662c5a030c50d118a2af44ca808f005f10b430a8d5a8053142458b837d00ee00a4017801d00362c4402b825915062a4454a8ac715862f0c4678b0d00a2240c1fe8b13145a0184063821105fe2c5c0278f330352164c0ed808f033a0d7c39184e313c5031e498808f119e2c4417f8723018e21c464a89b716e2041c4ec832b10c61e3a063c0fd0212030c5a2407780ee2c32041c24101062d342ee80d680ef18dc564825900c7118458b807b14ca226424081c480af2c5c1be8a9100ae2c4403d850900c62c34230805900ee0fc47a0805716222f0c03d8a91161a118403b850900c62c5c1be805907e20ff412c8a950c6e39ec28d8a210ef6054435d8295090e023c01480c706562dc40628c95060603f2063cb110ed2248c183872280c72c5c2dc8b0c80af10b402b8a91018e09a458980070476096458b837d0c6e384452981e100ae2a4406382691626001c11d82591c22294c521825d0bba018c068846284bb0964641846300c5078652186e90ee2018c2ee8463016a3182068c0e31e15031e40d8b1680c7233c58b837d11b22cfa02bc057000e0bc411d8a8315222a541898bb9161a034402b8313161a118412e8063018e2c3418982f104760baa031cb171592018a068c61503c213b406841e1811e0bc411d86cd08ae11b2068cc1310e2034417540c7818e1c1c2908b1280af1dec58b8a9100ae236440d8cd880af001c178823b162e2b241be8a910c6e097c58982610dc60e7462385091c8a078429285230bba035c04180571619098640d8b1684bf2c5c40d826884bb2a44330825d075e29e212eca991619096e26e86cc84b32c5c5648637085a0df42848c76830732ec0c14209917626ec104421f8e3e1c845cb868911162cc20c1c21f1432060a12bc21f0307060c04583ba800f001c58641fb9d8a2064009809b13461fe40fd42558d6e23b20cac2e30479063e4ed88bb137e25444da409d9e2a1fe40c8809d1d4604940ca818f080d093630a823b0da1092e74d84a11a6909262158290845b392c67d822c848f270c4ad8368848b233c4ef80e08487008c00d8233064618b40518e06840f128474d8a270026081a11ec4b50473386c5b2896284632c4443588530f1d04966108451024908b67258b1504160854115cdd1144d085e6bf8976840f070c69e820683f720ec6108216823f2c5472581fb0de2047a10bccbb0126087404583ba840f30847518451181e04920fecbed105d018e313837d161a16e418e80590a12018a032ce4b00c906ee0dd8dd103f9071e250820683073d0c110411f9a0a085c0e689a31842114469f8d3d1d46303c6c1883f0126047c1d4415794a2055c46281a1030504966c1883f01260eec08fc08b023e049203ac42d00e90276751809d184232ec09880930752022c10e81251ad2071c50c40ff865218bc07f40c98f7a03245864229961a09b43d040919e920242092cf49024908867a486ce843f3d1c048421d9e8e049210ccf1f1e61085e72089d281273d3c049409b8c32026a10acdd31045082e40e8822840f207441242058b6a288a0fec5b51d2106ee6b18e9081a70064069400b801606ea0ecc65f03b1057e0af8b1081bf037c58640db8032036a08dc51b0235002e0058a5a81ab002c69986c314b6035458641fb87de02ba095c701090602ba06acd65144902ce0958b0c80d7338c0358ce301aa0a42031c0b30c72018c1fe41f39622057c36e86e283df146c2c641e1962e2d3472241df83a601e20ecc51b03b1002e0058b0c83b30e6c54641d58a1201641cd8be883a72c3458b817b0b1215720e8cc59161900ae0158b0c8013278400441c7895a303a0e2cc8300f1070e74d84a1134506ee6a88a24832f3a6c0cb419383262c4a08cc01d023106e605186350b4906de1be802e836327d46d0412b834a04aa0d0c783119228fa0cfc52713e2336c58b41938cde3adc6704191894221ca0c1cda10641046600c811882ff27f4148417781322d0c59e413d841e0be409e4175962a0de41cb839282df0df4313854a82c3219458a408d885a023424f846a807f101401f8d7882bf21743bd899a82af1c6c6a5414d92a2300209dc65d0c8104e63f58d43078901960328e8e826f382c6b58daf15a21f3c22c8cb681573c7c05541319e5220fa095c211063a081a094c4ff1a2101960bb8064824b3d3c35f411f9e2a286208dc5271c21045e2708ad909a5044e58b81850c521b9c5f387b8800f001c4be40ff8a1626aa004c86d0011037e2dc898e81b7007c73f40d3803e00840168e1c814b029437740c9944a3b7a005ca250015027e78e809e815f392c58a88191ba2)) (q (ReplayFast.packedGroup 6 0x9c430a842d00723a4c58a804f04b22c5c28d862715ca00ac58988bb05fe011c243837b047e0094047807b014a0314090811d06c62e4a025c0e5018a0d8c21581d10a222dcc278804a81cb023c081853b02a1029608188690a76056201cc039008e0bfa01cc025162e2c34027851b15ca00ac58a8b1304b222ec01c84f30a7608fc5e58e5d19ca121c17f88690069011e58b8b0d02f616b4003808f0c2a02e45ab4039961a2c5c1388ce5009e146c572823f179616b4012808f085a1854695814b0936074c019c487052a00cc0824025961a09a45878b1504e20964216861504062c443ea871b035200e458988bb1d56172c32389c70a1a193c0128e93162e10b42d68c9d119a1792012c203162200e4589804f04d22c3c3ea8b0d03522c5412c800700f63c3c02285cb0a1a3aac216802517960a446888e0f162e16b407f82ed0f0a128c023832b014a2d5a01cc203162209c40278b0d03521c6c047807b085a185438984ed04c22e9433a8291033634ac117803901ca182c07b848714e611dc23f804d024d09c64ad8203162209a40f08b0e8407080c06d426984d22c5a135c50d053909a6027851b04662b92130c4451d41097e06184870aed09766e38b16807b04d401e41b7962a2c5c73d8651036e189c1be8dfc836f2c542d581b68493030c17f824909ba3c0212cc65d0852001c26e8f0f00f621ec48e425585fe06a434187268493137423442378032007c0108a8e844f149c782417d82fa05c419f88d30e4226bc4d68871044e08dc0be81710e42234c4d689af10e20cfc10a824905922c5c61b8ce48493375c489832d00861cb404786ec846f043c58b4227962629444df8b45162e023c08782150dda010c5ed88fb0ed60d7c4f1421585e20c0a0f1c72f13350786558802503c106f60de808f095e03dc1ac86771a8d04465fd8110818f294c063406f81120a14054806f0f65077e5898b150de2392c71a8e9b1956128410a41bf88ca3c0a091c1230d9905362768c131809052e30a842d08d9051611b865f0c2a14b421686008237139c0a2814b01f9044633981e281b7036c3878b0c81b7012406d8b15119e030411d82f1161a0bac0cf8a8081bb010c0208bb481b7036c52884ed1625036e68c8a51162601de060800704760bc430a808f1cbe0424604867f1dfe11ca024cb150092073458a88cf01ba05340e68b15161a0c7446780c104760bc458b810f0c4e01dc088843112ba25645ea8dd7067e311c06d8b170c4e2c3418e8b71119e31cc371811b172e239c5ad82dd1a22077a06dcd3909d206941e586570c9a036c291856314aa39b409984a281b7010458b8b710c1e324c18f8a55111e0dec4f68af90f5a07b427c8cc90682036a088c1cd162a233c67488ca81bb2c4c4df8a5113ae06c407588f91b0a089c6ed404980921854586823b119e067c21686e3147e29845288d19034a1eac1628b128093001c1788e5f011e0734586823b119e06fc3c18781108208ac5148b170c4e0304124853912a6037416a823100920442124c8cf135a138c77f8c8c846310b40478615119e2aec74b851106be2c4c43c8b9511f23352115c08f0c2a067c2168ddb148a2c4c7528e96844f1e0c4f98e7880ef256c558807703c31f54537414d839a2c540a68e691626232a09ccd6b0271073658685708357073452b8cc1045504ae6b9812a81cb164426240b581ca2c32058c0b5016209ea072c0e50b722c5a072c0e5011e0bfc0f0820d00b22d5c1a281ab15ae30e458988c5016d07860bd8b1681cb2c5c17640b9817203920edcad302ce1dc405a827a833b2bd420582268273289409c4189938e040a0c3c0c118d505de1998d731dae2c8476f4159807600d4288824881cb039413d415194aa2dc40ac412983ae116434c411794be24b412a40c785fe031a068c4c5095d031e5308d19112d020e58682ff162e17945b18a7e80d721444cd4029818631aa012c029004a233c58a4029961a2c5c1e580291626020c21f80c700f613fc06881170bee01ac58b40db96462fec2ca87aa81a32c5c2f88525022d031e0618083961a2c5c03b802916261c4c61b8ce5162d01de0128b15152201dc04180c7161a08ec17880c10dc60baa063c6e31621020e5648b0d085a00a45898a95162e18dc04180d10476030469c80b309d217c4063829506ea25d43d640d1961a00a4589897d19ea00a45898bc30462232a063c08902ee04cc7044083804a2c545488b0d00522c4c4a0897d152a2b0c67a89ad0cb61db446540779522009458a8ac9161a00a403d842d16262a5458b8ac3178618dc03b8a910626384203bc97d05fe01046df8ae3034a00041bd8523111e279c34a89410f5a2d3429f8a61149e054c0c381f703f2225c2438189063e2e5c73e8d150aa501866fc8b10805310b45868029018a009458a8a9515922c5c31b80c3017e2d6438e8aa7192a023c30a8c9d162e01ec44c82ff0576020c63e4029805202dc0d48b0c80532a5456482ff004a2c5458b8077161a023c56482ff00522c445488a95162e2d1426e8a5114fe04a472e806080ef10b472e8c9f018e2a4c2868c9d00ee323a063c0db00ee11d205bcae31995020e00380d715a617ec05b40778bca0bb43e940619dfe179202bc2ff162e059c569827b016a0adc2d1402b8e2630dc6ac402995222a5456486370052) (ReplayFast.packedGroup 6 0x30c0478eff1e0e1794795802d1a9a2bbc0f14027961a001c13584dd05fe030c0478eff086a009c30a846d01fe178c2f7808304b6013c21a84dd05fe030c047825b06be00c45288f2b026606246a6404f91060a5456981670cc6079c077804e8107009c0188a510caa192c21a8b0d000e185426e808f08da09ac12d82ff15c628fc5208527162e311c06180871dfe36fc07f80ef0bc6198c29f8b4d0a9e07dc0fc812f0529009e018800709ba10d40438b1705fe030c0478eff118a1854236826b11ce357448e851101be009c0b3808282033a1c0fe8bed0322071c610810082472dec049410d82462c5a023c50d1b2100c6086800705fe2c4c586804702ce08340a78091188a2fdc5878031162a07cc4654047800e023c17f8b13037e3c3c02084ed0c2a10b402380a4821b0434586414f811e18540cd80d6821b069c0d18b1308ca066c0038b1305fe023c30a80d709da011c0df80410149039646780e482030f6c10e40fb819e001c11986151c49033e0d988cf161a04340a781ab12a2276c637822b136e2c4c43880fb12a2233c06740fb81f601043888a61148a2c5c6238629030a04020a7c10d161a06cc467862d050608ac21f8dad029e0a0c2618270829f053c011852702d5053e14680fb1626138421f862d1dc615441f2814f03a904065e0854107c9033e2938b170c5206145f38f070ef60404067428d9a1a29444ae89590362068414942838c5a04340d988cf01c210b46d6410d8366008c1358615035618b42888abb085a04343d6426b811e185421a84dd008d075621f849283670a0c1358023162a086404786150366075458941b3962a001c0f0828d0f021e0c58683211e1e352c40f86fb03660dac60f428d918a1854145852712be0a3421a8d4a851b08cc0918b168517294451f4283962a2c342dc8b1684d7008c58a8219011e1854216804684432944520421989ba21c42768b13118a3a7413589b08357276c1b08cd5085a21c430a808f008d059658b866b046606e4586406b8ef609bc035413d962a0eb462e411380820bfc0d4839b0b2224aa063c2ff02c62eda01ec8cf161e2c5c0c286290466300427a836118aa21c40628f07007a24dc089829a817b010417f81bf011e13b47878ef680fb001c129815102ca2d7c0d4835f027a302c03e80c714a2194c3398bfb175a23146a687aa815b0bfc1088bf2810f090403e80bd010e185402386a6811708640458f15015a088205fc6af0356289c743834f1c950186146828b00c100ce05f803283ab008c76d41bf8022005c0df409185e2001c72f408b81160242006cbcb0019061e2d981d481a32e2c068404b80962c420a2c2f1030d002e0058b0c804b00940a2424d804a093213eca4f13a109de012895284eb001c60d4273847600946174271885a00944924139800e04e2134c00715e109860e68b1084bb001c43882ff0c2a023c61c8f0f11d6327c589846518820bb423a42579ae6120c648421d9976024e41d8093043a022e04583ba848f34cc0038f18845f34cc0038d6b071d022e012808a8457009412e4183804a060a103c02504ad0276012809c83f700940fd4125804a0492101c025040d02460128090823f009408f4093804a024a03ac02500e9078601285ae82b3009466d4151804a18120a6c0251b8d049e01286d0824700946684109804a183a082c0250b41040e0128ca681ef009430940df804a0bba069c0251875031e0128c30816f00942e040b5804a180a03bc7bd1e5e0ccc0038d6a801b0a4403f800c80970c5c1724025804a27c4558800700962c4457881691b6a2c4c276804100ed012e003802513e22ac44ad81e1161e31140b48db5162633d402084ed04660bfc0258615011e2d2446580b5003a11ca05acb1309da16f40478a8f0cfe029406189d519d2091c46c8adb1629012e012895b000e023c30a899701ae2c44119804a804b0094047861513e210b406f8047016a233c58680b70036007c0b380c70d2a2b8c04140b7804a001c30a808f13e202d407b8b4905fe233c21680df008e04145898a511b42068429c80250c2a10b404780df008e121c05a80f705fe233c366835f1626331452880b70206311c58b803b0d3a179464680d2820b314402080a4816b03dc00380250c2a10b404780df008e1b344f88b1505fe2d2408280070c2a023c5a482ff162a10b406f804718a2010405280b4820b2c4c4628cc5199629440d08b0d188e1e0402c80b5090e1424081803500760a5403f80f11be1040e3768109018625b207fc0d71ba903de0038615085a023c06f804708da2c4411d82f10182302c35340df811e13742768b0d01be00942768b13118a332c6628b0d12fa1e043c185390dbe053462a890913ed037e4be8b0d162a01640128b13118a331462382ff14a2332c43887810f0625b429c88af016e26540628c55162e0bd444580df00861e2c3e0810681cb28f4571822a814b2f2c790404f806a3562025c1e1161d011e091846c8073138c15d4025800e00e4012807b1e1e05e201cc0250a122c3402c85b3009e14ac77a83ad0d360ddc1af83fd07ee16342c98b13118a24bc17f832717561dac047887910e2010c3754025961a06a458682710c2a10b401c8e93162a013c12c8b170a36189c2d680ff15ca00ac58988bb05fe011c243823f004a023c03d804b161a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e79484a11d3636ac1238027000e001409a80bd1c6a15f458687df006200bc6bf8b0f14a208bc69982ff011e00ec391810b1ad623147628e8710323414005815f066a35cc4bb87010406325c0eb84590325002e7948b17004e001c0028135017a38d4085801d05fe023c7878d6b1d8a3a1c57687bd179605dc291870102b2002c101404f81fa1b3405289c701e20d6c4978c24809723141f58cd3136100be528842d0c2a2314119802f1cb62912017c5270219001601380070c2a0bfc0478d6b006223147628e87000a2c3c6c082330c7a1a045e885bd1e2a025c0fa802f019e1c6c67a87210e3e32846598e350d1a01dc53d88110ef621045868d3301aa1b0c1978dab144a3ca43f58d7d10260aa44e68100805f001c0028b0f011e08cc34082ff1e1e2c4458681a50096017406580c501b6119410c8468800b00144be8b0c800b001458a8027000e185417f808f0062231452881b1085a013c02a858703ca03e462382c90e423a740d5887116662eb401680ef01fe178c0ed802e80ab00c40138005162a2314528842d161a2c5c003861505fe023c787862700aa128474d8031004e001458a842d048e08bc6998b0d1e521bc472580071d8a3a1c11d8233048236ac031861505fe023c02084ed037e3a5c3668dbf0172059c1ec81e880c738d4005857d1032341410187010192345a02ac27f01ae02d465c819f01ca3a5c2888523044e0d7c53f8bad15c60c9c6a688f91cba267c5e583eb1391013e0188027000a2c54462842d045e3ca458b86f11c96001c30a8d6b1d8a3a1c027824d024e36ac02a8031162e009c462842d0c2a049c78880270062001458a822f000e35ac6998ca1019235cc0278b0d144a091c79488c514a206c43788e4b1d8a3a1c11a823b046636e46d58d7f07de02bc031877b0af209bc7068149012a29a4465823d172e018471a816d0412340c04d885f04060c443998cb7023d018e0138031162a08bc0038d6b1a6603246b982471b720fbc057823b1b56013c5868a251e52392c7628e871a3e34dc0d78cfb00c6001c265406380ca34fc0c881c7024a027412540558942239c4f78f151a6e0cd46b98db9090604ac11681fb040607d471a84ed1a55002e11d8dab046a001c69b877b18da32cc6508a7b1c1a002a027c8c514a206c474d842d11ce161c042400580c600140278027000e3c3c2328615011e00c4462851102962eb474e872114a206c4041821e809f001c787800508ca018c288850913fe2c5a002c063004e001c30a82ff011e3c3c01888c50592004401a8005031a013c216806d0a2214244ff8b16809f062c0c6803505920bfc0478031118a031438d8cf51582041c2438055162e39744b2888b01f226540434005859200c44628005009e1c7c346404f8062009c21680630c2a23142888bad1d3a14246478b16800b10b458b8b0d004e31540088063000a00c4462824d009e21c474e89b10a1a14444ff406d97c23a742718c410149018e018806d006a001c17f8615011e02e40b38ad3118a004c1108c4700c6077466686e880db001c047861505fe035c12080b115a63c3c1488b0d162e16e458b83790a89018e0038615011e0bfc56988c50172059c0098221188e02c44f78b170a4e05ba009cae30ef6079a002c0070c2a0bfc047801300c60014000861500da189c58b406d812617cc6ac806d006a00040c68027000e0bfc0478f0f006223147888be11796232c02a86ed020e26546f4888b010d01b60368abb0a123b8c04c8294812710b401880071116062c34488c50c2a023c13f818d0a22052c284809301062cc2049cd5704c9021e00080071e1e2f2c0c582ff118a2c5c52881e510f2311c3e0408397c226346024063800e185417f808f006223143c18013005e178c0cf828a805f001c78782c908ca1e0c30a8031118a00bc01380071e1e0b2423287210c2a00c44628d5900c621c474e89b10a1a03cc55d40638c2a023c288846c805f02d4293828a8027035c2f785e301250016003861505fe023c00280d70bde178c0494005805e00140098627162d004e0628027000e18544388031118a3a7455d89b10a1a3c3c0798bca800b009c0178871006223140028e9d18aa1c7c3464005805e00142f785e3004e21c4003861505fe023c01888c514a206c45cb89b1161a14340438ad301620cea002c42d09423a6c01780631b5613b40138871000e185417f808f1ad600c44628ec51d0e035c65c8f1506be29440d8819f03922e5c1178a4519b2348400289b1043208c45fe83351e5235fc6b9897704ae1c0464b8d0500261fe40e1808281272b4c058833a810f10b430a8abb1dc6344414a40839792024a031c4ed004e21c460380070c2a0bfc0478031118a08ec048826904ea03040b48a5103620a4c5cb84e31d3a26c410c84310396143465c819f06be28fc5078879039220e40e78225057e0b1c3cd82e10c6e0992017c08f00c602440174063961a013c21c86cd004e001c30a82ff011e00c4462843901e203d46e1846d01fe29440d885e305262e5c284808316d2388c58b85b900c5020e62e8b16809f001c17f808f1e1e2f2c016803511d6069c560815f029622746a98510805b3c3c23280870521009e01888c5086a001c1248b0f010609840188a510362096c1af826b039a2c5c0138cd90ef627cc26e8b0d05fe) (ReplayFast.packedGroup 6 0xfcc02881c4803b2c34002801b00162c4c4628a5103620c846a5886f0a1a2c5c0368021003a16ec2dc877b162a3b9c637892f0fbe0a54313843f1dc50076002801b00162c4c4628a5103620c846a5886f0a1a2c5c0368021003a31bc49788f90446189c21f87df00f100760058b1300da231400d800514a206c44378321003a0b346a58380803b143452881b1004200140f28b3b11f20dfc58a80590259006e0058b13118a29440d88005112626fc0e48bb5162e01b4010871b0e421c7c5cb868900ce079444488c3188e098c58688f303e20e0c58a8ae30d8e01644c786b30daa28b43dd82871299002e5868b17134e002c67a400d913205fa005c00b161a01ec02082ff001a233c0028b1711961a444e1842d16b6006c29188991b7e03640278c8d01c1006e58b8627079601ec0208021000a006c0ad82911b7e1eac16480d914c206c4320401b962e189c010837b088a223c3d68153052a01bc7838b4c8017008400681f5007235fc1178d33161a233c04080071ad600143bd826f1b0a3ca45348f1500162c5c040877b1b0a311c3718527000e0854006802109c210fc06f86550c961334261801a80173b141b080e119663a6c4ec891517fa244c03d8229009235cc4bb8dab03e6266c38084831942217c25081490e66258c005401b962e189c586807b00360dd414a817b0a8e038c074808f00a5006e58b853f169a198c0c082951926050c1b68edd04f1003658b8b0d007e003401f84e1039a02043bd81f3042a1a1a006c04d15c622cc03b83cb05fe10fc270801d003601ec3ef800d15b222641e988aa809b0c0421f80c300f6338c3ef8b711132107c21182fb062a040c026403f9e2a3ca400e801b028e2e4401c8d7f045e34cc58688cf0102001c6b580051d8a09141b080e119663a6c4ec826d045205dc4bb803f0ef609bc6c2891517fa244c02f807b01b5017e6d581f300d6120c3808ca10512128442586c302921ccc11c800a807f001c6b580391afe34cc0028cb3045225dc00e826d02ee04d446780e113b20d8474d82451d8a2c5c78a8f29172208bc58680811a3e02cc3ef803f05c636ac2138e4b04721f3c09c8483119609f4674871712b20cfc6eb899b14ce218c39587330942212c02f8cb70105002e65b800b1c6e019470f8066810738dc005403999ea2c34467800501f600e4586801d0036097a01cc03901c10206586810f162d01be3bd82ff15c6013a014c0430d722722010c0871626010417f802109c200a2029c27b16ea0a12010c08716260bfc40380890082008400c800502ca0264099807b010601745878093086225644ae833f162e01bc1908c07059e025458a804919aa154c2868b0d0102014c5734093810e024a04ac5090b09024e58b82ff01122c4c020800500ba201c4d78ec1161901be0028b13000e0bfc40388d701c2143416480890082026403d808300ba2b9c4d7823f02c610c40374087800a294458b808700ca26fc462804b03ca06c4313800705fe02544f98689172e0b2455589b11d3a10c42868c770b0a0dec58a8d59122601bc0d681630125025604388c505fe29440d880050096019458b815703422c3414983cb0002024e5e589c8810f026409984ff01862cf45864085846608da041c04105fe01542708028806f0aa401b4077874a0332026c9fb009901ce25d84b7016d01b658988c501420012032c0050e3e25746a5400b8bd6273451382050416002a031c0c50e362a9202ac4ed0042006417f8807011204cc00380bd02ca015446a8b0f11ae301c1b08b1512a2010402e89b30dda05144ab8781161a154c02c80990101017643889c30dd901564a88ce91d3a21c45f5404f82ce3732018c0070352013c589830500822a2c7428653006217cc02a40318352013c58980410b221eac742839b00ba013c58981a900823a141e580631626076458881a900823a141cd8a1d0b720f2c17f803100b205840448b6f0dda308c1e8817480c7189c1be80b504821eb40c380730401017622a808f09da0f846638bea80ab2c4c1cd8ab507c1013e0a6842d14a2013c025805500b20df42848c7f137e224c52881a90b720ff41f8805d1be6063c2f18e8507cd01764df85b903de0ba41eb8df280ab189c0a8404f8796013c0bc824102b1013e0ac804f02ce05a4611835f075a30fc1bc8bdf00022314528825300ba2eb402a851080bb023c17f8d4d0f16046c02e8d4d008a09cc58881a90c4e02dc32985690f56344c1098bfb096614cc50789f517462e5c0f581ed13623a742868e1880bb0a5451687de80ab006410882550ad201d2027cc2306be0eb461f8007011e01144628a5103520bfc056827b009e16e40548cc9052a05ec0b7404f88da2eb42738d4d112e079c2b4858b041e01366d880b68097231406e4047962a382c0dd824a80730134023403184b20d846528691018a0972017c0a30c5208cc0c281b904860c8c08c8bbd054a0a541ba8a33078e054c27c848c804f2c3c6c08b9a80171fe40914005800a25f45864005800a00c4462800b0476294458681a5033e29146238e308017009c17f808f000a00ec3918031118a012c0058bd91e2200e2005c005161a1f7c09a8031000e0bfc01d808f085a007400d8f0f118a2c5c0278b170c4e001c03d8005161a1f7c2168f0f10e2002c7268e4b07da2eec53284531669)) (q (ReplayFast.packedGroup 6 0x16b4725816d038630845138d3d184e160c1258f2903a60574024809f14320a540cb8131040e000c09b40218ad200f200bcd33196608a400480071ad6325c11e833d02b9003e0268005002e003c6728b16802300040268005161a00440df871319ca2c5a008c001009a0014003800d0042004404789e306be18542168d5d161a2c4c0118b171626297c03d8001004201340028011011e278c1af8b0d0a36056411f84a70b36010c37682fe804700f478782ff0b2600e43768b1511763532010cb1700422c4c0088001011e278c1af8615085a11b46ae800d009a0014586851b0b5a01d40ac86490ca6090411f81a9094e074445d8315128e009c0cc4021961a000430a804d000a10b40118009184e00040478615085a11b44f18d5d009a0014586823b0cbe024413b8025018206f423f877e802301340028615004201340028b9f0c92000400380110c2a10b4047846d0932127402b402180ea2c5a008c00d000218542168d5d052a00ec0008021011e00bc0088021047e000430a842d1aba023c006804d000a00b4586402f83362c4c4e386ed05fd00b66f38a9d0065009e2c5803c804301340028615085a05443138b16801b001c5868f0f001a299430a804d000a160403a8b16802700040268005161a1c4c016400d8002119430a807b1d260a42004c04d000a07845874001803601340028001001a2c541fa8b1300120e8458683610c0e2e5c1678de68013003458a801b009a00041b08607172e2c5c167801b000201340068b1507ea2c4c0028b0d0e26379c240800917ad003600d8001001a0fd40098b12802b2c3402c804d000a16cc77a897a80272c34026801b000a16cc0008055007d00360268b0d000a16cc28480591dea01ec23081788003003458a8509001a01340028b1500020e6c21681b68003003458a804d000a2c3400081a9009e2c4c4df8a510ad2012c43f8038801b005458989bf13ae006c7628013001a392c00a8e35009a0014027865f1b56001c6b5822f00020cd46b98701139a2c4c3788a270d5e070c6108b0d144a34cc68f8cb305c6194c5cf8649162e00bc6bf87cf021e3c54241881303be1fe44968927125e2f4c3ef8cb71a42011c0538f290305003600a8b131126006c4df800d009a0bfc0028b0d00720b3c0b180eb11fa1e2200ac00d009e013403d8005161a00040d482ff0ca62e7c32480410b22031c06887130f56344c6f384810426390c01e80890132201c255805d16b61ecc58b400d919e2c3446c8c25162d00060268005161a0d3c58a88cf009a00040278015003601340028649162e189c3298b9f161a0bb46498f29000e0bfc6998d6b004e35fc0288ca102920d3c72580130cbe36ac1178cb3045235cc3808cfb02562c5478a8ec5018a008458683cb009a00142d681a905fe01ec0208713100e379c2578063090200345eb83d10fbe1792010cb131c6a00844df889314be1bc451380bf0ff2045c3ae8879038604a4014892f184232dc3ef8cbb008e07d40988a19040d00063bd8001009e005400d804d000a192458b86270ca62e7c58682ed19260f2c0d4805100f6197c0b982c90e421204148899b01c22a1c1bd888f0f3a14340208c77091634a4196815b15f2016c31c8071023a108c0aa400180360134002804f002a2c5c1768b0d079616b431381a9173e197c4cd80e10f3a1e7c2868bb50e26379c240800106f6223c6038af916aa154a028c04d161a00141a78b150cbe1aec3bc87750275009e02681e100090056026800503c22c3a009c04d000a2c340d4804f0cbe36ac3298b9f0c92001c6b5807b002601042c8871300a2013c69980c9009a2c340028a250cbe36ac69980071ad6009c11e801502b9014619a8d37143a031c06887ab1a26379c24082131c860424591803d19e2022409f8c970cd6085a00ac04d000a197c6134013961a28940268005009e197c6d58d33000e35ac5898893002a0d3c52f8b151892004c0284015809a0014027865f1b56001c6b58cb3002901460ae823c809f01340028b170a36189c21680b6809b2c344be403f962616441a7803d022600fc4388ca4809302ac794800a805b001c0df84ed005900fe5898b1507360ffa00ec00705fe023c21681050502011407b862501da007201ec88304a900e658985b300f6016428481b50ebe05e4625837706be2c0a011c1a9011e01047428a1d1d2d0076542801c80432c4c002834f162a0fd40ef401d8332052a00acd330452347c00a401b839a2c441158004802b2c346998a250329004e69980c8801720fc04540098012002c1a7870f1621002e00485b306aa14ac1d08a1d1cd616441fb824f02ce197c14a8055162100261aa8015162a036c588800b002a036c58a835f0a56000411580088017287473582ff02ce0a54115880706c100264a88b1114a60d844678ca50ef634740be803d0e3e39cc4e087d113ea1d1c0048a6704ce018426340058036002c5898a51000a23145da804300f62c5c3138b0d02f6008c01082ff02ce220c00982271e0e04540e9401b8036002c5898a51000a23145da8043162e224c0368021003a05c4164878303fe06840f28227188e2c341e5803f00d231bc225803911cd00fe0028b15145a381402c87df1bde0fca01ccb170c4e311c01c806900e61954268864b19262a9201ccb170c4e2c54516837d01ce) (ReplayFast.packedGroup 4 0x1340028b0d192e1c3c6d540158a12005200bc04d000a31fc1d9856501a5004600d804d000a146c589800f0c2a2c34310803080070034000804d000a2c3456e8cf1002204d40018011002e2c5a001ca1d007a06a402282ff0076162c442801d162600240068cf1026a023c001845903ae0cf445d80fd10e228da00ecb150b6635e4719819d0ca6007200bc04d000a146c004800d19e204d40478da71b2a1854586842d02b2090411f8251094e00ac19e8b131122249c45d84a51a5e21c46674011809a00142c9800d15ba2c34529803c801f01340028615001e01d458b400f80f6000400884ed162621c430a804d000a2c345cf800f002e02ec24f808d06be008452f8b170c4e0564253842b04a21a7c2cd8043179d008600b800101760ae402680050ca600440068019057a2a1430a808d09da2c4c27384f1085a2c340d482130ce604443d5803500f9005e0268005161a0034010800f00f600442768b13011e10b430a804d000a2c3452f8b170c4e129c45d801700b214243af8bbb06fa18ec2298c2b125e07043be80431a5d005e000801109da006c0268005161a1c3c6d5800d04362c4c52f800f000e01ec58b84a700122e7c0f08d7f1ad634cc659822912ee005c78a8ec509423a6c74382471c6a15f413681770e0217ac68287f90de2))) (q (q (ReplayFast.packedGroup 3 0x13458b800505d9004e14a801185fe327a005c04d000a2c5c00081bf161a1c4c672400380260134002800d161a000c01e86150ad201d458b40038036001c17f82471ad608bc19a8d7300061fac1f78e350bd6005458986f1001e2c345128d1f00021854743804d000a3c546998ec5095a05040428d7f003a0aa401b87f919660b8c3e7870f1b5632dc0fe81911842188465083910e6a2c5c794809f001600442218e4b086500560108007009a00147878b0d162a06a400a852b0ac225ea00ac0071e1e2c540268005161a06a400b801480430134002800d161a00f40038f0f162a06a40da846500fe0eb400a401d8006) (ReplayFast.packedGroup 2 0xd7c5ca8e1704a22c54014859a801b00240058b13011e2c5c00f80190036185421686270a2202645ca8e170b89002658b804d000a0bb40268005161a1c3c0018009184e006c0268005161a2c5c00682950026023c2d6800f03520f2c15d86a300222f2c4388121027a276c66a4013801a0134062871b0026)) (q (ReplayFast.packedGroup 1 0x14344ed8b15003e006431380991dd10006004801f0032000c0058b1314be0004047804d000a2c5c28d8615001a031421686271576144405d809902b2) (ReplayFast.packedGroup 0 0x804d000a34cc0038d6b03c235fc06489768003003c58b80090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008600800000000004000400000000008001000a0000000202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008600800000000004000400000000008001000a0000000202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008600800000000004000400000000008001000a0000000202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 85, 87, 100, 115, 158, 174, 219, 229, 230, 235, 250] 0x40008600800000000004000400000000008001000a0000000202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
