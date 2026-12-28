import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b61742d84b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x2022043c841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61b43584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea19431825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ea2d459895) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xfe17c2d857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc56831) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x11a804))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x123816))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c43786d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1de39c578a7)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1da394718c5)) (.fork (leaf 0x15224444809) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344668c9)) (.fork (leaf 0xd618c2582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622bc5388f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232463889)) (.fork (leaf 0xd219422825) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea15429815) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631c61883)) (.fork (leaf 0x10aa13) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x5a034)) (.fork (leaf 0x1e22c457831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722c454889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x11218d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c6584b)) (.fork (leaf 0xee1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e324638c3)) (.fork (leaf 0xe619431823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ae31c4b857)) (.fork (leaf 0xea1cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb615429813) (leaf 0x15222414809)) (.fork (leaf 0x1e62d459893) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2b45582d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13683c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10d1e3)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1101c7)) (.fork (leaf 0xda1a432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10f1ed)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d452895) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x19631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7)) (.fork (leaf 0x1822c457891) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10e1bd)) (.fork (leaf 0xba1542681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc53837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xd619431843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x10e195) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c434831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae15429813) (leaf 0x14620c11803)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a432829) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec578ab)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3a472865)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1101d9)) (.fork (leaf 0x1ea1d432855) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842e851) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c72869)) (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be3646b857)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2102202402803004)) (.fork (leaf 0x1822c456891) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2d81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x102169) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3184b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2781f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b23544a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x134838))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2d45683d)) (.fork (leaf 0xc21742a81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1dc39867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c437851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x102a03) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1622bc568ab)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x108133) (leaf 0x1ca38c62865)) (.fork (leaf 0x15226444809) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234466891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1a432825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c6786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f851) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c728c9)) (.fork (leaf 0x16625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x6a054)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22e454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b899) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10c15d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1b634c6589b)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10d197) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a432829) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3785f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xf61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x112a23)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x19231c62889)) (.fork (leaf 0xea1a432825) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x15a29416825)) (.fork (leaf 0x17a2d452895) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c631461883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x4e01c)) (.fork (leaf 0x1e22c457891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2e45b837) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c61ac32863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12222408809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a81d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d239462865)) (.fork (leaf 0x13623445883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1aa324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235c63857)) (.fork (leaf 0x10116f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b448831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x118a2f)) (.fork (leaf 0xc217c2781f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e636c69853)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023e478881)) (.fork (leaf 0x1622bc56891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd219c32863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x2022043e879) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1de39c678c7)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x12622c41803) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xca18c22825) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3345686d)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c64859)) (.fork (leaf 0xe618c29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045e8b1)) (.fork (leaf 0xbe16c2b81f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15626c45883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e334658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x123896))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca334628c3)) (.fork (leaf 0xce19431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233464851)) (.fork (leaf 0xf61ac2582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c45782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c678af)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646a859)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f85d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5d03a)) (.fork (leaf 0x1822c4568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a433865) (leaf 0x12689c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc54839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10615d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce324638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x10613d) (leaf 0x1d239454869)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x19222424809)) (.fork (leaf 0x1762dc598a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10f1e3)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1181c7)) (.fork (leaf 0x1ca1b434865) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x131832))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a631461883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x87)) (.fork (leaf 0x1822c457831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a452889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc5a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b452825) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be36c6989b)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x18620c21803)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d83d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d855) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b234464889)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842c821) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe214426849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e22c456891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da394568a5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023f478881)) (.fork (leaf 0x1822c4578ad) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c6589b)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c66891)) (.fork (leaf 0xf61bc3686b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043f879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0xf61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10e1ed)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc29833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x85)) (.fork (leaf 0x1622bc54831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x105145) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc21742681d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0xe21b43582d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346588b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459833) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x104a07) (leaf 0x114621440))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x17a2ec568ab)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e234466891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d432855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e859) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x73066)) (.fork (leaf 0x1622b454831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446784f)) (.fork (leaf 0xd219c32829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xc217c2d857) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622b45282d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239471865)) (.fork (leaf 0x13224444809) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x10314b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc5588f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x5602c)) (.fork (leaf 0x1622bc48831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a452889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45b899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1742681d) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c638a7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1111a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1dc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa33462845)) (.fork (leaf 0xe619431843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239452865)) (.fork (leaf 0x13623c45883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619c32863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3646b897)) (.fork (leaf 0x108a0f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe16c2b84f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023c470881)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c23827) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c61847)) (.fork (leaf 0xe61ac31823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c861) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116e22d884488cf0fa41f282a888cb2c5456b8a81165d118e0048b1b151e2bdc59a446195a62bb422a445b8fb611663ec844e88af23ac5fe88ee88ab2b2c6068ac688a7280c50282a6889f23ec47a82aa870b25dc227438387060e141524451852a253c227c97b0555111617c82a4810f021c3c944418d76281434a443d8cca2d34080841982460494154440587020dfc152429596aa252c14a894e87fb021407c4373969a10a404580f886930dd41b982a486870d0c1a482a887f73f247ec42e985d238a21f8c2e91c4d0f4e1748e24879f0ba471143cd85d23882088c1111a7d0f2e0888d3c8793044469d43c7822234e21e2c1111a6d0b8e1718d3087870b8c69743c185c634b21dfc2e31a550ef61718d2885cb0b9468943bb85ca34421d3c2e51a1d0e1e1728d0c86db0b946854355865232ea1a9c32919710d361948cb686970ca465a434785e2326217fc2ff19110d1617f8c8686270c4c63d432b862631e2175cc6b06560bac62e433d8656316219dcb4b110d0ce65a386ac866b2d1c3334333968e18ba02ccb4900b10cc64e28c0313910cbe051832d8892045218cc93113d2270a17bc73717a21cd2179c37b05490bb61588661124e196a174ce1d0002387a017c115005e046a173c08501010b9668382b91a110b8e69286c11a4d073e68a8b8d1a2d044669982d31a69002e0058ce319e5002e1968111065232f41918caf0632327c17f8c8f039e0b9417382e905da0b8c0058fd71faa307a005c00b18590b8e1718c3a85db0bcc62242e985da314a173c2e918c50b961728c72839f0bdc640411186520c8c17882ff0626333c6688cbf198232ec6558cad1942326c6448c7b02220bac1738c5b18ba315c62581cf18910446635811118c90cb66698ce086570cac62382af18910cae1738c4a865332c41648cb286470bc418c8c9c85e30c8c19482f105d60b9c6368c6f18ce316c62e8c57189607346244329862631f2191c2ff19150c6618c831305ee31fa18cc2ff19190c4e63a800318ed0bfe64182b119090bde17282f118e10b9617482e518c10ba617682e918a10bb617982ed18850bce17982f71faa3f4c60e42f7801630aa179c2e318710bc617282eb18bd0b9617482e5189d0ba617682e918810bb617682f11fa63f4460d42f1801630a2176c2e3186d0bae17282e718990b9617482e5187d0ba617482eb1fa23f3c60c42eb8016309a174c2e318690b9e1728c3d05ce0ba47e68fcb18290ba60058c2285cf0b8c61842e585ca0b9c7e78fcd182d0b9e0058c2485cb30cc171cb49185d002e5a28c20801300245e6800a85c300245e5800a85bf00245e4800a85bb00245e3800a85b700245dd800a800f00245d1800a800b00145b9800685a700145b88006859300145b78006800700145b68006800300045b58002857300045b48002856300045b38002855f00045b2800285572d2c5a38b5e85532d245a28b5c854f2d1c5a58b5a854b2d145a48b5885472ccc005429f965a002a14ecb0f00150a6e4f8800a8533226c00342979132001a14ac897000d0a4e44880068523223c0034287911a001a13bc857000509d642a800284e721440014271909a000a134c84b0005096e424800284b3210c00542579082002a12ac6d5000d094e368800684a31b34003424b8d96001a122c6c9000d08fe3638006847b1b14003423b8d86001a11cc693000508ce3488002845f1a1c003422d8d0a001a114c683000d08963408006844719fc00342158cfa001a109c67b000d084633c800683e3196400141db8cae000a0ecc6550005075e325800683ab191c00341d38c8a001a0e8c63f000d073e30e8002839b186c00141bf800e186400241bd800e185c00241bb800e185400241b9800e184c00241b7800e184400241b1800e183c00241ad8006183400041a98006182c00041a38006182400041958006181c00041838006181400041818006180c000417f801217fc005417d801217f4005417b801217ec00541798bee00220bbc5f3001105d62f8800882e717bc00441718bd600220b4c5e90011058e2e0800882bb16f4004415b8ad200220aac5670011052e2b1800882931164004414788ae00220a2c4550011050e229800882830bb4002413d85d6001209bc2e9000904d6173800482630b94002412185c60012087c2e1000903d616f800481df0b7400240e785b60012072c2a90001038e152800081c30a8c00040db8536002206ac2990011033e14b8008816f0a5400440b585260022059c183000902c60c08004815f05fc00240ad82fa0012055c17b000902a60bc8004814f05dc002408f82ea0012046c149000101fe0a3800080fb0514000407b8286000203cc141000101de05b800480eb02d4002407181620012037c0af000901b6056800480d702ac002406981520012033c0a70009019603d800080c701e4000406180ea000202dc071000901360378004809301b4002404780d60012022c069000900fe033800480630194002402f80c60012016c061000900ae0188000805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xebc5aa4759800221623abc2dd15411d5616f8b128ea7001445045ed85c217b207ec0fd16991cfe4a88b548e7725345aa446393da118a395c001055919ce0528b4b0ce51ca64a78b5485b70b6c4fb4727857205321d6c3ad16a90ec61d88b5487670ecc5aa43b7876e2d5222ec2db08b90ed61da8b548e430ac404040f781ee2d32080c101169903e607c8b4c81f703ec5a640ff81fe2d32019c2af00650bbe00282ee8ad70b742b54073800601ca34ac2b90d290a8600382a08e3f0b84597471d80122cd238dc79316a11a4e158865a8bf300242fc44db89b6137c5b043a78f8a1312189c3a7062633fc67b8cf502562d32189c693169a334c66b8313197e030c660471585020972389c80917d22032386c301060a0a92069c0d701a60a92385c9c318022722362c51d0a362c945d986c48e130a2402981148e0f35d43a08d768e0b00242ea85f88913016c01f84888c4b0abc45386390c491c0e4c5899116c51c0628e8bb30a351a463488c688a4b14947ce46ff8a4a3e6a349c69319d919f633e8c948caf195c65246f9831e065c17946f596aa21b44f0894a8de32d4433186ef96a21f1c3cb46e59b8a1f2c6e346df8a5a1b5e2a7851c8dab3b744be8ede8da723340218b4c8da31d3c0ff82ab000a0aa2367ce03106e3802366cdd31b8a2e846e346cb9d1a23f474746c9931a2d8a363cb4d01f22e1407b46c59162270a361c2d709991ad60b784ca8d5b27944e146ab883a10b423e83308c93113c32482aa8bb703642ed825c8d4b2b5c5698b628d2f2b745708b5505821292332c4f916c62b4c56446238a3a2ebc28a435792f225d45b143538cca0d365a6810116ee03f21a3c20f041a0a92194c6bf0e590c8e29584a485e3156431142e5855e1892171c92712460a9a0e7c1191702047a088c3e707c62d82082ce8d06ae3a3a06fc9c7180a270a005c1cf0d2e044417182ff1a460b941a9834700160bc419183291a0634146698105197e33d464880df1699041664c8cad069a32fc67a810519410d3665d8ca91972333466e8ce319dd0d1e1a38cc906990d4e669835319ba33c40058d048d2f06646a641cf9ac2357c34b81cf1aa11a5e17f8d1f07860f2c1ddc1991a950bfe1dd86970d2633c417f835319bd1a5e680869319c633aa349c2ff069b334c66d431385d6331217fc2eb068e332a175c34d0d261a5c17f83130d220baa34bc67d192d1a4e32b8ca68d23319431d8c668d1f383c0038e108d0f39240028e4a8d0b395c4588e588d073c3c2268f0c8d033dbc2978f708cff3ee41708fba86ab3f040048fc286a70d1c66683550cae0c8c655434786a619fc33e83468cff195c654467d99222d446498477169906666a081991a8519ee71e82d91c7519e623e82a7115a270a333cb5115b61aa43c946598d7e20c43de46579942029465146559d0e3a6c74e86539d1a3a3c7408bb51cf111fe35f883108fd13de5658acd127213da328c2ab05920aa2327cadb0eca2b2a326c2d106020ab2325c86b12a5192643388ce8c8f1f1c3e2844e8c8b1e645a8464389b2131a320cb5115ba1e5211dcb51047e08ec3ca41d78e6208f40eb82aa8c7f18d43ed84988c7b1e445a8423d8e5a08f439846358fbe1f8c227462f81360aa2316cedd1dbe166c4c98b5486ef2b0c6038aca85e70ddc17940f587aa03d41ed462385ae130a310c1930a6a070a125c23b04961cba30fc81d169a010407d461d8a6a063c28b461b8a5a129230cc4d509ae0aa230bc0c501920a9230ac5270a662d82309c91312320aaa308cb5510da27544928ad90c1f252c5aa460d8b261622305ca930e5918261c283d70c0f263c4ca82aa8c0b272c5eb89cc8c07055c2454307860e146a300c4d702ae12a22ffc51d1762145a2fec4d702ae12aa2fdcb4d000600ec155810101f62df414a45f7859e13542668b8f098d17d64f289ed16c517ce16783f307ad17c6590893b0d12270a2f7c0a7055111f649d847c8bd722a41534035806a2d322f4c93911522712292cf971f32149456f8b548bcb296c5308b628bbb35ec6c845c38db620422e0c54b0a2916fe4a98b548b7b153428a45a78d721ed227ccaf109f116967c182dd1f09168e58e8b348b3f22944e5459b9dba0fac76f45878556161643389528b072bc457d84988afb2dfc08c45699d623b122b3cf1905b63c6a2afcfa30abd159614181188ac721dc1554561889e2332286c50d1f59157e2868faa8aa315445aa455d8db21aec236455b96362cd224bcaf715da2d8a13bc277092d155e3b486948aa30ecc5d383b48a8b23e424945418e761cfc5b145319ea613647aa45259f2e16647cc451195361452287c8f117a223ba286cfa705be3ea2282c77f0efa0a9a281c453158513fe57f86bf0f6913ae49b84ea89f32bec5b144f78ef61de415344f1914a1202275c935054d13163df8bf30f6d128e3968be50e5d126647b88f916c5125e11982a689272bbc57c8b62891f21ec473448b89522e9c255448982de15340ee448791d22ffc473445188a22d52241c4c9175a132a240c93113d2273223fc77715fe1ed223ec939054d11ee16f85c288f30aac227887511dd11de045866516a911d625284ad015e1354154444585fa1112239c54d0a9e1cb2238c085010e2b745aa446f96021ed2236c2b90ede1a7434a446b95ba2b12234c15708cd) (ReplayFast.packedGroup 6 0xb924a1c20b041222624a0c5a90b6e2b0a35bc6b70f7924fe26183d50d820294262493d85b225bc1ea49379032248636d881291a3164c468491f83862e2c0e4491996aa0afc1f283b6922f153c2a588e6922b1bac0c988069227201c5f3880c92231ba437382a6921f1bac28b485f831e0a923adc85f10e21d62148c443018210520ebc8e711d60a440eb46e38dc61b84153422d845a08bc3ad490b96aa198457489089143034c450490996aa21b444749078556113c43b88f0920b191c22788e18d4e1dfa19acb5501160cd246fc8630eb1236e5aa86630f0208bc39448d990c2197a462c9fb118916e62cc8593159107b62d685b9158507a60f481ed08cd235e431865e8117022c5a648d18b322b12462c8650cbd0ace159872a91870b5439548c182ae071a45fc20b04120a9245cc2b70e5522de131826f101922d60ef81e3055122ce06c88a18886105244fc52b0a2d227601c81a10065226e21689e116a92266184830b0549225e4ff8a01054d22564ff889390f61d62448cee91dd6166c7688eb31d79223e5aa89d50c1d223636d8819101d2226374868b100d208e26985a1099911964ec82e110461192443cb4d02022df407d48858a560bd428d48818b6a05b4261483d811203f2414cf331e910f4e7948f0507a51f7e7708ef28fbb3ae476947db9d723b323ecce931d511f561a58e7c8fa339a473e468f9cd23a0a342c68f0d091f3e6e58de08f9b372c6f347b186c236d23d4cda11b691b466d08dba86930d246c840c5818a35b2367cd551ad91abe0628d668d0f35546b346818cf61f7c771467b8ca21f7476746518ca21f6c75d4651879a1f6475543cd87821b3c74a43c186961a1c73f434b8ca20d2c1e083cd1c65194633d8e6a86970f141a587d51bf10f161e287d11bc50f161de87cf1b990ef61b087cd1b6d0d861b087b11b450d861a487a91b250d2617383c51af90b9e06283bd1ad10666158801306920b9a062c36d0332355a040c2b1018a0214102808086bb0d84481890d06ba194233fc74703ee1b422abc6e713fa0ae435d86a10aad19de41e86768cd32c3435745e7965226622ddcb29111116965938828867b2c9c334428f964e2a1a02fc28f00bd0b1e2dd82c680bb179c02e42eb85d6339c19e868119f90db6175836d0cfe33a2292c5a50a491a4634885248fcf16943f348798d221f9a435cf511ec121767a78f6090b33d447af48579e9e3d7a42acf2f1e7d214e7978f3c90a33bf432b484f9db63bba426ced91ddd212e76d8eec90933b6477648479d623b1a422ce891d3d210e7458e9e90833a24750483f9d163a8241dc3cf1ce90ba66f682e8906737bc17448259b86375a410cdc11bad1ffe6e18dd88ff736646d6400b801636223fcc00b1b0d0bae3fc82eb198d1fe66618cd886ab3ec41aa43cb9f5e0d521e1cfb11f690eee7d78fb485ff0bfc6b8434585fe35ba005c2ff001635ca189c3451ab10bfe3fc83bb07960f0c18982ff1a411fe61a28d5c8fe70d146ad43559f660d52286cfa50a1914967ca85248fcf3e4c29246ff9f221bfa3f1cf8f0dfd16967b685a48d233dac2d246839ece1a4233ecf650cf9195e785865687e33c241f845679e0e159c3418f128acf159c78f47df9d961f7675b87db9d4e1f6674886cf9cf61a1e33d8e66879f38e41e743c99c6e0f221e3ce35078d1a1671883c08cf70f3434286871c5e19ec71f46878d0e3932342c6851cb50ba66ff82e8877f37f41df43879bf60e1a347cdf706950f363ea83cd0d1e37d43678e048d1f1a3c70947d59bbe1f466e487cf9b661f366cf87b19b1e1ea66bc83c59aca0ef60cc8d5286db33ec19e41998d0206641e283bd1a3233e41b6419983323512340cce50cff330c66a432b98ae0caa1fdcc5506550d561fd83550cfe3efa1aac3551f8d0fee1fd86810cfe3ef2340c3551f8916962d28f810d023dda2d2c5a51f151a463488f7f0d023dd2348c5a51f1119f633e8f7d0d023dca33ec5a51f0d195e32b86831e2d195e2b38f2287e30fc43418f1487e3159c79043d387a61a0c78843d38ace3c721e7c3cf07a619ec72343d38d0e39521e7c6851cc50f261e483cf0cf639121e7c6871ca50f263428e60878f0f1c1e4867b1c850f263438e50878f1a1472f43c187820f1c33d8e40878f1a1c72743c18d0a3972174c2e907821b3c70643c18d1e386a1dfc3f1077e1b3c70543bf8d1e38621c3c3d3070e1b3c70443878d1e385a1a5c3cf06961b3c703434b8d1e38521a2c34507920c4c68e83c0868b06646a4433d867a0f1c1df83871a350cf60cc8d4686570d2c32b867d068a0cac19e86908f4b3de42a78f7a8f472804350876f0d29116e003881508b51b2676e8edf0c5a1b2232fc001115a21f442c465b8562197c32d464b96aa262432546c38b521b0a326c0010c99053615c815302991e7e15880bb013a020234bcadb0d2d182e029863b0c151e6e06c82030502177c0d2825c8f330ac405080808c07135c30142ad80020ad415645a3856202141b4808083370ae40cd816b0299002600485a28ab700242ad479795b627fc5624441857211023cac3db175a0f723c9c6890ed60bb23c8c3df17020f6209ecb510f362f4c3cc4121824204f4254457d8afa04722aeca050ab902e616480b88f031e5c5a8477f8f2a2d423aec79b16a11d6e0038844875f))) (q (q (ReplayFast.packedGroup 6 0x70a5c0c079106222340e24b7f82c22dde0c78726895f055c26b84ae80d30464034811496e71a2c23e4b7196d600bc07a82a896df1b2c74b41d5919e075414c82aa89bf106426f8b5896db2bfc5614b6b8246026408d406d81f201b407d41f79aea35dc0fb81ff05512da62248b6781460f525b2c1c10156070a5afcaff09ed2d7608681070f292d6e36086bf098d2d66093812916c12d5e0b0872685670d9416a82b296a7050415445a38142168a5a7c1910381140e57f8502885b10742168b4b914a18121b6ca8f06d92d265aa83ad176e0eba5a3c9db089a0ffc4e649bd85a60aaa4bfc80f17ae2042357c89711bd0d2616187f90eb10cae5738d63169a0cac66986af0bba2adc1a447a58f4a26f47928e9d1d5e3a5c4bf49d78f4a275a4bcc7a512f11a463d2869090a326f442843d39e4a26f41e9467d8f4a19f22b3c9bd0acd1fce57387f28d0b26ec342434b95ce26ec4e5834b1d050f1e4dd83c6879326ec1e4483b937620ea1a2cae706890c4e5738312818b272c57380c485ff2b9c17f4651939626ec57386511d990f0657389bb13960f023eac9cb15ce26ec3ea47b195ce272c3d843bd95ce272c1de467b939626ec573867a879b272c57389bb079a3aa25a2c9cb15ce1aba1e2cae713960f125a1cae713960d22173cae713960b9a1b6cae713960db2175cae713960baa1b0cae713960d846dd47fb80161fea43cc7a510f114963d285248fcf1e943f346838f4a1a0a42acf2510a9214e792885287e326f41f84657937a3bfc32b4b419e4a3caa2d8cf251e590b0e43782c316a9111e2d88549088e0a2c2e985f8967f2d34092803b02012cf60b6872696770b541ea4b398382011c0e34b3796aa0a9c49688610c1d06960d281a705491f9628d8b970a3d1f863f287e105552cd6131819303812cce07f8b7501f92cc643e89f4965f1cec5fb8728925b24ac49682a694cf2bfc56c8a66965b030408d4b2b87ea2ca609882a8964f2d541b184670aa12c6e746835d1d1d0fd61f683f516c111de23b8b50962b1ddc5808ac296272bfc35f87bc96232d5420e8550949b2d5475a859b14992c3e29a81930a2d2c364578b0b93d2273a582c8ab160727544e24af78f4a3d3452c886b0fce1a0c579c50d0fc6157c57148a78f6e2fac3da47f99146229c15347678ece2d42005cae70ff2002c575cd6303cd002e1a2800a95cf345468b815893970cac5a649bb9376272c5aa49bd937a2d32571cfb706a92b8626184c702f225da56fc54b0a412afe20e88b2957b2d340648263006e03e255bc7071aa12ad616b8aa78a96130a550c6b30e8e1cd2539c19114fd0e561ca838d01f129c65398a7105552a765a887c7153a0fea54fcb510f8e1bbc54ec2110f7523060ef88c08287051c0a183da952f290c48c82a8952b23b411e844e95230b3c1f2879090e7216c4398758951f33dc0958cf495172d3426b84d50c32106401a8886950f107420a40f381e603ac1d74a8380aa29fe01b803294fb2c042db83de91c32d443e288e08d4f2d443e286a70c89088626482210999094638d82510f0108fe11f872e94ef18642414095812a260a2cec59d0b161622537c19314db14b428b4a6b80fe2262434c44f10d20aaa534c0b305511ce639c86b305ed2676227899c92ff3ab47618ed512fd299e4fc8ac694cb2bfc35b499b9336233a531c54f11d50d3e1a782a894c316ac2c4409d813a0202049c0931305297e042879e8a47148c5b04a5d8c3212a252ccf5b0a61295e0b284d709051f4e6e287d31b8d29564bb859508f5294e5a887c70cc60fea528c5970bd9293675e8a4b9da23b921fdcb510efe2f643c042eb99a60baa195c3fb00860caa524ce6d1d01291e0c38a3a948b03f402280f894872d5404483e90aa1079e6ba81e71aed28f676e83f91dbd28ee15488b5146b00ec48f4a318c6e0aaa516cf351e8d28ae5a88b5513ee198c32042c596aa21bc5a282c483a30ca435f81d0944f35d43a78d76944b36746d24a1d8d661cd412987be94331acc3de82530e69285e2218a11823a03d420c4a0f941a1efa3ebcdc50fae371a303cedd0c0e3b7a506c22304221ca24fbc22f044a1ca2114c5bf0452183a1d3c6b3074d27d6430875893e709e41428976840b080c10282a493e3025c05c49e391d62fec47649e19aea1d1c6bb49d79e8614c442b8f4b1eb625e24e5ce2b058638b24e0c2b7054926f6780889b1e0526ee715886f1c5925de2698976936b106407d41d183a21cd24bfc84f1122214477c885307e225fa4c3c7c3130d2676155864910ce266e5e788cc9333263c2c246b78f8a1ada4c8c03b055104fe23b80f8827333dc67a8139027e0aa24c4c695054d261e3e48b62930b3b54774498381061c824c0c54b0a3d052e0a58b6090eb113c155887511e121a643488ca92ff215c79689791e723d2c7ad497990f21a0c28687e30776157c1e5497789a22d824bac7c70555257e6d28db892b723245fb88ca92a7198c4aa454789a2151c26549518f8e19bc3dd46278c4e0b922c3c6b30f8a1ef2122c255048a1ef20eac8c703aa233a1c2cb5508a20e143318586929f064c2ffc52d0bfd25365aa886d15d2183a06cc0d912970a0408a459995d616645aa494996aa198c48446f58e36089432245c396aa2ba437a40cb9032170a063c0c701960a924a3c2a71222) (ReplayFast.packedGroup 6 0x14dc26884ac984f20c40eb4c258d723082611c0cd020530863508694983f1cf43994c1d80aa047260dc765175118f65a8863d0e35030e0618b4c96f3046c5bc811c983321444294189817a062453f4aeb85ce2d0c2ee8aea982f106407e4b7b82362dec08f4c159dca30365a08ef50acd1dd63b988068acb015c2b247738eea1dcc1534c058042007c09c8b4c82ef303419889d5180905d60bb817502352ed67468bb51d1d1f7e3ef83d2981f20c44074c0d92523012603c535180130161b38b548bd722ac2f54c018dd6146a5ffc7bb17be1ee22ccc59916a12fae140811a832306340c882a496672ccc5a6463d97d618f209bc137055127c66d886e51b72373a1b6cb4d19a60db23bdc41913e1043e261810f099511be338877b08dd2ff64978933054d2fee49986710d25069e0d3800d05fa00e430b4bf796420a9c2828689100d136e093812909b61062291c5290a451b366ea86cd1b6236e25f3c9d5124a2c142f482a697cb0d9c2d6860c85a30b441b288b8960724945814617854a185c0194be3889a00ba3ebc7d30fae0aaa36ec6dd0c49034606887208fc337143f08dc6978f098c0e14bab88a62eaa23dc3f708f507f65e0888683f307e40fe8b608e43027c3904bc1817602f41524b7d884e2d8246ecadd11b92b067748f5b1df23d2c1f8873b8b623ce2003c5d9164a001c5c782b9177a11f206dc81b14f61c7a003c73b0bb22c945c782b916fa036c2eb857f0aee15bc0038b8f164a2b025becbbd054d2b06385844d066227a45e383db08ee2f0239dc0db0afe15dc2b785d70bb22c940038b4d171e160449c85e913aa2d5453882c310fe27fc26f8ac10e75036e34482b90d160a9c2bf85770ade001c5be8b7310fe054c558856f169a17142e885811582036a5f0c5e9138a22ac2824bdd8a9a130a5e2c54d09951a363458689054d137e5aa82bf14e1036e0c787270d8214b4346868b0d12225c2fe84ab167a20c430c84d109be2d44453803b167202940e280db006225dc21d811c95832b042ec8bc516a12e1608a8b85022d2f1e4ed89d507650a8634582a0978b2c945d14bc1814a1a4a5d4cb01159d2e0616c879090ff22b43ac887b10fe1e425bec68b05721a241538b4d058621845384b7787b62ea41ec45ef838e2ce42f74a7196aa0edc5be83b093ef0afc154473b831e14b40a9848b0e4e02a41548b390e761c4a46ecb5505822d5421483b6854306540c082a091b3276c4e2486f81460f6a045c0510af9001e003808b16aa175c592881d93aa2d5449283308e7720745a8447788ee2d3208cc53502311316538800305510a8640c86e31011058e3b68add159d051e3bb8aff159d050600183f30551046602081c0800f022c5aa82b90d161a24153800708a6249446c407d80a20472003c0070bb2022c59285c50ba215bc2bb85810a5a1a2c15c8689054e2d5408c8897098a2d443b68ad910ca249403c807d02c220c444688dd02820aa40018b39103a1bc4353851b055622c43ad4119969a1a3408c847716a21db4150807900fa058441884ab0282058c30c84d1111a106459c8b3304d6051a150c15316ed04665aa81530956129430c886f031e000c0a08b4d16aa249439381610eee10645a88add02321cec3788251054113165aa8865124a131426148dd899a131616c834d915a1d620a3c14716c10a864c782aa82331a345aa892515ba2e544ed860e800f175c2ec8b4d01162c942e285d10ade15dc2c0857f0a1213ec00384770c220462003c68b05721a241538b55124a001c5aa89250d160ae434482a71152275430288610a9e2d34346854d0a7e1204150844d05b223741ea80a501461ddc4188bc50e4e1b0439784c50f6a2a945a8804113ee19fc5c042a18eb22aac2df83f707de2d645b0834d04d5001e45489d510c2181429f89ed13ca2f041fb83ef13262d8400381190d5e234c15088ce823304645e2c07902992f065aa85bf17772b745a84bb195ba1c6a5d7c0a5014611fa150ca7b14ea2d8a08cc727096a12aa06ac0a508fd02d65aa886515b216fa045c5d9164a17142e88581011614b45dd850905421a2c15c8689054e2d345b988a9029a01e45d88baf02321a3406a80b5168e291208ccb510eda09ac5d28b39178222340238118975f044429f42a19776142429685d9164a17142e8858105422d3401d8bc685432e3c5a88713179220745e28bae823320dc15040b5974a1a3406a80b5178200b408c4bdb95b62b3a33cc31913d222bc33c4bc7973a2d443b68b870e252eee29685d9164a17142e88581178e144c5dd4bcb8d1a2e945e54bd993fe2f325ddcb5117762e740a68b4d00761db45c04bcf8d1a2e945994baf975e1c9a5e6c8a911bd2f2e5a6803d085203fa5e4c76d10321c4a5e3c51b031d2f1603e80791672071c0538466978722a43ac4bc18d1a2e940804bbf906e1ef2045c08b0a592e7e3468ba51729022e2c08bbf0bb22c942e285d10ade022c0c78b51169a00ec5c38b9d83f22e72045cb8f0736022c0c78153094a199c02287130d1a2e7a5dfc18f17772ebc5dd4bbd906222225ddc727176305842334baf829e119a5d6c9f917572bf45674045809201140e24ba5824a2d325d1c83111192e7e5a6803b110e09ac0a981c5173b07f40884b95969a207401d80fa971f1db45a84b8d82b207125c3c819103a)) (q (ReplayFast.packedGroup 6 0x14322afca410abd33ee6298eac99f3335c6cb4cf399ae365231fcc531d5d116631f8459093100ce025803288a3094422849758f8a25d2678c4a5079b056438d412d84f604b461e415d82be1c9a0a5c4a9029612940ae84a88783335c6298cbb07821f645da83cc95e729043f38af299df16d46304ced8f521f363e6838699d701046754c3595b630d2675c15319d314f40e04ce7925224941da4c599592304462c4ce585aa0f62267c075009a04da047c08f099d338666d8b5099bf02cc05781c899bb21b465b416182c2053c3934cdb924a30e25dacbb51cf129067cf85b71f4128e66df86cc83d7290451c845483d307a40f5811099b3164c2cc88d118262b2266bcd8b0ece363266ac0490551334643b8cc2999f1cec7a54ccd915a22bc1534ccb88ce0ec2663c429198d217e0cb885e8f9f1f3c342408181420da40404cc982a6122a663c03d064933163ed87de998718e44764b8387ba2e0c1ef4cc188ce0d9c1dc4cbf969a02242148b32997b0a040c98263017e176412e42e79976338c54782e686db0db465dccbf01863302632cda71b7231925e1c74d1d0924be4978bc2867b0cf433a4cb98ed21dac1534cb796aa27542df435d86ba143a1c1c197031e0e0a65ac5b501460f5c16c82cf05ae106465a88ec994702646514b4f806e2d3a4dec3f3131e26f265ac63b023932ce0218041119932c615482bf08e932b65a6812518ed2d9e2da8b6693ef27dc2338cad05512da616b85b516d132be1f480990f2932b630c82ee99570b644764ca98eda1c4a653c0a3176d1f8674d86551d1a3a3c4868e6d12061f84652c3871b9e3792651c3f90f2932861b282a4993f0d9c64c4c9d981a3cd25dbcbb707a9326e3018c98976f2edc1eb4acd959a2b0a64cc46715220f6c04c82a8988f1bbc6234c9782a6129264ac3af00e20eda649c16d0299159e42a856715ce26ec4e586811ded0e1e42a83868d0b215434243bf90aa0efa419c85510650ba642a82e8878321541e047d590aa1f521e6c855079932462c984ac991f321415281530089323616b850e936b2d345b289b4991332245aa4c8b96aa11dc644cadd0c1d2b365f78acc990f2d54154846705760ed2642c2a502a63202641c5b501360f624dec9bd0551320630c848a98ff11dc349877116a1298e2a58a6298fb0f6c1ec844d05b223c2053c0a7011e071a63dc2d70d8602a42614c798b2217b25f5c0a317d531de5a6803b110d31d635c87a2975324c45d44c738a5a146a638c16f099d01ae1ef806b07a931be2d485b7159511ae492846a98db2c844988ac298d7010459a4ae39d7a3b5c4278c1910ae21e42868ae30abe1f8c3418f5b1e961cec6158ee911221b547644a259ba61b343728a248c931ddc58e8afb159118ae22786490c56256a634cadb16a1307e31b8c1e943b28745ea8a1898cf20c43b982a70d721efa486ce8d121a3a3a632cdd11b361ea2272c535121d131627284c4969722bc31c88e6930327545a540cb8ebe20c45d18bd701950d3e25b8f42820b3a347478105069d17064c08b930b812f865f0877d0d191cf631b873d0e61138e590818303021a2c33c44c589c61312553caa70a96313e05484cc989b02bc25646d98eee313234fc18303461b6434f86b9189d318e590814698c305bc5ee459f93d2167a62fc26f101d317640a882d101d184e74686131d1d2df62178b7c98b71af434a4c59904a2b0a62bc5990b262b2a62ac0a308860f5242acdf304de37c217fc85505fe2e6c6b542ff85fe360a5cdcd751aee2e6c6b14c539d4a3a8c494c36b12522d52628cb5115b61c6a627c897131115b62cc856d1595236620e88d8882b1054210841716c1313641886eb100d0ff65a682a5018e0ff2455c8ab0c4d26be40789af10212a0e0cb8a8283cb2d3421480410d8d06665e0819883c307940f08b609897177c0cf825c87f72d4456e876507f500be221802e989335443678d7f1b02079c6b18686988f09441554c4590c20b8c3ac4c4395fe1d9435b89750f792e867728ee70daa3b243ed482586d624945aa41ef924a20920f5c1eb03de119a412cad910a51ffe41287ff1b8a371c6de8ba11b6130c61b583630e1524164ea8925139d214e5628bf31599011e25481c70382011c30c4851920a2d422d8c8510b61195e32b85b0878f195c4294387870e0f1a1a2c3451b05215617f8d848b6316c442a4bf58b623cea1e7c5671dc23bda1e4c3c913760f3c73b4b41879239ca3a6c3c91ce1159e2b38b4087e33bec1f847498b362d54303874d0e921b22137c26f16992f865fa8be08ef700843bd40ff969a04945e080fe8d5f06a435742d18e1a0a9416848db91b62d425bfc925186123762cc88dc96631db43cb4113829e2dfa012c113004a042c4434a83817a2a0a54dca9b0a3d24f64518b30926b16dc49e4895926a225246bc9fb11ad227617e889c91730b5445c46b58b561ad20ccc00d03310626029818885670be41594bd992722f6236ec6290db92cbe1b282b70c9929ce5978b54819303245394c418ec61974335869292471da434e86e10d29231649188c48d9f1fcc367483d907a2d3261fc5e3159130f604b811a98772bf45664b89823a2e2408b4c3995ba2b2261bcb01159130d63b68ac498671cac1524c319642058a617c86d15d22552616c445113d30ae77c83f09853) (ReplayFast.packedGroup 6 0x4446a78cdc9b6b275427d856f094a055c0a984a70afe15dc2eb85090a0e2c94259872b0662030c45284f11a722d4c6a180330549170e08080fb110e11dc2e14db38d121a344888c749b5f27a44c04dad813e04726d1cb650879348668d8d208b1b2d341d283ab0b1a36865ac8b32918b23143464d9f9dae3ba26c0c04f0c3130ce0c48c329aff1a346cc4d6f81462de210fc21f023d07ee6ba81fb1aed2dbe3478b6e9acb1a246cc4d3f8246049c0928d7e97a7275465b8bd30e7d31161358976974334fc6ba47479aea1d1c6bb484797ea3d2c2988f5b10d62e820ccc013002a0662419c8a9035a311234fc1ad0ef21a7a0d3c011001e069a1e4c83307910ba617483c8907720cc41d450d85d220ea1e1c50d07850eee28683ba8c7f18fc4234d1b8c7e3b0a67cc63f1d810d161a28cf885ff0bfc67c43bf9bd60efa679cd8119e531f65bb8c7c932b26545aa4cbd9ade2d5248ecd1b16a9224e48e88929843081c65e4bcf979e2d323bdc01f0ef50d260d481ad06911abe0ca86ae861b22c4186482784de209a2e3c5c71ac927f64fe8c2091730d9445c433982b20ce2520ca411499344e01d812503c6013c03940d9822a03646894d9993aa2c2a0a5c12702522d640a589cb09da129a6cbcb591659022e092808a8c6718cc31344f389e63d4a68fcc191dd2347a6cacddb070d364e418875f100d36466e787cc9b1f081c14085da9b1b16642534d8b96b2221a6c4c5dd0da112d602384a916d612d4123814c9847098c20e8467074200ec0928c229497292c1f84d87995a119a246c04b05511216242848d1a2f071c5ba81c4989331246794cfb9d3233ea623cd171529263e25984b10f22000c6238867131e25526c2c41916f133d64bb8cf49b07113406f4d7f825235fa675c263031a33aa6bfc9cb08e935f63728dce9a13107c192403596a20a5401a82511a1135ee052879486770b6419d413785b204dc1ef4a2793c2289c3034cf784c6061c2fb8a3a899f133c67b84189af30d0c1924cf7859e1e4267ac9cb094d04ce67b813319e935ce2248d429ae305340a984b5095135be433898f196d2e2e1b381e507421e42253c4ad1716129a4e8c9d113ca27320fcc1f9055135a60518d150c7635a24cac663132a29ca6b6c5990b26183a6b4c3d516e20b64169844f11d9359629d858f1ac9359e141825c9acb108413685ec8297049c094814b0831358604287209abf028c1448b849abb018407c4d5b97ea3d2a12fc25f04b9356616c8b5298431d846104d5785b22eda0a5c15702952dbe5b78cfa9aab3a0469e424f8186093c4034d35888634d26a9cedd1dbe353e1f78d4d87ee2d82560ce790d962b02674c04119d112c625984b109ae2d4a6a5cde9077d26f61fc89bc9a93230c1524b3b8b520a942028b3a826f01ac02d81369a8f35fc6794d45831a324a6a1c3811a69350604c83f907ad34fe33f8d769a7b3a5c67d466b80822f1a32dc66b0cb534ee4ea868d066134e622684090c09231e0218041118d1d8e3b182ec9a6f3b7476f8cfd07ee0fbc0fc4d35813e0f52279c4f31ea92c6e069872092f33b2458d81411d36212431f8c191d82215c76a89789a6717746d346ff8bba1ea2165c4670595157e2af8f570cfa1bfa698c6ff0abd34be7378e80937b26544de4d2d8f521f3a695ced11a533a5c67d8ebc9a4f125c5674d259aea35dc0fb82c90e8d2b0674087a492f32b044bc462f9da23052165c3df07b60b2c31743879bca0e1a691c5dd1b4e36e25a9c3df00d62d4a690ced5109e224460c8d1f9856215c39d8f4b1eb62e863418af28e13028c38446859aa23b945d08a3d19ae1f640fb87d1078b0f1434244f58f621f3a279c4f309ea0aa268ec8310e71346e4368ad9045134661bf88c29a2f0b645ad4a419d7e3b445d08a411dc9308635e8c20913b02645bc463580a602f444e44598c6a11622b8c571080a01ec25241798afa05e45c24d1581462e12689c837100d05e60bc8b5881df11344f4811b0832133c07783d69a2310645bd48ab8c6622aa507c7c7141d343e3e887d8850f0a4c14385be9a1b25ec5394d0b906a1c72684c8db05550f4e1e9867b1d921b543ef4d0786f2107c1484d058d721a521e6c4ad095216641e64d038bca1d5a680cb59039d33fe6b18b450ee1224e432889299fb28f41548cd79dba0fcc76f47718bba2adc340474f8bea273a0a0cedd1dbe28f40a086068e8f1d1c3a782aa847f094c11f40358ede1dc459b4033806a00ca65dcb51129a1ca414a84a5095a328c0ac86190efe000c4ba4c538faa1f62575c15316692b9e76e83ef1dbd2b8e0ac81c69483166c75949018f8e1f144c3890105551936202864c8fc71f8c2af49cb8b16163c5b049bb90f6143a02cc63b00b121565208ae28d03335c65d8aea8acf314c66b8cbb0acd0f4e6298cbb19ae21541e989bb13962b9c3408ef295ef290457b47a598a629043d2432b9976335c19549d79482275a4bcca4112f11f6662987d88697335c65d88550695211e62988468ad3314c2b440c599760312328cc531976335c42a86508fab32ec66b87d48f6332ec66b87b0877b32ec66b83bc8cf7314c66b8cbb10aa19ea5a2ccbb16890f1665d8cd707892d0e65d8cd716850bae65d82ea8bbb335c2ee436199ae32ec1b047fb99ae1fea005ccd7001636646d7450d9482)))) (q (q (q (ReplayFast.packedGroup 6 0x110c148886f12860e7c530417993aa0de457485ab0a9214fc4368bd3129a252423b84f9036e0b4c1bc80c10886028c43780f507ee26f420c8b3f166609ac200841480bb170c4ea8b4d02120f4c5a885ab0a9214fc4c0844d014601741b3838d176e21bc16a839f07d616241048bc1077209b42998c7880bb04241e989d5169a2604051844d16a2253423b805d032e063c34d405d93aa01740618b21066101762a58109169a27544c08b51129a153c57483d308ee028c2d5844d10da2f4c2f9890b02f20b4c20c857d1666046c31d8837047a244400086b100520c74186830f00ba01643af82350d4d1ac62e18a6c89f3152c452854f089e13e46a6469b880a2cec23dc20b0f3d08d61378b3e82f3152c0848b4d0b862754452898116a225342a7853f0a922ba41e980a30b5611344368bd30be625242278cb309f20e0434d84fd1b4609ac1368d4f07ae32d416c84b311da18ec0bc82350ae611ea34dc5171baa378a27cc44f089a22944378b67197a0b6415584218c6e23b21e9c54b0a9e27a4452886d13aa2d4457489531bd622944368b21112a35944888d7f0efa2804358869a8213153c4368b5115d220c43af854b12f616a41e98379114a152429f8b4d13aa170c0608443021210745488a870a1613f46ee83b9128a0fac5c08795014a10845a8875f15d221b437887c7131609bc40d88150f7626d427c88c688432144659850f136626c445b89b482130f4c2a7886d16a22ba4418875f0a9625ec22185a906f222942a4853f169a170c5e989490212065c5c9818f0a16243c68c8291054a108404f8d3507b60b641fb8a9516b2163631d8dac821327545a8894d08ee2ba44a4886d17a60f4c2a788310ebe152c4bd8443169a03041bc88a50b8616344ea8b51129a11dc574886d17a60f4c2a788310ebe152c4bd8443169a03042d48379114a170c1318b3f1bce29bc184830b08020d1c363825d1966042447d8ae68b1b29b42008b33024a16345c5844e8b1b03045a88ae9196604fc4708d4d04de26cc6e344f994ea13e21dccae910da255423b858d16660ee41f38b589bbb09b463c4b8b8d662e2a6e3c9b1101935362a58a630a1e18dc14382aa971723ec32389bd1af61efa573c9bd07b525ee45289d513d225ec262c6b30f8a371a1e9cb510a9e13141e984c1097a235c2ab89811b5e1134194890b0f2602945db4a278932143a262c8a5032e063c28589811b5e11342d48d19054a350c16c8dec87a7152c45286cb1cf2152429f8b510dca36c46a8831305fe366c6d48dbd1ba6002c4108b4d1ac635ac2e189811b5e3d8c2268ce30b520bac3438cf31b4a27c41df83c9108a0f4c4c088a513aa21b42978535119e234c6f643d38a2e0f4c1b38a91195e07dc2ee87a90f9a2d047428e9b0c7e1314135826d02222e046f644c58a9636bc2cd8ec910921b2c74d8d9b1aa2260467182eb0d0e11341b38caf0b522a440fb85dd0f5222945478f631e8639e47788b510dca13146d783670b52260422688a516a2275443680bf195a32646f68b6511a632ca262cddb0f9e39bc7408d3d1a363b547748c2b0cae334c3ea87d9148230345fa8f4b10d6289c6f687df05b219445c58e6487a71b2c3728d5106260bfc6d48dbd1ba6002c41083bf079221144c08a8f19c636bc764844d1e8622947788ae913aa21b47598bd3129a25242b4832b08ee13143d487cd16823a1474d8cf91daa213c1e98e65063e09ac13682631bb61f3c7378e811a7a2244615865710ae377476e8ae71a9937767598e811a7a3af47688cd315d225247a18ef10dca358c4ea8ee5181a37b45fa82871e961d1c51387d50fbe1f643ed43d399a62ba44a489d5129a3acc4c08a8f19c636bc7648f43114a1b2c77886e51ac621b47368e811a7a3af44488ed11856195c1e98ddb017e2c846f6828711a61d1c6598ddc863f0c7c18e86c69bdb2c843578db3160525ee6f5895392f6254a6f5c44f1bd621d21e9cd631aa21a0434287a9181a1f3c5fa87d11e961f6443583d3144d37ae31b89e2931324444c44de992220a9c0ac86949bcf2ccc2008a6c97ab2f543df4de58c6e0e12149c2930555378e29788ce898b3d4c7aa84b31a821312437c5ad10dd37863af89750279377e3688d7c91c31a9c470826f08ee1b1a30fc04104de187c5b284ce8653244419482a69bbb2a3c6a883c50d0a1f4460687d917ea1f6c7a5886b1b820f4c3ef8ddb19ae098c6d14dd984de098c408489393d2138c2f8889711260a9a194c63910620ca26d6c0bb1b59375e5b282a89bab14d428b861d032e10146a44dd18ebe25d43ce469b8d361a521c6c38d07320f6a6e6c3bb0795372e5908db31b2520463af88311021372613588869b8f1efc5ea85869acf27c41c347438e861d145b1459184c6061c6b3458d8b2216326e2c2eb0d0d370e7428d2d9d3633e2513cf371e8e3d7434185250776289c1e543ef96a2366c3728d2c83f30fe41f781f89b833cdc7a38f5d0d0614941e18355144f34c433e85311ead0f4e3ed83d3144e1f7a6ddc36702220f6a6dbc2d9152936d61358b651a6e070a462c5571189170e6da857f0aee17643bb85d70b8a14242838173164a2b6429f8bbd169a275419880c30d12225c5d48acf118621b445289811a722d446d986af10fe0b64469893500d6001c6a18cb3054a29fc08385c304d6) (ReplayFast.packedGroup 6 0xbb461780a507d61e52149c09710da2b742a588310a9e0f2c1498add10061ba4429890b112d0a4e65b8b21114a242c4a481ef1662225c6d986390c4e08f4149897a87971ddc590890b03de2ef444b43c385f614d430e841f0a2e1be446188a086ab0bec2724251962e206c407423b96422cc46e5422f87860d520e2c099023906ee2298c628297025c2a64147861210441a38c4a8287055c25480b30389047e10582091859025e04b85c3028614b46d7840b0706145a04bc5c300ba050c5a68b510eda36bc2a788a50a5a2d440a3814b0182152429f8d3f036e27a456e89d50376243c28b80970c76245c11e82d90e56217c105879f010a2c8423b84510fd2366204bc0c10b8e14b469f8b510afa0ffc21c8b3319ea11dc135827b04a203ec08f8b950356025c52e41bb96a22b740db8daf114a16ac4ea8401080e250c599857d1642183423b863b1b32114411d87e90fd611ca0a5c54b13d236bc45285ab0a5a2d4456e854f0d6237ac2c98c910c1a0b2423a84b3169a082c10489430e560304152885f0065051e5a8875f1a1a20c42a7854b114a27a46f58b0112a1050e5a88add00ba052c0a385c302862d340dd41438296051c02e85c3028506ee1bc8981089a028c1bf838110be092c20285490a7e14b42a7822f1a7e046c2be834f106e18ec487823c828714b45a8876d169a0b4c0dd85ad0a9e152c29f8549114a050c2a588a50a9214fc2968b510eda06ec2d6854f088631540608d3f096635a42be84a7095220dc13d863b0b1615d40ac8153047e105447086a68287260422680a31a7e21bc5b380f509660b5425384a90b1e05640a98bc11ad215f441b827b0c7608fc4e583f50c8a050c5ca82a882972d4456e814a8777113c210414b828e01742968b510b8614fc2a4814b06f20dfc1c0898110be11341258405077634fc5a643bb869e145a0a5c9d50776110c5b3814b12890eee4c0844d10de052c5b3434f805200ac2be424b8412324a0a5c4b31922265427c414796a22b7445285490a7e01742968b510ebe20c44ea854f029626042268147169a34fc117834f036e06fc3e286b30f7e029408e863b047a092c6f087eb0fda27121a7c05d1e62052c778854b0d9639e42968b510dca354418982ff1b3636a46d88dbd1ba6002c3ff8d631ad6338c175868719e636944f883bf079221140a383671d6615a476486010282212460c837f0702217c2a4853f0b862a3c69f822f07be11dc1958b330f521f345a08e851d3633e476a8ee918561cec28b853110b2152c3658e791e620c747b18e651cda3a0469e8ebd1da23b946068f351e9a296434185730a4a129c1dd834f1e8e157c1e543df828e0d9c4ea860f10c2052c5a8829507be0fce5908d3a87bf1d7c41886e70d7211cc5078a30845f0dfc1c0885f0a5a02f45e085711ae1051e2a5814b130211342d485490a7e01742968b510ebe20c44ea8b4d1a7e051c0db81bf0f8a1acc3df80a507aa12cc16a84a7192212a42c7815902a61dfc6f08bc108ee09bc599811d06a6040459f8143006e10c421a8058828f0174296854b16a2052c4c0844d114a16a42a4853f0a9e170c69f83f30a96052c4c08a8f00ba14b430081410d9639e45a886e51aa20c4c17f8d9b1b5236c46de8dd300161ffc6b18d6b19c60bac3438cf31b4a27c41df83c9108a113477888a50b523b244ea8f310a1608bc23b866106561ea43e68b411d0a3a6c31f88491832051c7598c9119322c8425989c507be0e645e741479ec6017429685490a9614fc69f860102823bc445286cb1cf214c476489d51e62170c67c8ed51dd230ac39d8859028e030c59089c4828f2ccc18e8e651cda3a0469e8ebd1da23b946068f351e9a29643418b210a4a27141dd868b079634c433e8f571e8e3d0c229814687e7230c48783f30cc6113c2f98dad1a8618ec65545f390be145a1f9c54b1302113445285a900ba14b43008b510ebe20c44ea854f045e0fcc0c9818f193226bc5e08416886b017c21a441784de32b2117c54b1302113445285a900ba14b43008b510ebe27542a7822f1922326459084b3131e27141ef8399173d052e5a685490a7e01742968b510ebe20c42a785c30b8e105c3e286b30f7e0294060814b0886047431d823d0496243c3bf84011a69105e02e85c706f2152c45285a90a9214fc2968b510ebe20c44ea854f0b86052c20b8379114a27542858401080e104469a85a900ba14b4300854b16a21d7c2a7822f192232645ca898e882f030414884431186243c543841719ea09ac1f984770cc604042f98037136626c448a8807068e09e42ed43f38a5a18045a8822f052a29cc0cb818f19460a941f9809f132a1e5269ac477166508be300829514e6328c1f9822f0dde1dfc1378159008d0fce22782ab000618dc15488ed07e62e02686c8310ebe1312358c6c7089e1ac2684c8b10a2d28d667e8d37146925161bc8944971714d45c54cb58dca1f3263cc3bf07912e2e0208d0895cf0b644418c5492f71abc4888a9492ab0b644ae83de928b110c43748e188ee1902378c9bd0f291b1e3318d0c8d63278c4ea8de483ab08a40ea85be8d4f0c2458d88988be7113c6a641f987e607e22c8c4991965017602e854c87a7261c32243b99dca0fc2187c0bf0b2105e65a08e8482133b9c1f8405d82122d342e18b5107a601740bc841d06f2)) (q (ReplayFast.packedGroup 6 0x2c5c56a871e858b0e8c0a482c70589189e48d895283431d545b1419d8342067230fc83712fd18762d48c7a89f7015c14484fa8b1b20ac407457182521172219cf630d0505960b28bc488631edc5f887b8858f10c416384328abf16a455a4509903232e440444fd93aa17ac69c408b9782022a27dc4491a2906760ce82a489f3366c6d28ddf16a113d6501893c89e72b246098ac4896b048c61e445181820a24051844316e110e673c884510823a34747890d1d0a240c3a687d7086b373c1df44219222364a20fc74d1b850fbe7428ec907dd10560218946808f011c2a644139642336a173cb4d19a60b9a206cf4b10d63702204c01b0032007451d44039d3618fa1ffc7cf0dca2d421f8cb510f621b943e743ef9cca1b2c7368e9b0c7e2b021e5cc0509e50d764dc89b7100d011e492804685cb39e43658d0e83ff23fc48041ef969a20c41378dd917ae203a0b9c2fb1a0d041608282c90c2504f61c381379b4a27c204bc9eb160e20e438e4047808e052c590877716020f0a023cb4d012e07fc27d80470bc20f2c2a581ef0a6218043bb8bbb159216dc7a185df1bb63cc47b185071f1a102420688a519c62a3c09e89b319a60cac73c86cb1aa20c4c6b18d6b05d61a1c6798db105fe36ac6de8a2500161ffc6a583c9108a31941c38b411d0a3a6c31f8ec916a2366c11d86e51cde3a0469e8d1b1daa213444883c710ae21e411787e30d063d6c7a5873b07e229043ec87d10faa39946ba89e1171604dc1ae413d83fe011c2e581ef09f6025c2f083cb0c0205cc2848777106222dc51a85df0e26152c73c86cb1aa20c4c6b18d6b0a0e338c175868719e636c417f8dab1b7a289400587ff1bb6352c1e48845151e104c20684030a622eec56485b71e863cc47b18f8d1d922d446cd8da5065627c411d83871cde2d0474086551a7a18fc68d88491daa3ba41e3885710f208bc3f186831eb63d2c39d83f114821f643e88e650c3e2e2a023c1ff012e07bc5dd87771f1a3b246a883131ac635ac6d882ff00162c8c1e58ac91e86334c67182e7151e0cac6798da718ca36ac6df86cd077e1ffc1e489d50a960cc40618e790a623bc47988f6313021b2c2268845008e376c1c38b411d0a3a6c31f8d211a7a3a0411d8e6e808f13ec30088310a12092412188010fe22dac023815916a204f431e87a708ee11cc59f8637055200146f041ef812e07fc27d85090eee2b640f785e1159216dc42989ff1402177c4188403081a104c4ea82e50d1a244445b865b114a21b456c8b51121619845488851196626d20f7cb2303dd0f7e50089ff0d190f2e3bb8aff07872eec56443558612145a11dcdb107dd07fe04b87770a963e340ff823b169907fe59081ff164207be0f78a0113fe34ea0ffcbbb10a62b2460985b71e8614b430085311e6235441898d631ad6334c1b6868719e636c417f8dab1b7a289400587ff169a3bc47b18e791d921b2c4c089d5089a0cc467180c3151e2d0c63283bf079221141aa8eb316a2366c37287a90f9a2d047428e9b0c7e1e947408e6d1cde39941e287cf008235d46bb8ddb03fe098c1ca8c9a86ab2d3454786cb1e8614b46698f631cf23b246b18d5106aa39941e18ddb04c631ac58787f102b20c7c23b863c878739e41898d631ad60db43438cf31b620bfc6d58dbd144a002c3ff8b4318ca0efc1e488450ad23b241c38b411d0a1e944bc8e810fa6278427a8e6e86ab35441898d6b06da1a1c6798db105fe36ac6de8a2500161ffc5a18c65077e0f2442285691e861d347428e9b0f4a33e47408ed51cda213460c89d70e7630ac7748a3d19ae05040fb87d30f621f3211dc23b16a10b963bb8831164207bc5de8a0113fe2fda149c2d3089d08ee04b87770a9608ec798852d05260d8c6cd82e504c629bc05f8b2119b6101c2db8cad19350b961b1841d1ec60f0c73282e505210a4e1aa823b0a5a180404b8add0eee20c42a5854f079629bc0c988b11642336c20584070b6e0a4c44c809f0f2a24d407a8995152a10642c643cb86aa025c56e86490eee20c42a5854f04a2275459088a519b6214c5de880f100e2bfc578881513661a2424c88eb11e218dc143827312ea0cec633888b141a19dc3394355847614b43008f31012e3d8c2a586eb06aa243c73283cb06c6366c17284070526226461183c0879714b437586e70dd2180404b8add0eee0f2c13180bf10062b242db89d508161004203829311320ac404f8b3701ea11dc60b43cb9d660d54732854b1e6236c46a8831305fe002c3728821012e2b7436587771cf23e347648d631ad6376c28688450ad22c8466d88531466334c67182e7151e33cc1958dab1b4e31946de86cd077e0e1c3a68e6d1d02195469e8cf91d7a3b54768884d11220f1c4eb873b07e2366c34243c1813e1e52172c6cb1cf236c46a8831305fe002c37288211b5236f46e9883b108a0d8c2cd8add0eee3e347648d631ad6376c1b68d4b0d0e1d346798e851b4a3a6c4f8863f070e21247368e811a7a346c76a8891078e2c8466d840710a628cc2db8cd319c6275c5488a8f195e1cec0fb83f107822902149c0bf04c6054c25a423b812e1ddc149841d06c60f7c11d8263032602fc59088a519b62cc42db8db3152222cc1e584fd0c720b9402189b48477025c149823b07bf1ba41e5c3630eee110c4ea8b2103de2cc444b8db30cc2) (ReplayFast.packedGroup 6 0x1db41f283e707c630e40e481a9011e03cc20c81f502ab055c0e5408f839e20dc44681550352050c0fa889711be345c16c80af011d05562338b9d00e60554253889711ae1e7c46f41898afe15bc0c48925187a29c211bc085166507265a6801708322f143448aea802f1db444381cf04de20dc00b41898afe15bc2bb8581046e30f419e8a71054a27540038d3900ed021e23b8087052a1dfc3f482ab04a60bda05ac5d7164a2d5449283310d1215fc15c8007199a1a342408d39194602d2075c5d70eda00442bf856f0aee160459288a509fa2d34008857f0ade1604075892516aa29c41f48ad881d7175c4528b4d002215fc2b78b25031203ac404864d063212045aa868d13b60ae45d583ae81d72d34008857f0ade160407589d513b62d5464a8ad881d7175c2ec8b4d164a22940c4818b002215fc2bb8581066234e4061889d0196001c152809f0e422de407a80e901d6106445a8157039113f65f084fd16aa2b744ea8daf13022c0c4e88d3913da030c11f885f0a5a146c2e145fb96aa175c5928bf1054a0ae469d423f96aa2d3404a809f0e420f6c07a847713ae26544c9894d094e14b42528159015e021c3bf8419055209bc40d88150fd204742fd8b630c762a3411f4bf18bae22945928b5516061a24061868b1b5e34e42bf8581035a218459b85bf08ee328c39080e089fb175c5f08b4d002215fc2b785770b0217142e88bf1035a06a461f8195035206b44528b4d032e02f453f8033189636bc43084fd00ee305c44b88df10fe308c1d08399020e2cca625c197169a29c41f383e31872149c29f851a987f08dc19e8c3d054a29c400384fd00ed2fc659285d7114a17645f08b4d0eda00442bf856f0aee160419e885f17e229c44ea8daf160634ec69c80c305721b9c1ed82a5006e29fc0f78107110d08de2bf856f0bae20244f4842d075e325411b4c3d8b020cf41f480e098732d3405e803716c22d646e44c37894e14b425280af08cd308e16c887b176d305e296847497e300442c085d9169a0cf442f876d0b8a174459283e907ce001c5e082a5006e00cc2338bc50d121c4c575826f0a4e362a5e2cb4d0eda24445e24be18bb22d343b680110afe15bc2c085c50ba22c94492893912762d54538891107d20f9c003833d1782217c15280370066119c5e2c831111a203c137888716ca149c5ac4bad8d8202a459184a6975702141524ad9800e22824c4cb4d00762f3c23b88c3970e1db44c48cf0867b027c0cc4335866a0cf433948a1978206246b082a48c9b175c4f4893116aa00442bf856f164a06b445089db169a0ebc64a8189046f0214070c0070549004611b8d1900222c942ec85d10b8a15dc2b7857f01c22d4411b8b5501ca140428385131186130c36084cd015200042338b9d169a00ec5c38ca90d16030c3448cad164609ac32648c394e22d32326cc290221005e654880f0d122442008cb250bae15dc2b7857f16a208dc00888c31162039435f8baf002e11344f483d4802f2a4c00085f1122219342298016918715fc11b88c293131db45c3871b0cce2e32326c68b0c4a07344e388bb11d5005e3b6800116462b644c44011802e00443264b0795b62c1a5b6c76d054e114c5d5878f15a908de07082b716a908c63bd8231046e2d82591c76d054e225c3508988960f24c45d6482b902a20ac4064aeb8eda1c4c5e4826f16c92b0626386c1131103862bf8ac101c22bac2bb85d90bae2c9400089d5124a2f84583879105860e745a88c890d121a3434588a51a720f5405280a30dce20c4633878512fd2c1e4928af393aa0cc2575c5d710112b062eb8925000215fc2b785d9164a2d444ea8809114a34ec1988d3915d62b0468c8501169a00ec00e801b018627545a8876d15ba249437381ef087a32b465d4aeb8346060c3b68001140a155c56a8ad982b2186a56ac6bb13112b062bf85771a320b5428384c3099a02a45a94a5d914a241252cc26f03c92946215853a946b14b45754a33914a18aa518c5d9161d28965a6842900d9019e038806707b51d863b08d04941f36946df8a2480ef007c00c809908ce0f6a037c07700de0ec24f8c36505aa1e4205cc3e90132048c05c49eb8bb230fa1b0c36d0fe635ac6a38da706c235f45a849df85aa33ba493c2d516cd1dae7ad86838d06249a349c76b0d25275e23b808514e50ffe1de83fe87df39e45a083ee936f0ef465a49b189f20efa44ec123113926be0ac86f4931f338c5478b4492f7153428e49799cca0b92493c7e715e61f8c5928dcc92172d54493890a8847108c5a6495390fa237a4a4c77716d9251e3bb8ac2927b247c5b28cd492472bf4636490d904a0f94538490388ce29c2480c3db089a239a29dc53b14a123fe5a88adb0efd238647c8a8d11d9068635281a091430cc44e688ad0d19211e7a18846859b186416684cc90a32b64428488b8a0a07b2435c8a51b31214644b8ac4909f139c420c4ed16b1207e62684a49013246c6d747ed88a6316a3ecc9d512362b741c246a38d4637423ebc50515891f562b488488fa7062c45a81dc8f732a0c15242c7903e0b1a3dbc6631ba11e963518de08f3f0b64266472b8d7a248a38fc76d164211aa38ec76d0df32b7427946b18eee30da342c16f17890b1e4ef82c68cef1db461c46559cda19547438cf9107e3b5431f884f1a3d18f60c58c72858f))) (q (q (ReplayFast.packedGroup 6 0xafc486401197820a9402981ce800f2d4429685d903122d3406180ed016a00a4161876d002215fc2b785770b022c9401589db1346267c4d280b716aa0cf45488007002216042ec8189169a03b405b8b55067a217c2bf8577152200ac4d1802905861db42b785c50ba22c94093841903f2044441881f5111a055c68b4007966611dc1cd8089170207e4003850f01c20aa4152826f16ea012c41880170eb227645558ab101d502de4ea802b83121a2406180ed00520b0c008857f0b0200ac4928add03aa32242df84770e4208fc008857f0bae062406185810056249401482c303aa322423b872110be2b742df8b4d0d121a2c2b785770b8a174401b823b07ee02dc2fe88c5112e094c5ac853f09ba132c26686c105b20d34591425382622d340808b3304d6353c29f81f509ba15ac19082c4816f0fe40988b4d006e106405b82a9166600cc02582fd058a01ca11dc189169a00dc076857f018600ac4928029058607546448add0b7e02d42b785770f22039c0fc843d04de20c42bf85d90aee2e0449286890eda2c9440786e71222333443f8d3915620f6c4378ca3014a0aa445387bb00061c6438b87890476378211fc2a50572001c6668d39194508ee14c88ec83f31a2434585fd112e21fc6d941d5924a17640c48b4d0d12030c34580ed00520b0c3b680110afe15dc2c08b25067a2a441d483a3073a2ccc0918419000e180c1528897006e20c443f80f91222317a015c189169a1a2407680110afe16045aa833d005600442c085d90bae06245a680ed16aa0cf442f857f0aee2a442cd8eb519a60db43f982ff00162a3c671868901861a2c76480b51cf200a4161876d1bb63bc42e285d1164a00dc418888d1aa231243408dab1b4e1ffc6df86cd0292352c137826b079225fc6cd84f90dce244436883871ec606d45b98ccd16823d0c69c8e85107e15a442481f90c06225c43f875902220b640ea41f99cf23a14548859b1d92106464c803305fa0d3c732823b1cda1f841728b6f19f229043ed8ed5181a1f7c7748c2b0cae2fd4206402b80560a9461e82b90f2a2dcc6668d3883ab14fc26e84cc82932d345b28148831317643b685d7164a07542ec876d164a1c4c1378b4d179203b4008857f0aee16044ed89d516aa0cf4548885f114a062401b80bd136907561988939127624440e4c831100d06d6345868901fd0626015857f0ade15dc2c085d7164a0cf461e82a507b6001c2268089138e037c4ed83b28293106444340ff88a60a9c23e865e81ef022459940ed9062175c2ec80b509c627a4498802905861db42b78577164a36bc27888a50e1627644e98b5513b617c406180f7035a1b9c4bf826f102a2db40768adb00ce225c59186a115f22bbc24986c1093229d42878a2305b2190a07bc0c3114a2d344f482c30eda1a3443d892f112a143c5558ab10a5a0afc2fe8419166611dc0448cb1173e03aa076cb4d0ade14b415f85fd083220f407040eb8f02116454c855a816b02d45aa8b4d002215fc2bb858108920cf4057800f005630f41f082d681c31064008800705522f0463b40b58bae02d4498876d164a2b740708afd159e2814501868d01d61e4c4b6870a81d71db44988add15fa2b3c5018a050d1a2f9a070c0290a961b0c09a861d05ae2b7405a8931169a0b0c2bf85770b8a174422484db01c202641f0897d07d232da070c4490022001c15480af00a236b205acb4d002215fc2bb844905ae35cc03580b4816f0fdc0fc40b5800e02be38687b8815302444c140958a5a325a033cadb112e2b3a015c099013e0382014c5d90eda00442bf856f0aee16042eb85c50ba22c945a680eb11621404283851300562d544928add13a200a459285d701d622c42ec802b16aa144c2808b4d0eda00442bf856f0aee16042e285d10082025415c8007031202d44ed883100cd02565a6804111622d544928add088a2f0404a89db168e1204390809f08ee03b408d83db14e6230c05b83f7015207e204acb4d00822d5456e89250e4211dc04188c312122d3402084a70646056c0d781b501f6210449e402993aa36bc4c08b031a7227b4061868901ee025434480c30d162d544ea8add124a22c45a6876d004e00a40578cdd118a225c56780ff0d121a2c44b8b5510da275456e8925014a028c4188db3074e20cc0ea82d914ea29ec4c3893e81ff0f6c08e8a11126a0fdc5ac883309ba2eb424140958bf62fc404a8721013e08fc48880f516f222d40f780cb01d2070a057cb4d038a2d5456e876d094e12940578c1709aa136c65d8477087a03fc13581af12ee052403941c58246071207bcb5513aa2494009800f0bf5019e4498b4d024622240e480df116e113403380f683932d34091892501861a243468b33112e2194038887e8313054c19140a983ea353a047c76d1032199a015c0eb0a26141c28088b10bae17645a680110afe15bc2bb85c50ba22c940c482af004e00ac014808f01d600a401580270a2617645a6876d0afe15bc2e285d1164a249449c893b121a29c448883e7178a361c20c826f0c3e073a047c08f15ba27546d78b031a7201dc0e4825310c213d4344889711be21fc16c83a10732130c2668bcf01523302129c4a7094a326c61484d3151606bc61c8425131107266d780770d122d3400b8125182e231459186c11522326426584e10391023e5a68a71055e) (ReplayFast.packedGroup 6 0x250c4a28be5132a35a441b840d122a2444067851c81432d545218cd912320454079818f10be1bac1fe82b10142036420a4115969a054c0ab899107f903ce2558501038d033e330814b05863222043c087171e24e427a8b551162254c43e83491642102c468852d169a120464b8898810f0c0c54980351642101c20584111162021c49d89ad12222e3c1ae8835105a028c06c848708ae2b9c47b88f90b6e16b456586a516a1021e5a68035164203cc2828713010e0ac444c816317d21bac2318b5108162c840f68ae704de205440d8b21060622c40d580a3164207b418184070802103c2058411116227a44f28165019e0b74470863b0afa045450881270516057c0a7872712861c7c5aa853b022106ae4e7850f13a623e40674163810e068c079883117ed04ae476863b01462842043cb2101e614140f680350e260c0c5498407081e102c20888b112220a9c40382b9105a2264051808701b2121c4708b5113ca206c24b816281e70c0c54980351642102c45886e90c722d443b6840d1952317440d81ed106a2b9c5a588e113ca033e3528d26806b104420389b3060600d4549840b16421a2c4dc868908a6021c243863b0afa2e940518115106e2d3418484011162033c27a834911be2d545a8876d03aa23441d7848101e6129c074885f19be2a5a067c411080e028c4d98303006a2a4c2058b210d1626e43448453010e121c31d8115051220dc458850f11f223dc20789110d1a141415c86bb03da203c44c873504b22d440b18251092d021e43e888b15cd00d65a888b10822101c4d98b4d006a1a243458897010e09cc181850f11f623f447a8271014626e44d4840f081614b406786eb0a3a245c31d857d022a0b6c0e28ba50b6a0aa430c83b702da059c25f821d0d4e27dc64540cf8eda20c4590880f16421db462e8303116226cc01a808704e6143c47d88f911ea23dc13881ad0d121a2c44b8b4d137226a41858309080e1004207840b082209bc5cf881b103214b411986890d16225c2968b9f16421db462e88fb11f223d447b85b5136626e44d481ab0d82020c30c812b098e0a8c1678aa3019e0aa4515829285471db430c84c709060b3c2a782a91a160b4c30186a514560aaa0d5c6890d16225c29687e9173e09bc3b68b4d137226a40d581230c3204ac15183228467226442f824b02a614740e08917118e18ec542857d038a2a2464785e716aa32242098bd30cc6124c14e8232876f0b3c26342db85a6180c2fe82ab0b3208a2119c9bd132d020e5a6812301062cca095c1590f1e1e342458b36810f1a243458035112e16d40518b4d136626e44d48b210606101c200840b082222c4488868d0a0a0ae4119823911322d4462e82a30646143c16c8c5507c231844ae83b704de2e7c3f4881905ee14b40d5812b02460b6c30c84c9098e142c23980a70c6e119c0438b550e8a1f621dbcb51014611c44078799106e00bc08d8115096a18ec531822086472c845a68b5118ba26e447b88f911f6021c238880f08f620d43528ac8810f2d345a889b3137226a4590826f173e1fa440c81ab024618641918b51169a11dc0428c8916aa0b0c2098add02961ad4515808686471e6423d82211592153c68586a4835714b45a6857d166603ec31d8477010602142398c890c321c0416181ab09510a8e5908b4d16a23174344868b112e16d405189b3137226a455189350a1e23dc47c88fb05462d442da80cf06450a8e515844f05a60a8c40d849301ea114420c808716650a8e0518b4d164211c44078799106e2f3c5998115096a18ec48b8220819f2e7c40d84930a5a326a01ac5b501462d344d989b913521a243458b210606101c200840f0816104445880350b6a102c06782d910f63152067c44701462d344d989b90d162c84203840108161044458834911be20cc5aa8a4316a21db446883b709020f9c1f1889902da033c31d89170906135c26540cf8afa04545d280cf0a4611d201ac9110d1a141415c889916a2058c49a850f11f600d41a68c351642141462e8b4d069a021438f87d70aa22b4c56b84990546203c137857f8a5a180c6c3403596421a2c2da8b5102c6028c5a68b5508d62b7423d89d708ee258401a8795173e26f20b1c16315862d54105860c8443186411084830aef0b3c0b3841881b318ec31c850501b100be051802e8a2b14545c9851e899313345c884c889972d3426a8419099609b4622456f809e1f4a2adc2bf094d144e3b68adb1595140659c8a6889fb11dc04486190799138e5a680410291134e1028714899731dc41e8618891f25dc24543b396aa1074042848116660ecc03a8b28891b048c41e448196aa107404283ae88ab2b2c3278599196110364058bed100d0fe61f483b287ef31b44988c110d61034604280d0855b0b5415643a98a6a19aa1d1cb210eda0a842844399964224c43588c1116290d36042847a86472fcc3d686448643147c59242e5889a110c4e342cd9a8e1c1c62442c5989e130a14cc53f0a922d6214ac2d911060f62129c76515fe115211fc1290876046a11dc2cd055107e63be844083eb0aa415e847483ab1db4446403d969a00f409280fa831303d42468a1082cb11344f483da81db2d4440c802a81d711dc38d40e1855218640b240b793d2123a05acee71819023e3b68bda80572ec45a84029811e2d4200bc92516aa)) (q (ReplayFast.packedGroup 6 0xd8c2218caf0e361ff440289b90e4e2d344dc868b0d12110c185830906c61c6c3fe8805112e250464c872101a2044c44c47278a5a326c33586c28e430d1c2a2471b81862d341318cac80670c2c01942a3912e2b6c1514705889e143a363c41d0aa11b0e301855a8ccf16642c986b0802f005c2e8c52d032625ea234c6470f7907c62a68a570bee038420c806f809e073a00bc017124a177c5a6824900de15340618a5703e2005c49285d900de20142fb85b704ef19dc5a841f18832073c02782a916d6053e2268980802f053c5a6868b0d120934124824300de14b42a687fd0fe2030c3fb880516aa2d44656860304ee2dcc4128931057203440f88021002e135415f85f714ee166424583cd0b6e17444d7833484ef01bc0a7852d0486030c3fe880506ea22c43018cad169a361c13b8b47113a32c4154838b0ccd09de2a880210bee19ac65841f196aa10641548011017207c423487cb0b6e16642b682770c8919ae2db85b88ccf16e41678a7c829f1a2c34485d90ffa201435a889716aa2d440a78c3483e3048c1f489f10021053e0f8806f0ffa030c400880504860924126868b12622dcc4128897169a03440a78c6918dd053e15c8b4d0a9a2a4433382b9029e1b043d18b508ccf228416a89f1058a361a0a7c54d029e0a94008805302461f4a30dc44b0e09150e296897a8913078c027812500761224039436b8a86154c5b0406f8cbe01bc5aa836706d62bfc2ec80c310022014344868b169a0c3c1318b510aea32b433383470cd62dcc153808f10fa0d2430d466b84c61ff44008c5b0e5605642968b4e8ccf2d34000846913fa1a3232fc36b15fe2dfc5a8436b940a280c34641df854a0532037cb510a5a1ff4344868b08a60dac5a6830f0fee2004402871f0a062d341318b55032624a423e8aff1596315c00b86bb00dd05560ef815488d32d541b282b708da11a4538461b986e29c2236c2b70c3501be5aa869508da05643c588c1169e291c3de820501720adc037436b8a5a1ff4344868b049a092412180c3100220145a684530a0624945aa8cad16a22d5423e819306d6077c35d865e86d7119c23e82b916aa0dac0688667002e29c420c866a8d6b2494428466b856e0042333c59904a5197e34a846d15c5193e396854f18e51936412836314ce2d52321c2d9191918f618185c08c4b0a04688461f8ff227d230ecafd18762fbc56145a38b460b42308c363150d073634586e90c4a2c84498868b161a22bc44189e91176073454988f28c03114c45285f08bf7270c4e680c313b615422f3c2d708920f822adc2a90c32156a2e8c6c102de1ed22c8c0470a390c6e311831b008d160629686028aa32d3420c80f70551151661a8b508a1711dc5e7450582ae077c68b450185ae22020afc2d702bd13d62a48976899718ec4a544bf800e18321a2c3451aea0bfc1898d51173235da24bc52f15090cce5a6804306650ece1d98b4c88f726dc5a8447183062b520a3c30b028d0d865a18360882b060c3f643db924a24321ddc1b707750ede5908b02875f27ec4a943758a9a18f21a6c91b10d50c8e2158ddc85db0bec5c542dd8d8e2d5216dccdd16a90b1e1048b3c85472b2c6058ac483f30dd41a640bb8dce07e2054c0bb015102e604480b8852709b4528425997aa1ef2127ca81058d08ce49584f484430c1454141ed964a093a0d5c01d003207da0b1c023003e07da0afc5b507ad053e07284c281f3010c07c412b8b6a17da08ac9a1133503662db85ad19b5033e16c887b16cd00d6208840f006a0c2c1848205019e1c541318b4c819f00d40c940a18222353c043cbd316a900d62038401081610444588b21006a021c050876712861c4c5a8826f102a206c6c98b4d1642104c49285b5120a275405181651b321ba4067839f073a32bc1f58cad182e21443308c2e819f1ba43738b21120a27b449289d5019e2b740d48861166e16fc09f89930b21033e48887b305d9028601a8b2101b22d44067826f060616d42058b21116200d40438905124a27540518165080e366462a82cf05b227b4208881510362b745a680a108ee18446448a730586264c29686010e9e1264546812a81432d34200840b08221a9c05040d999522d42067c26f0b6a102c59088b1006a021c4828925014605946cc8c55059e100420883a10d4e2d34050c0fd02261062043c0351642021c5e48b50810f2d440438b55006a2c8418583090802102c2088ca9169a09bc52180a10a16063c42f83fd0b46021401d822101f902865908035195209bc2078b55169a2944200840b1486206c40a876d0a5a021c2da8303080e22c428e853f0a92028456d80cf0496054c0b681c71672186426382d9059e0aa40f9811101460f6c0b28931139e143c56489d30a89033e2078b55169a2944200840b08222264042855101fa0f9c14c40a1969a14b45aa830b0612180c050815316723202050c89907fa021401d8b26810f00d4590830306160c242038401081610445498087140628145c7871304de02844988925127626b423e8b55122218945a58b4d00860b641fe852d17062d440c78aeb1b0d028601a8b21010e280c5c7871304de27e4502830b0612101c200840b082222c45a88bc9169a14b40508087006a2c8445884110816103c203830314062e3c5a88bc90a5a2d346098a9313aa36642098add0b5a) (ReplayFast.packedGroup 6 0x119424c413b8222119c135813b18ed1ebe07d806d127903ae5ca80eb16651e7e39887af0e651e6634683188f1b36f46e9478b9cf21e263658d548efb2edc5aa47759aea35dc3a5875116c51176412836718b110de40a8b62816310dc22e40ad815a02c40e34771855625d433787c08c8b2d443b686448ed7271c60489c48adb16dc2b64727940621f41a447218b26141a0a8c15116ad1876229861c89c302fc5a6415d82a2057226ecc2b181a195c42344db89b613742708b5887f32d5404483f88dc70aa445a803b178d099e5fc88c884bb0a0c0cf80bf04ce09721d1c93912761b8c1d1471b800e25ea366cb550b320b045a446b19e9621643b5469f8a56146a34cc53f09a2132232acb4d0032007401d893d18ed193e30186c30c2b00842a845458182030c4e1451986ce119c1f045078b52162227ec8310ee912a61718d3a87ef1ef410a87b487bf064c36f43bf85f60efa1ecc16b09050efe295851e876327e461a43ad81e203a45a443a5868e162209bcb511b3604da1cac2670bd90e4e35c883112ea09621c4c15309510d965a68123197d0c4616783e507b10c365aa841d164d0c161408d14822714bc36b410d841a053202cc2bf09aa0f32012c02500b22c0438d87fd0186201449883f7169a1ac42cc85810ab600842a880a9883a276c278405f912e30d202cc05918422d3202cc68b0d12016402f80250ffa200405482a710f6218c49740e392a2113a054cc2516a101662ec871b0186064c2c0852d0b261b0c0108b4d04c60a4c02c8adf06020c141a3855104ba1094142827913e6123c6488153071202a405740598bb2009400b87fd0fee20040c9805880bf2d34610805f014317644a7405f8bb2009400b87fd0fee20040c983df00b31b7c50e85930e3614b436182c90326176436f8025004f27a44528dea804b016401280011b662d42012c05f004e2d34131871b0186064c0128467014229fc01b8b5d110d028638d802500be01645a6868b01860c345488c990aa2113421685070759009602c811300be01640138b4d04c61a2c34480c3100a064c53f8037004a221c0938129021a041c3ca83e7014216dc2d485af0c2a225c5b289470d3e11f2050c193176e0b6405085d50c2a2d945ec80e282271a2c3448805112e141c15282b902262dcc390430d8d161a2440285b70b52225c28383ad128d038e34f82a68143064c07185490141038e0c985190c361852050c6150a2d017e02c868b0d1220144948367112e151202cc027169a098c38d87fd0fe2030c29688b90c06017c1b4839509fa0e4c1c586c3192e048c02c82a480bf009c5a6805f0bbe2afa02fc0c3004e22e42968603169a017c00b8d63068a334c1b687f31ad6263c6798dab19c62a3c3b88da71b7e1b3400587ff0d161a24131871b0ffa1fc43fb8801100a064c77880e30492093406880a100420afc5488c850d8613f432a83a5157902865a6852d0c0622e420c8887039e00dc31d80a103bd038e0138a6e81431b04327405f969a098c2ec85a90e56183420c834700b300dc44340278e36030c402868b169a098c29680a10c06119c02c85d90b520d9c395860d13e21544107802680b3028429680171ac60d1467182eb0fe635ac1668dab0e4e334c5a68a8f131e1dc46d38dbf0d9a098c345868900161ffc458871b0ffa1fc4061880501c6028429680171ac60d1467182eb0fe635ac1668dab0e4e334c5a68a8f131e1dc46d38dbf0d9a098c34586891de2002c3ff88b10e361ff43f880c3100a09247b183b100b213f41b2892906d2017c186838b06210d963938b4d04c602843fe87f10a5a1c6c06180170492201467182eb1ac61fcc6b582cd068a002c6d587ff1de21a243458cd3151e263c3b88da71b7e1b341268f63076201645a886031162064c0688365169a16d46498a91054a10643be4365877e249433b85b713aa34e464d40e385261e2407183650d311e263018d63068a338c17587f31ad60b346d58cd3169a2a3c4c787711b4e36fc366826300161ffc45887890c062d3413188b106d20e5402f836912522d3427e8393084a0e2c25389f306191e2634c8ba7057e01643618551004e091c04c89828d333bc45a88699124a104c4ea89cd0b6e113464d4699969a13f45a8860308ce29c41da85990caa326c5488791089a2d1c154864308fa0b2405c844f0f961a64322465596a216d47b183be804f2d3445884190552221c6578027168e0eb615282b908f90e5615f83890aa10e4e5a68311957a2ccc0918c84861b180c23386c3075a2d1c5b5405f872a0e4c0138c97054901663018b4d174e0afc16086c30832026444381cf16f6009c02c830d00be0c421dfceb51f1a180c23385311e622d342cd8ec909fa29c40f28d9b09f2166473283bf10761d343a286551e86114c5af477d804e221a3a2cdb10dca33b21d8cb511f1a180c23385311e62166c76482f901c60d944f88d9b09f2399427e85b70b6a0efc41d8ce11b621d3475a83b10dca1ea462b87cd08a63d0c32a40a1832614b405087450bb214723a2cb51100a1d12283cb4d100a0da40688b51041e1d12050c8050efa14fc2a48507169a14b40c983230b522d441b38b4d04c6030c6d9800117b224e44318b8107c60f9c0508c3904f20d1c12e477d96a21d163458689112e36cc49c8c348e5716a41b38a908e4f))))) (q (q (q (ReplayFast.packedGroup 6 0x24fe33f82f6927b16a416b8d728ed727143b5882516d117e622585f8925f11344f485dc865b015c19641ff83fe25d2479c86d13aa233a464c9e9126625ca440c5d70c9921ae4f489331385214641887b4905b1134221870a902f00c43bb880685471db40038b25054501960328d5c85d70bac6a38cf317363712409c80b1ad633cc4328d511b891fee3678d33156d0aee3fd82ba8f471b4437187ff0f1a2322134c2c304d11dbe3b787a281d703ac5a8413b82762d32062c80b0189201674e8cf88feb3a7468d463f9d3a18fa3f9ce9b1a351f7e5a088048f532d04743474d8e9a20123b4c74d1d0d0d161a28da88e430d146d5400b868a002a17fc2ff1b511b8e17f8daa8da30bfc00546818d021b4236bc6810f511b3e3408da686db0db4367465f86da1fca175c2eb0d9d187e5d9865e840b2e0c43540c7830e1b8a00ac015018d06460c8820488f706b430f43938ed20e4a1b0c36108f511c60d684708d9b1b6c416881710251af649888808c9b0d8c3ef461b95ba1b32246c3670e410eee2468b4c850b0a1430d40db95ca036a1bdc3790c9903461b480d0830b06c41dd414d830a053219fc54f067d0ba61bd88f28067035c01942cd9bb60db43f982ff19c61af454782cd0dae0ba43af8d4b0fea1a045d18d50908f229458541738bae05ca129c9f904a513e62218d5e86570cac3b684f917462c8227cc32b1bb6354418982ff0016366c6d487ff05d2352c507836d18910aee3ff8850809301b402482bb1af10cae27c832b0eca206459080170fb10cae6b1834509f2338c17587f310ca1b5c6d5884707920cac4d848c99a960ba2428c85105d113e66718a8f1aa20c4c17f82eb18921b5c669868109f21fd463c480b85d61fca3facdab1b4e28e2178c16f05e11e366d886e50f191b860918089020510563af81a30dc21a7420a478396421bd640c875f0fb215745b98b210eee2bfc346803114062b0a36bc00b1b561ffa0aac53d02a91af66718a8f0189169e5d784c1097a0f520b5c8310b4d05360b5814c8b3b16a40f841d18b3a074232fc94314c1148637585fe89bf14b442f852086d704d4255421f843e2d52112c211044a1eea19ac41d166509562828418806300c45a641b58dae06d210fc3e509bd07461b585230a390666549865907ee23ec50c8255122221f4527403196a20664018852d127900c634586890cbe2d5457f892f119200c42968a930d7e1a24345845315fe074449c887d0e4e06d20e8c6bf10622ebc344868b08a6197c5aa80c30d1a24440e8860b043e241a0daca4f09b212b2018c68b0d12197c5aa8aff125e232435f84530eee2e94091852d006224e4393847480631a34488803083332d440cc86890d16114c32f8b550eee1afc464833515fe00040da82a4866b1a3448887a28333197c5aa8013002a202c57f865f16aa07e419a809f033215d4344868b08a62c845a887770a5a20c435f86590f9602e434a868d16e617ac4398c4300061b0a34ac6e70d2a1e0c40743358d161a245908b510eee2c1c0338adb16e61af44fe86a10fd61fd462886f5066a1ed249ec18b0e3506d6344868b08a62c843bb82b916e606d463180670586166404a41d18eee20c40d684710dce05640e884d909550ca6549832883bf217c0ef492f8d121a2c2298b210aae2dcc04747df883a1f7a2c2cb5505a6006c15589bd0b0924ae1548419009615f2494c4990bea23c2490c2c30295240e0038b250e391e66590879883fb2d34010801f083207f2138cb5506ce240a134c27104d2187c4318b5511a2025215dc2bb0a6a375a486c3790a0d2426296818b0e0114be297852b119d11a62a7854b11e10fbe287883108d108de3658e791cca1d347428e9b0c7e3b241f78e6d1d0234f46908b24818f2d340638236920f001c5f243af914a24e41d745638a9a1c0210ac6eb0e0100fe01f804d0af90746549847f16262bfc35f81d1042a28642b18a4e8b13001c2c447d19a7a33ec5da87d091f7113c22b8a930c6e241a479c01500262c6a46fc6c10d7e157a46bc71f1826104a464c5990b26114c12948b9861222e2102c20519260a92461c55d0dba0a9a460c73d17be307a45dcdcd0bc608ba3e6c2fb0f9922be06184e1100d229e221811a91433b744c68ede912708041fa46b18e761ac2307cb550c1e052a2fcc28b0bf1222e23e85028c1f0b0c3074881925224941ee83e916a921ae1ee8791014a16dc3da48659ac61c1c3f04851941e352a423cd9b141d210e2eb8b2513910cfe31d833f090d09e626a84d70832110c0e78b6b1b01097e13c825e908314fc2a48b60907f11345c240318d2a0564640402d805a00c40e1483d99fe1ea2419c579176d0cae671832a902327e4047480b86ce0a941a380d0900b20fc4218bb51d0917762d48c9e870f354467182eb18920e1c40281e705ce1772402cce305d631241c3832b969a2a3c19547fd94de14b448788108d0f0db434347f984e6239a09bc2f905fa04da3f6c37918a91fa629a851a84cf099c3694137868e365445f81368fc335ac6a3474585c626021c3cb511b3613e41c38745040e376a3efc03505211f6641889208f470ae43d18695054a056423645798b6e20942bc8c5880470084011801d0b26156a3ebc54f0a9a1b6c39847d38dd631ca3e6c5df161d17862f085df100d1f0642f86de8f73) (q (ReplayFast.packedGroup 6 0x8444cb837900020034451820b006616a4003890d0886037400489a100c6135c5a880eb0006061430c8b4d0f82020c49c83b3083a2b742df8959194503ae0b88007001a24343b3803316a2082c1bc85a9000220c42c3844f1146110c06e80091342233403184d70342135426c8195035a0aac3a9895919460aa45a683331272106431887590cd20ce4555840101d5084e0018b5284230b0c430885b012a2d5415588990006018466541a191460682031c52d000200340b888a3041600cc1bc85a9000e243422180dd00121d9c5a8830b074a20c42c381a50352084c108844f00c6153c5e88a8d090608543608251134221443de873712da086433a828f0446218c11a88cd03a625d2111c4a7092e096a031c007001a24343b3803316a2082c1bc85a9000220c42c388a30886037429682130422113c00481a5030a0aac03188ed0e2e2144052896d046a17f40af8b4c80c70014451883100022a5431d82230bfa12ac03d889901a6018c08e84191699096e16188ce846b228c111c9ff12721d6a109caab155a2b6c1a484a6842308945a887c70efe056425581a192721aba004c007121a1d9c5a883790b520c2c1d288310b0e110c28783ef11f223dc323844f0d822ffc111821112a2029410983d50a5a00243b3852d17fe088c164883116a2001c26c84b30c320854128808d1132034c030817715522c7454f8755086d0026241854f122e002438b871104a2116c0d086a50efe056450f84aa82ef08d4407408d8a5a023428e40f190622d440ea8aa9153903765a8876705b221ec4388d4307aa2264052807f17fe130c2638975000612c2019c25b06f216a40008007074a24340bb8b51041a083c0d288b3088600cc49c80dd0a22000412380f10fde20043fe40f1852e18ec5a6861701e2073a14bc83111461cb405b8297059218645ad82d9059e1abc154852d0bf90a5e14b8a9509ae356214bcc470e59096e1058007121a1d9c0d285a906f2228c41884430a5a243c54d8b51169a0a440608939150e108c59081ef16aa364c4308add1366021c644822908ee309c59f8637137a21fc4aa8ab10a1e2864227419d8a5a0672105c007121a0de430f820b048b001c000885f14d908ce2218d84834b1534484419d832e145a0ccc6db1a3905de10781a482e305cc5a6400d833205dc49c872704662d542c9836f000200340ce800f89022d32006c19902ee0914006800f02e109165a6800102ee0ebc49c872704662d542c9836f09020a9404a41bb9cde1a3a0bbc1bb033200c40d68b210b5a065423e88ad138611340038001046605dc5aa8b4d0c1a357c02988be8377280c0ca81a9035a03fc35f8aff152621f45278297115a061435f8b5107e906d620285068333280c43e8007032a06a40d68a9304b600c40da823316aa0dbc12d8aff0d7e1ddc41881bb033208cc5aa80070c9a2d320ccca03152621f452788a3030a06540d481ad07ee066412282ab089a21cc275852d0b4e08520ddc8310eee00c45908806836b11f407f88ad16420b0c4e18679089a06d45908031000e15cc2d38b510eda20c448a852d0a3906d657f86bf03761b645278a1b036a14b212dc25b000e08cc2468b5484b70fb435f8a03152621f457f8a4f052e096c1038b51030a0fd6621883087db06540d481ad01fd0eb61b48ca08753177c4c143518dae1bfc6028ba0850b16cc14243379526330a197c54d18e10c864318894851714b459c421987ee19cc3da41718bae26220b4c4030ca618fa0afc63b01822842097c36d10ca354208bc2d70b6a1124653408b8146179a038cd631025015669688050ca5013601f894f0bc617640268b55124a1c745a8404d929e093412484e1009a01542d18b4c80ab00fc5c7894f0bb22e5c121824d01460924270832f00a22d4446b815d08ce2dec2f1805516a21e0c01f40558a5a054c0e08b4d0146189402a80f101d20afc6738cd880ab028c31282bf0759013602a832e807f0b5c1d480710c3216d42a588230a021a642248051014600fc180808b169900fe1a0804d06a200fc08b80c304f60a2c4c9812d9642229458183190ef9035e103890680eb18243a9407180e2112403a80c3169a0cdc0e24075969a01c445880d704322d544ea8b210ed501c62248071051603f42a580710b6a17e45928075025d03f60618b6b169901d603885b50136035c22482d70a9617e435e8b2507d22d54579407181ae152c16b88230d3204b40af807107d201d41f683f50a460c8428f817102d203f40618b551039057e2a5852d064204be5a6854b0b6a035c04d844905ae0f84412815f0a022ad40918b5104322d5439284050cee2b744b0896b13aa1ca44e48477018604bc3bd42198246112404d854b0a0216d455a8b2f01722f04097c219023504b6224854b025a14b406183210fca1b6428d40d7813616d42a582d71046140434c8303087e111c4cf843f07da04bc1f080d705e5267e4c9812d132f03045a649938a462d842e5851e81af035c60e49918586021a392c44900aa15f405e8b4c88631eec3928430931b1b9c63a4989913216f24c1c89914dd01be092806e86db0db46a38cf317361a1a42aceb316aa3d0c42a41f58bfa07d24becb510dca32924b9c75f174525760188ca892a7351c0f3494b8dfe079a4a1cb5506c62a5a1d4c54b099102ae1d480ab0231) (ReplayFast.packedGroup 6 0x3e341098f43031615343728db11d9214c46cd86ff0f9e39bc3d481690a3e3bc47b188850f1615542898c2b1daa213432b88570d063d6c7a5873b1e621e5c2b1ca0107e5147e0c585a289033d8c2408b550b363b246ed81e71aa2338c1758b2505ce34cc6b383130dc61e346a58e651d6a091476a8ee90f461d3473687a902d2147c0038f8d0426062c3728db10a5a158c77884dd0bb512066ed81e71aa2338c1758b250eda0b9c6998d6706261e8c371878d1a9639943a6800704262d3466d89250b6e06947788f6313aa3e345928f43031614c429685f706ea09544588d39138a030c344868b113a2de435a88b5013e3cc468b823702a60c0405742138426179c1d9c535031625ea109c3b316aa166c7648eb51bb6354418985e7169a18246cd82ff0f1a352c1958ce305d6084c6b387df0ad221240c58f31000e3e3459281e70a9a1b946d882e7034a1bfc77887cf183239bc02a8ed51dd230ac39d8f63110a2bdc3c584808c132c9400384308bcf062c2a1850916aa166c7648eb51bb61b946d88d5106261b444108e650a1a338c17586e30f1a352c3a685691092001c59284311e62079c1738d331ace091476a8ee9078e39b47c681a51de230ac39d8f6315ee3cd460685db949a2dbc14745098316150c1d9c925120506b63b68aff15ba06b45018415103224944ea82a10d1a114c48985090cc21e4c32d83b30f4228cc376879c8acb105440c8aff0eda336c1508b5508fa10a416084f30b72140c5a486970d1211dc63f81590aca244a2d7c9d5146514ce21d85708a0b0e04412850481b72c6406d43238a660c8a2d3c1530e19168e29585628b1b2c942a14575904a0eb466c80948acb1e843ae42e593b60b922aacec91122144c76a451f9d9221344248ed50b363acc12245138fe6194c3fa45118042007c00c8b4d01821b1a275c62d114213aa0d0c7df098615a40d04507893231f206fc0df0d161d12282c98100a7113441f8053167513ae3a1874889bf20640db81bf0f49136629e83650d85130e73c845b82f2116a25fc37906fa1c7214ac2951201115e22b88ed089a355a259c0c10465061e1378d8682ab2d340c38263081210a40208a250a7a055448f87af196233dc16785950b2e16bc4fb835903c112c67378788892f1b2c6294483902a163221cc363088632620b8ce791d9210e45e185691cda35540b84481949a327223dc43d14e5116e3658d2c887f010c133443796aa242c4928b050d6910c657f821088472c841d1870a87eb062c2a143ef96aa3ad42cd8cc481b7276406d43ed8cda19743494093812622d20eec54d031607721ebc75f0cde1f1c21843a597fa0e92190c8a506420f5c500879887bb1a2443543d78ebe2b6c5908ba8876706dc0df86a2845b08b438143a598820a9a1c2cd8912f90d263e88ebc867335ac4a9433596121ada199c98704b10bc62a7855511e10ba60fc80ae852f2c942ef880c851f08643e742699a7a1fd209bcbc302f204dc732425b8b2a12b2122ce6d00a908d66998d88844b16d417840558f520152111c92d0e3908666cd86fe8427366c6d2411f823e2f92108c9f90a25082e6988f630cf904c62898ac91276225a073c4d702ce16ac263403381ce04c401941d391460c820d6c925159d05c67a187f310aa3b542cd817083433b540b8c84b1dd2306461586b082bf246c1c2415193d210b2085c2d90a1d04062218d1481eb0b0419240f1889a110c4c040eb8daa3b2476840d58afa035408e40dd806213ca069c0bd125503262968504811b2b2427985b703e101fe22689e9014603d203dcd751aee07ec44981f680c71e346ce8a0e80c313842b240459cda1da2019c3d717720f72007c367097d00260b880090b262d5443089250aea16640d288a3000227546b682290b7e11dc1748033000e27542218861124a2d442d48379114600040d48ab112c211ec65182d910e2033c49a80a50f8220c41d3844f055623340018637001d00ce42f803304962264122403396a22d3400385750b32164c5aa89d5124a08a46b6847705d21db43e0885f0a5a16fc221858f0b1616a41bc88310b0e113c659899b0066217c5a680c104c628d42ed810111320a9408580c8806700cc022830b0d4e077c0a886c110a202944b183d502be32aa022c76d121e07ba019c85f0a5a2d3406081c10202054c14c889909bd003e0e9861916b61cba004c00d0b520de40038001121a1d9c105803306160e945a8844300122abc5598ab1154a2c045d1852d001e14b426b84af06920b646a18a6b098d003e030800f05b22e046a189951132217c64c807b0516011413786ef0e262d3423b80c30669003e45181a9035a003a030c76706f22abc5588ab31062228c0d481ad001e2c042218b510b520de416c8871126a350c0528899074e01fc1558213098d003e3ac834908f609a444c800e8013110c1058379001a16a4000800700660c2c1d28831121a2d443b388a30352161c06e800903aa03c455c8abb08f61abc3ac8b550b020842004c001001a228c105803306f216a4003890d08860374004830b074a20c45a88767032a06a40d6852d00c6135426b80eb05921f1c112895105522ffc05283d509660854046889901a601844d0817715522a7c59b841681d7003403184d706f216a4003890d041600cc22180dd0ece2d4441885870342))) (q (q (ReplayFast.packedGroup 6 0x20820e8c6d10ffd06ce00587fe835b3e3443c41a19f1a1f9a0cfcf8d0fc5066e4e1829b138905ee0bd8a5482e3278c22b416f96ee0a52087c1b1021d00563af84828027004c00a4161834611c208ac5cd022905762e2832282ab137c5a8414f8b6617e20a6c1470d0104360c6810c828f0db4367409d86e20272098ca53133904ae656864e82430adc45f40c5818a351a08fc569109503d629e80f48237062c144848881c3038400883f50bae0e62071cb09066a038a087c1bd0f6d03a63af833281c30c8400840d992ce25a442840c79602019a046cb25000e084202ac8e9180623b2008c0110ba202345aa801100aa178c2ec85df124a30d4598876d14021a3421b408d8022174400880550bb2178c218824d0492090c3af88a50022005c29680550a9a031c52b8adb169a138403780e91b0e034430c82a903e2023415f82cf07b60bbc2db8c6f0af2127c47e81311426285461984451196010c3148b34818f0f6424a819a80ab004400b8b210022015413f876d09c22d340638b5501b22294087801101c222943b680551642031c5aa811f04fe028c2708b4d047e067c46b82070e2a0974130801100aa081c0cf8b03097e0742087c1f10d0a12d408d8d8281c32c840638b55124a00442ef8af2818f004402a811f04fe028c2708b4d047e01bc08780c7169a0154452878301c1031e08a80c6823f154c14241158a52165c215839481c300440cf84e11642032413180e0821f045449c893b021e2d3402a801104fe138403780a3047e17542e688c3018d045602a80110eda2d3413f84e100de028c11f85d50b9a031c12680811642067c66c852d105a1c246b781150832207c0ae89c0822b0afc42784ac821f2d3402a801109c2090c590819f01922294070c0e9148e0cba063c12b0b6a05bc070854701120fa411840558022005c590805510321db43ec40b1996219ac11d405580aa00442e84055818e0044058824d029a14c40038f8d169a2c847788db10dca354418986d11042015475a8b5509c23cc467180d105d61b8c3658d9b0f1a36946dc8435079203f40aa82e7129639946c88f6302e103f659780ae818f2bfc0088249000e067c5a680c900aa2d54131840908ce2c8400b852d0eda13840638baf0659031e45280e9018e0afc361861908aa0b3c66c82ef140a28dc47e833708f903a644e82e5077502c602a8011169a2d540cf80c904c610241868085083a250c2ca846706c6290c51d85df052614b44848553130628d40a980e9038e048405881e081270d1c24640558eda00442708b21124a015446b8cdb0b6e024c5a6828303e222740a740938a9a295c2fb801109c22d341198283013207c202ac055169a0044003830e80ab2d3400888a5124a2c842708241048e15ec02a814716062604018844d01fa07c202ac00714de0046065801080a70d8c01a8a8680232c84008404f889a143a008c11f022a062c02a805313be05bc2da854d169a0a2445281a1000e2f742fc868505b22f64008811500a601540b785b517ba0b645ec854d021e1a140038b4d114a028c14489df124a0edc1f9898101860ae422687090a0a024a008cb55064607e426d801105720b1c10481610e361a340d9842103ba17c4027892e834304540d0893b127224446e541a1822a047c02a8b4d09f61db445280a30512036c02985b5186a1e5c5008c610d1a0b6438586ad13da20fc31d88e119522054332411f80aa00d40c585bd00aa2d3406082890146229c22380530b6a172c26d86848127062c0b788bf14c2077c049848482370a2413c41158316150c0298055114a16d42fb8b4d0a9a295c05184b3031614b412a8289022a001c7c68ddb1aa20c4c67182eb0dc6079c1738d331472352c36887ff0792014c02a82251cf21b2c42288a50b6a17dc5a6854d14ae028c2598ef10a623cc47a18ec90b36366c1c28f6306ea08dc0d08315063a3ad468983b70186154208acb55124a27541db8d390186046a029c3f50c122c842288b4d035a2d54029852b023e1592029c76d08a2015408a8289054206b45aa805303d21a24229841516e625220f4cbc908a1014e02a8b4d01461144003803103f21234211820900a504560d68b5508a201543b68b4d06c616d42a684fb09f2107c14480a3088e03042218ae70c9a18ec26b8b2d047e1e541d188a50b96049c1f38cd9022207a429184ad0ad623f4161811511dd06b63b681ad11ae001c1d941ad835a11460c5858d00aa1db45a6850908d615340b7832f08a111ae0c58543000e3e342848b550b363ad47328b4d031603246a8831303ce3cc402a85b51bb63b2467184fb05d639e46cd86e30d960aec5078da5108a352c2b4821310923b5477483c7083e3bc41738c2b070a1cec736878b149a303479a8f6315ed11465aa82c10852062c06482890c6a15d4521856f05510cbe2da82cf09aa0cba20fc36308a1047e02a818b000e047a02ac0cb00a90e8e4dc83a28427399473c86cb083d015602a83f482d3234c5ec40559bb635441898ce305d61b8c3c68d4b0f46079c59282e71a66359c3ef81691d6a15a47648b550b36212424080071f1a084c0c5854d0dca36c46cd86ff0f9e39bc02a8ed51dd2147c7788f63110a13743c58a4c82d31db45928481124a001c2358ddb1aa20c4c67182eb0dc61e346a587a303ce0b9c6998d670fbe) (ReplayFast.packedGroup 6 0x16a40ae852d0b26123428e82470a7e152403c809313e20adc1f384af1a0200b42334079806e0522031c7650022358c3728db10016166c7648b211cca3bc435f8aff011e094c1fa8f311d6a20c414d86f50cb20fdc3098d510f960c4c05c8ba10fc21c84031883b01ee2c8437a8aff0eca19643e580b9011e094c5d780bf0a5a04540c98263165e08844a785d5049a092406881df16f608fc05780790bde049c141848a81ef39e434388451a461f5421a8c1904260c1c61581a1182a3b446948a491b220862050c0b901ee2daa047caff00221afc3b28b211062299458984ff07ee1f2c05280b9004a1bd4050800d114a0edc47d844d084227e4047898d078110861b3819304c614b42c9821f01e6055c20c82a9005a2e221a8c3510f9d044e08981308813399473c86cb0811107e29681c10b21106e01b81c088132924204415f93aa057a20acae913aa21b431341138c56044c46043218e7e0c84539406b8e8e2e844338d4100d6209404344099d9209a40f080c918560c1c0ee8eb31a55100e00886bf1062078c35b83f70c6e26720f4cec90b3618ba064cc19019103ae6cf80eb03d107360e68452841f24c410741a183e214c40d043f5924a1be21f7c2bf19090fae2ef864c87b33ad452483368437086c0ef40c9999e081c06443c5930a077451e8cd71da207dc1e243378b363b2413483071856195c694833686c339e40bc836087972c841d8423786e23b444c28c19182a0ee40f88236866f3b4460a83d9164a0f5a0d0c21101930e8c0d080c8846f08dc29842ff9d6a3b245aa859b0cbe0bfc19c8a0f066e1f5460c8d4b19c61a1c11a84c3060e30ac66783d710ba30540d68ed1045e07d40cf813307fe0f2c1d143e99072118a1f0c9e50eca17d44c3882f16250f5e6ad885d035a0f5c11743db8746067a11bc211046d0f666ad885d035a37341ebc19f074614c211bc1ad074608da1e2cd29078a34ba1e7cccf07450f265aa851d124a183a1e0c93b065106ce0d983b586721c821d9c3b30e4108d611a897c85d71f7414282ea86c31b2c1b6434b9cf234bc156434983760d220face7903e90ab6365826882ff0dfc156417d86c20ffc737834a82f705fc0be817a84ab060c12a43398cbe0ce409743b380e2202c19c43a99eba14920d0cf5b03410e8e7ad843287333cdc7a343959e6a20a21c2ce6f0f5106b67b181ac86eb3d8c34841e1880607821b8c56903c10db62018848828f051c51c430f9a6628e20f3cd3d1d7d03e607c8b4c818b253c1874017818a005a00cc01903cd007e00c801e84cb173c132420384063512062c0c50ff508ce1e48232866f0aec119433595a22bbc567433390be1fa2197cd7702c61c3c2d4892f0bba119c2248b8111cd0cb6471872c864f14d42f9420f96021d9417340c5818a04ba106c20f041a0ea2191cb2102990c861618d8c861f14b40c9851d0a9e009a0e0c52d09420702186c09904750c1e764859b13090bc676483ee85cf0b9c56142eb8b360ee2173cc11159104ce67181ab02650b960a38db8858f16d4386816d15690afe1b483c084a72b6c12942a19062161a132c41b04ca14ea00bc3850e0e1b946a8801685371db44188a64852b19bc3e38bfe851b3b242cd8a4a8513175c31e42858b36367a141c4e709da2d8209ac537094a12ac09a84e9055109fe15387730d72096213eced104f31b2c694423184621944759859b0449098600385fe84bb2cac1f0425583461de42814243947a2e820fac4b11d79078e54986bf094504ce09983fe834b39e424b418b96022a4c44186bf08a6293a097c65f025d02c605882a8829b24e43cb411b854a0eb467240f78f962efa070cb5501120fa41da40c9833e22ea058c2cf13ed0246671806f951e0532034ccb3123d01862c78394802f053465240118022005c40481a480af14f40fa401796aa005c452818b019214b402b8011110627a459089310eda073466c842d00de03dc36282f111fa344c4a14057802e046c0308d1303c604940c5852d1a2e054c02b85590a360c9c6d6870c80c3046c5aa80e10ab21db400889311642062c2968581060e02c401081230e02146c38d85fb089a018403480c30e262c0412140698246008429680570aa201a45bc842b084a09f414680910b4e123a121c01102361db44988b2115921e1c27d896d17fd007e00f861482371db40088931002e2d544f4842d0a9a062c296824304aa000c08d803b03c604945c68b8716022ccc1eb851b08ee22c43ae87c508f22f4443a42559642004449889e90a9a062c070852d04862d54216852d0022199c327424381861b120f3c01f004214442fd406f92622c84344806e81ef0f744e1806f8062187200bc01113d224c459088a516aa01bc06583631386005a037c0110eda2c0407b8c6d13d224c45908b5500de220c0e6861d0c021a245fd8671119211dc1f58b1080df032c1418b21002224c45aa866713d222942a2842d0a9a295c0378a9681ef032c590801112622d544f488a50a8a10b414180f703ce00c400889e912622c8445285450b39079e40c876d16421f6207bc12301ed03160f380c484830e441c78c96846f067c6e641f19e6a07c2119ce790d962112118c67b1dce159a112cee5079d08465fa8858840f1cec42c41f18e763d320f4ced71dd5078676a884c83bb3b54775400b8016)) (q (ReplayFast.packedGroup 6 0xb657f8b210862204400683c0805700a400d855d005a02ea014c029017e00e44928193003614d40208263005628c42ec862302960af418b87ae8057006c05f876d164200e44928263009a063401480410a6a31ac0ac862115ba00444188677007a276c1988a2b0fe22004015864506a61e9c091893e807b2c8401c89250cee16dc02680290036010429a8c6b02b202fc3b6819304c604fc036803d0f5e190430c8057059e1eb40a084cc809b006c01480390326010413181951842176420f402980221b6c05f883100360104131805b084e00a40c985351462176406e82fd07be188c1a3804d0a7e152412f89cb036900a601c801100362c843b6892500b6276c1318041017e00a441889370d121a2c36d8add0cee1924578898108ca11344f2854105ee1b0435c868d166e000423b831f03262c3c34f824d0492153c3cf863b034e2e1404f81de80b7004401c805b0db602fc3b68b21124a2b74418819300360104131813f00da03ec01e83fb00ae03b437b82f70f4e19dc4f580610b160a64311405b8eda20c459089370d121a2c0cc88190db6249456e86a90322017c44b810f115a1d6c2ec82ab07be230201ccb5500362c8402082630eda20c401289370c42064c29a8b65085202fc37082b319d604540818b0f0d3e03d42ea824d049214fc02d80d105520a9430b8359110e30e431d81070b4203bc01c41958e3e24943b683230ac5045e498811680530dcc014818c832320643b68b211b661f62010c2d7089206440108d4108f506460c8801d057a011c11d4191868610f420c82a9111e03ec02882c3063a011c1a0418d83ca32b41d584d8807314ac160842900720c9445288fd14c503e623b80f882ff29e4494416f89ea096c420404983860bd402480fa82070bf421486e1088a02140818125075a321a062cb01098a0a54062415f858214d404283ab192e11120aac7c90f86078c31b82ab03fe21dc47889e507c21504681411396aa06fc0dc8607130a044c7644061885e14e42e48060809b06340264141808e126c59a406f994a01ba089c15f16a904367648eb304fa077206ec2f902fd026618d8516809b04340a986c103961d0439a402d82b231aa00dc01b009a006c270876d005a2d544928add13aa2c8400888a513020cc422680dd0fe21fdc40080a3050212d45f58be3099616d430c80690a9e11cc36084c711b636da034c61914ee15dc264401b8036152c03488b10fca14b2034c02d16aa2494008883113aa006c0348b210e3a19dc2db8ab50d820edc302880102dd006e0088d630dca36c400588310eda00b45aa892515ba27547598b211cca3bc473c86cb10120ed44c083311d92338c3c68cd313da1a2c06e868910022a3c41d80811e86211421a853104262f0c1b8801b00d300b45aa8011114a2c8456e892513aa0cc44008981106213842ec806916aa2b74492876d13aa0cc44528801022501a60c9852d00d2147200dc05f01323cc46158409130a364451e8cd703ee1ec46a884650e72006a034c1930bb2004436f852d04c616a45aa80470c1e0b0c3318069089e32cc59a8b65087a247c2488021059e19fc5ad82f680d308f455088d500d1006e51e81410c0e1d2400d863705ee1f5c3608a76822717645aa819302aa294c089416f91ca0cb2098c76516aa2b744ea8a53026216bc36f86f30e79056e10786670b02156a08dc76d004a24da016c02d12622c84012811793d21c2a07bccad0bf5035e09281230d8502060978d63168a03da016cb21005a020408b811b09c21db408a88a51526028c14082630a5a064c06b82b90aba281435d80bb0dce05641458b4f1a2e1dbc1d6848b0b2a15b40ad80b308ce2dc40b7844b0341035e008811701ae06040ca832881af0044590802d022e046c02684e101ae00940c881930a5a098c3b686ab08fa336432a864e834318ec680419181462a4c452876d0db6119449b86cd0dba20d423e84f3105a066c56984cb0a822d8c3dc873314f2238451787568237045c129823e822f045c2c0852d005a080c0518281017e064c13185b501022c843b28025106224dc6568d8713e2046c01b81fd029202c40d08a90822f045c452802d164200945818eb50eda036c05f8a8f19c6098c11f865f0022358c1da81d10d9639e47a180810b363b247328ef10dca20c449b8cd31aa2051c41d88450faa06446698d9b0121064621a8bc3066e29246c88247131a1db40128adb0b6a35d46bb81630e961d446c389f103220abc23e864903361992123cd9b077908fe06b802c822f00b408b41a181de30c203dc72b0b520d9c0d5807b1a4a24bc3c888f50c85023e2ca859707160e446d040639b0e32b41f7402d8022358c3728db10016166c7648e651de2018c7a1802d011e39e436588a5151e0ed43c6883b108a00941db8eb519a61f5467180c9086a2f0c19b8a491b22366c41e40c999c601c46b1898f01ed026679885310191023e0318263164202fc04780250eca20c449b8193195a0b5c22480990a9614b453b80930d82029c2bc81a0843316dc2bc8d7b17fd06866c38204813302644198cae81ef0b9455b8d228127112416b854b154e0c345db408f8b022cbc29681150892088405f8263195a361c15f82d1190a054c1dd8b6b091610944f94079951e20f2016c765004a2c842ec8263032602fc41889370e56) (ReplayFast.packedGroup 6 0x3f43738025116222a42f5890f18021a343c985c31086255c4c84025801a2d5407e86e7004a27a40874025807e20245908009004903f6590801b1062034c01f85ab0a5a00345aa891b1062006c00888a513d220242eb80c1088e171c05180f1006a0de454d876d15ba25fc16e881903ae009c31d82d30202071408e827b024a106403482cf0a7e09740a540f993c203de6b18ddb07fe032c6a8408b881603e2006c1f90b5a2204045800f1642082407e88a507ba03dc006891081ef006c4188b2101a700c420640a188320482045c8810b5a0574418801b01a622041b380a30b5a07e4418801b089208842af82c70a960b5c04580a102ce05b428c839707360ba45908bcf000222941ee813081a7034c44085ad1062042a069c8a513d220240118581001e1064590876707ba222409086e712222ff400085450bf6006407b88bf009609ac06981cf07a210ec10e8ae082431d9c2c9801b081a203c061826f195a221c1388037024104c6488840c82471a2c4f488a50d1a2ff443d8605117a143a085c9e9114a2c8409185f10dce042a091c1d30f31042e00d840d0d1627a4452876d126209444bf8c5d085a00645cf85930a5a186436181d3112e019c5fb86a1066a2b0457c84990215046e22d8bb51a59045601883b6821f2c840188904820f028c34d4103832e028c081814f0a3a149c61c41038a9e14fc2a48c3905be0f9c28340f98bae0e0c53640f58ebe303a077c75f03dd03b64e685bf053a17d2071c299012101361c0837f064e217c02640d19ab628b410880d081bb36d46a940cd9ab60332062cc19018903361d18a2d06ea0332032c9b500ca217a068c3a3075203367ab820b0175031642b80bf985606b466783db01773734592822e815b371400b8a4904f102ae00d80111ac6263c5478ce31bb6366c00b40a18a02352202ec515033a017415a849d013b22fc2c4409181862cca03aceb516aa1b2c19b406392460f740e6406199a6024202dc6eb0566001c27282fd117e0cf4026c445049501265ce8a7080870a940a98b39190900e64cc8b54805713ac35987310c6e181a012c9d512621a34423401b8036009418185df0b81009600d84430bbe064c29683550056009435f80cd04c620c43b28a651b1e0fac18284d316aa0184305402b8056006c2ef81930a5a0d5401286bf019a098c418876515fe0124221804d11620c2c2698b1309fe0fdc32380a511f6016c4d08701007224942018047058600cc6598b65029210f464440398036016c0088765019a177c13181930a5a0d54026830b09a600944588aff10621afc27f80a508862d5402180a100721082030c8030dce1ba4111405b8036064c2ef80cd04c620c4012804908860134458830b0a5a0d54269876509fe0294589864715fe14b454986bf0e02130425e84b7176e0f545aa837d06f60bcc56e8389158e0b0c51b8a29030a01d4621404d803614b40c985df0a2d01260128aff0eca006c2ef81930a5a0d5454986bf019a098c41888830a2e3424185818509a61dc458984ff07ee11bc0718cd10f8621d40c5845313ce27bc4b28a5b0d4a179460d8b1680870044012802d8aae00b2015c193003600aa012c1930022006c2ef80cd04c620c43af802500862d54536852d0e0201240db81990f8a1acc6108d0d008e1efc02640498036177c01280cd032614b43808a6d116200440218b550f9a098c4188add124a04c449080488087009400d85df041a1232012c01b032600442ef80cd04c620c401281b70332010c5aa852d14de0d54380830b09a634341d38047009b0294161804c80870094169875f00360334131883100b632b468685870b6e10e2012c01b0f9a064c13185df019a00440128b5515ba14b41ef8a6f06aa2294380830b0086134c03086db118227544ce40438036177c537830b032614b438087cd114a0d540128b5515ba0334131883109a601845aa866315ba20641278043021e18e434e86f70df61bf4496895b0c9229cc47c822c80c3011c1618048808720643eb86f7021d009600d87cd0326177c0668263106201841b188a500b614b41ef88b90a2e0c2c2218caf1642046c031801b0326177c066826310622c8408d8363088632bc29687010a7e152428b830b11720f7c452802500861f1c590801b06c6110c65782650ebe098c066898d15b6027431c8cad00da1864475848711fa0b640588157014e345c26381f302220862031c04316421d7c131801b019a263456d80048087180c0314005889e107403688eb0c6e18e4155847d000a214c3d78a13008621a204ecb2108fa310402f406d86c610744d089ad10a60b9c50a8a130b6e231c54887ae80c3006c2ef883100b61d7c062405b8036064c13185df013a1e6c44c8a6c80af18ec50b404d96aa2b744ea8925111e100420584070b7e11dc52286f080932d544ea8925111e100411480f90ac100f6021811108860d8c20e85b714fa3264056817b16c215c447e82671342190a01cc1e30c6e2a4c35f876515fe0fa42328c4307ee2c4c53288770f861f240bf81548057177c17d889e80532d5475a8d2905d5006e014876d1642006c01582f50072006c0148b210dea14d40c982630156010401584e10852012201ccb5507ea28c2015c0290eda2c8400d80110dea14d40c9802b19d600e449283f51206003461682b10651)))) (q (q (q (ReplayFast.packedGroup 6 0x20c43728db1116e366c3468ce3007205f40d280090696079c778803c804f009c7788c1919c6215c1f8834b1a5e00dc18381e7185607a406640278182009a01ec307051a07a460c80d08067001c00d8ddb001a00446b180cb0ebe0174390878d1a961b2c73c8d5106261e8c4228cd3114a019437386e90dd6000c2d48f4306ce166c0ae8ec910621b946d88a8f00663bc467180c9194a0d840bc85310a5a164c28e853f0a9200f413588b702221a345c08bd8807b00f401d841f0382012448f403d80b60fc401b834b1a5e079c183828d03d2195c6ad821107460dd405d820b1eae0e6417889d510da107c04c8745095205a436940338006006c03286e70dd211f4003800d01961d7c45286eb0b5205740b984430a22030401e88310ebe00cc45b403d995a10e4169852d0c321b7c0048157042a2d9405389111b66071c29f8549098e31040f98dbb05b2113c01e80a500aa1c5c42840659642000c00d800d0b52019401185810b2614b4452875f03de0d9c418840d0186009c6568d870d8624bc2fd87910592190c2278ab30b0d0196590801b1062103434480c30ebe2ef40f780030b520d9c0ae8c75112e36cc5b98bcd05b22e04296859307ce361c25782c507360e5c071405b914a058c03d844b0bb900ce0048db28007000c01986eb04c100de6698d9b092d00ce59089310066019402d800d00361d7c4188003115e07bc0198cad004616042a889db114a00dc4e6406590122d5202dc01b0ebe2ef4418840d0d12031a01bc8df12d625b4428403380060a22013ccad0049000e00d800d006200dc0018b210699000e01b85d713d22294006801b1a1a20c43af8b55083a14b45808295004e113c2a78bd10dbe2a6c10a83bf08f2065c0c78915061207bc00183fd134e10fc0124031914a3434418803100b61ba4373803317fa0fb41ee859f004e2c6458f89d3151a1c64074405b806227a44528d0d10621d7c4bf8d93102a206c58f805b17a22a3403b805b151a2f444f488a51a1a1d7c032863308f20a5457a8967144d019649989e9114a1d7c0328bfd11ee1ae403440778b3e274c4c38b6315ea0a545ff84790ce222ac032406981b2143a018c9e9114a20c43af8bd70d121a2c019801512fe206c0188a99151a01944e988f7139a143c5fe896912ce05aa032cd0d10621d7c4c38b6304fe2bd443d82950e09016e4f488a51a1a1d7c01381b1037a0a541c98af50932278c287863910f60e9201bc0c10bae003400d8d0d10621d7c5eb86890d1626e44d4803303de00544bf881b0062153c54c8a8d0a2a016c200830906ae2e7c01b852d0dbe217c0418619004a021c19088610f0a09fa02dc0c116aa006c006875f0d1200cc0f78cad083a2f5c00a883112fe206c018854f1352175c4528d0d0a5a164c3278b010dbe2a6c14a83bf032e063c184844f087e0ff2012c6030b26009201bc8a510da1054617844f196604fa019c9e9114a20c43af891110f6143c32382590e321c5c05b40318d161a245eb89e9114a34343af8027012e0a5433787c715ea319c24c89ba804b14442ad400d8eda00943758261004a1bac4528031001a001c08a803514d900365908031004a1ba437386eb0db6092c01b800d05c603c44ea852d0146001c56e8a6d0a3a013401a814b0c1e14fc254803308ee041c1a78127025210644e580e70bfa0b645ec4037801a009437386e905c603c44ea86db0a5a1bac05185ad06ce22040078077071a21bc590839d074212a4198814b0002030c5e78091117e06240348037118a050a018c5ad16aa003c01286db06ce164c590805b0412087c440852d114a1b9c37486eb014620c4003803108fa29b446c88b7105a04b407288bf178200dc032403999c60d9c01c405b8a623d0c0068b550b363b2475a8e790d96006c1b38b211102229466982cd108a1f5400880250db616b400783871bb62a3c6a88d631b360d1467181471a96130c1838ef11856195c42b86eb000e016c36f8e65015a07a46ad83a306ea02ec1058f5707320bc401c897880bb338c038404d8a92053a01cc133065e0ffa012cb21004a20c400d80d2804b2c8400d8831081a030c547800d1d92009404e8f4313aa028c3b68007124a2b740ea897f18ba0944078826f0a5a00fc01c852d0eda25fc137825118ba075456e8925000e10343458689018622944ea85ad129a21b416d806708ee05dc02688a50b5a1fb44a2803505b226f454d8184809b03b453a88f911e6013418f805c80733cc40458ef1130200e41c0837f0ae6217c2fe824b0a3a0f24202814b006e00cc21e403993da006c0088d6319a606cc67183b31aa2051c6ed8d4b046639e429886cb1d6627542d6816500fe366c01c80ab1a4a130c0bc83ff03c207d460c80eb1da2215c6158ccf07460dd405d820b1eae28b460a802b89d61b2417b8a8d0055022e006803f002220c4012809d0a5a22944ea80a30b5a1fb44a2808b006a0b644ca8a9b030a2a542c28056813b16b4418801b013a206c4bf8767001d0276590801b001a0094440815d114a0d9c05185ad0eda001c4928c5d130203c44f68165124e0f9c1f1839f02060272012cb210036009441880d2804b00345aa81f90b5a20c400d872b0b26003c2968b210ece25fc446826f004a160407384af05aa22fc42f841a804b02845aa400d801a2d544ea891b0a5a) (ReplayFast.packedGroup 6 0xdc445b8d7716ca03dc01b40159de20fcc0a68f310a6214b400a85311d662d545a680111ac63b247a1854b09860dc460c8857035a02ec0cf83a3199e30ac0758113021a1d1c01240158a3600e41b8802d0189001e12881ef1b26005406186890b0600ac02f87d5000e130c12282d7007e2a9c73280410041001e2988f31169a2a3c5aa89d5124a2b7475980111ac63b247a1802d004e0f1c7788857136606b432180bb033e0e8c66783b91da234a40128775000e01ac26a866313160c8201cc4c3048a0bd4732402d9d662d545a680111ac626140758edd1a5200b4012403781821b9c3758b5515ba3acc02f8b371e6211dc298852d042a152c29f854903ea3b4407583c710ae06b405d819f0746333c1dc8cfd167e00ec13680dc803b2d544ea892515ba28343318793166d00163738b5513aa0a1c13989110676242c2dd8a0b140d00065908bf315fe2d445de80390dce11f43758cd3169a032c36586e51b3620c46ed800f160216dc6718023003a20b438988b70002399429a82b314b20464044808502b2001423b8b51001e2fcc02f88ff0f5631fa002c043058202f454584a7195a0e4464d400196a22fcc59085b715fe2c040078d9b169a1b2c0658bbd0072376c3728cd3002201746b18ce300460074389881b106222dc1a282bb141e352c3ef8a8f0dce11f42cd88a51d923d0c57d8af1008a0db400081a9188200dc56d803d018232b4002403d99a62c8477883b703363ad43ba833701ee06ea01bcb4d1e86160401b8cd31aa2376c6568133018206ec77883b700e900de04984391cf23bc41db83d880031b9c23e86eb169a244401b8001195a0a2c0a98bc0800b2fcc590883115fe2d3445b86e70dd62294365800f16023d0c2db852d012639e45248005114a2c840078b4d16022fcc52e84a9018201b2002ceb5066e3bc41b184390182085454882d30a9e138c002401d9bb62d340088d63068a2c8402e82bb141e352c3ef86e708fa1bac2cd8cd31aa23b247a1868900be3cc4298852d007a14b43f580c319a635445a68f4300820d94160804904da09ac02c801d059e2a4426a83e505de1364266835b0a92023a02cc2c10a5a16047988ddb055207dc5e58059058214b418a835f02de301a02cc2ed198e3bc40af82f505fd01261b9805909c500f67328045006e0db409981bb055a0c1c1e38857035a02ec0cf83a3199e30ac1468ef103ce08542a589788073376c6cd8aff169a2d440088d63068a032c5f98b2100ba283c6a58cd305762ef445286cb0dca20c40078b010b6e09440f78d93002a338c06186890b0632b401187df0072030c58085b7127220944d58db30c861e442bf403980be160401b8e6500820794214836509b203ec0588391099d00de590805f012639e42c084391de214c4798859b1d923d0c022836d1832292442b8269060e02fa013c5311d662d547a189851856195c42b81ad0176067c1d18ccf1ab63cc460a8ed11a5200943ba89dd123a192c3a3402587fe05f40fa803f1b61008e6a8806e801f2d34006c00316a1002e38b872312fd000e00686e50036376c0018ca5002236c40978d9b12bd001e5aa81f7059201aa001c00b000624f4003800e8017001c452801b001a032c296800b16aa2754418875f1642249456e80231626205c4ae81150f0a00da011cd9b004a14c47a1800b1d661b2c73c801b0022334c5908b55059a21140018ec9151e00340658d511ac601743908ce3028e1b946d880c9086a130c1b8892501e22b742968f3113aa376c03c83c50f9e0f1c0fa88571da200e43758197031e1b642028027005a1a243ca809f0045009e01285311e86002c00d8ce30022334c3658e79151e3cc475980031d9200340658d510dca36c46b18ddb034a1f6c0848ccf07460dd405d820b1eae28b405a8027046100e63658e791d662d546a886e51b62147404c860f1cca25e433187db0212333c1d183750176082c7ab8a2d044a090c11840378c1e0852016ccbd132a1d1a013cef102e63992011c75f16422ef441882a5167600040528bf718ce1ae40118694804b001c01380030049009e00d875f16422ef4001801b00162d54485800d0b522294065852d15d221b406d89d50ebe26344928067054e03c457d800117b2002416c80df13a2350c469885f1966107c04c826f119e288453a83d2804b24f4007c5c10602217c2ff400b9642006c007800b1062001c2908816801700b4798801b1bb600340088d6301960174390878d1a9639e4372800f151e334c6d880c9194a05e4001859b001608cc764836119c62294365815d1aa2009c29883f1006e0d2c69781e7060e0a341e382070072006c296859301ae003c20e802501822e544ae40399de207a40f883a306ea02ec10581151eae0bc41ca402d8022003c0164033851e07d2013c1ab00b5003e03286eb04c2003a011cab110a1003e59080030b361b2c73c801b002200340658d510626376c02e87a3108a358c390878d1a963b242d48033001e0e1c1b080650dd6001c296851d0a9229b409b8581004604e42988f3119a622947a1815d0dca36c403d80270036004400680cb114a000c019858100ca1bac003852d0a3a15240ae807b0b361b2c73c8d510626376c3af805d0f4621146b187210f1a352c76485a9001e0e1c1b08a6d026e008c09c86df0a623cc466986e71e86)) (q (ReplayFast.packedGroup 6 0x1e5447e804e80eb09bc65688151036009c00f8013114a2ebc5498b250eda00d424c8075114a2a4c001876d15b6155c1d88c6f00de11f203ac52d0c061b0c6c3856d18f901be31c8170804f00b45a68b25000a226c0378003164a1a2c344845300ea2094013407580ea000c59286890d161db4373888a80eb01b4345868908a62c943b6852d00ea01b42c08b4d08562ebc035407589160564220868d08fa1c9c46884a680df0cc42f4893b12220032036c557075e1a32035c4d5097612e420c879102ea134409d400b8016306402ccf311e8614c402c40699d6a2d542cd811e80cf00dc5a8405f80be01845a680659ac6334c4c74061800e2d4202fcb4d16a200b46ed82350e0e354437280611949017611a8b51035635dc6ba8b550eda1d443a5852d0dca32944af800100ba209422e85b915921b0c56b8ad30bea229400c405d9b6227845aa81ab02c6119c02e82c90136320c227879505b21134452850e80bb36c42da81ab03ee186416783110456131a02dc82501c1016642b83cf0029015e016800701ed0156003812e80a700b41668b4c80a31db400188d68093000c3b68412802b005400781ac802f005c5a8404781ae2d32022c00109ed010e00183ca808300b462e403d805a32a201bc02d179100d60018460805f00b44b94029805a032a012c32b1699008629680d71665005600a80ba8037366c5a880071ac60d1200ac19f001d004e41a8462801b1ddc0e4400380062d32005c9790d9600a2004c12500f9001600780051642002c0008276800b2d340028b55083a00242eb836f052100265aa836300161ddc5908001159216644a38b4d16aa10740028443052224641fc85df00120aa400a40098a5a2d340608009014a049420b877710622c84389897f136626fc344811d042a244431d80510a9e1fe2005cb8f169a00240ed89b9104a0014492893916aa244420e829110621782004c00f164200145a680c108860024418877700022b244928036801300245dd8b4d18d214b42cc844301822c845aa836307d62e3c005826f0e2626cc344800d024a00bc2be8837101e085448880cf067d00365aa8b4d083a250c2c0400b969a2d541f58c6916a20304221805301462d542cc8b4d083a0304656894302ae11b42e585d306c6290c29684431642002c042885f0042122c09a81d509de20dc6cb400b8b322d345aa841d018232b44a181570b96174c1b1852d16222ccc1f18127091d00262218b4d0182003c590800510621ddc000800905ce009401b4009801e00043bb88310b322d340608b210a5a002c0078599001200043bb8bff10620014006801b0fa61c5c01a827504e6245c4d98297002500d636d80010eee2ffc00486b9106211fc3468a07052e28243c3829f04ae00d2006c00f0b3214b45a68005121e0032005c94706ee26e45aa88b7001500de49c893b13722d5448885e10c2100d62d28826803714b45a6800d80021ddc0608b51006e104c0778b550017107409540098eee00044284005860600144588b4d164200d4418877700021eec3da8b510d72000400d80030c8e2ef423e8ac90f0e32a4407800b13661c644754005814a10442058407169a001434481d903b60024338800480131e545a88b21106222dc000801b000619dc5668b55002a361a002c303116200d441880010eee00144f4866f12e2143c227858716a100165a6800d001224445a68777106200f4002835c807b002448880350eee00045908831004e2b2401b880712fe1a3411c87bd00271e1c5a84009814a102c2038b4d0eee00045908831060610442078401116224e400989b313da279448a88b70012009c56482730b3214b42f6851d007a168414c811d16a200dc31d8ad710562b4c47085f4807b0004173852d159216642fe805711c22d4401b8ad710561992009c0a50606104420784010612101c4588b4d164200043bb893900821ddc00989ff0079004e3bb80010a5a00242dc80d7004e0474139863b11ce1b7c009885e80832d5400483c2807b1abc4a08c22806f2d44016c01b169900ae5b08b7d06b214ca013c001128d00963bb8001124a2c8417340218a5a055c68b80b309150076418877700022c845a88b4d0006006c5de8015159a2b2c49c893b08fa24443b0878f12fd00565de80010b02004644b893b05cd001e0088b4c80032d34000800580362d42000cddb1b362bfc5a68b510022358c1a280cb17e62c8402e8a0f1a96334c6a882bb177a229436586e51062003c5808ec915f62bc42db800116aa3acc56e892519c603c401187df000e366c6ed8aff169a2d440088d63068a032c5f98b2100ba0aec5078d4b0dca334c6a8800116aa338c01187df151e24940078add1d662ef43658b011d923d0c37586e7003a005457f8b0116a200045aa8add124a003c38f80050dd6366c6ed8b4d0022358c1a280cb17e62c8402e82bb141e352c3728cd319c6008c3ef8a8f13aa3acc5de88a510623b247a1802116a22bfc5a68bf316422ef400086e7003a366c6ed80111ac60d14065805d0576283c6a586e519a62d5467180230fbe2a3c49289d51d6622940078b011d923d0c57888f9089e0b4c07c838502360dc401b86890e2620ac40d874e804300845aa86890ec619843d9888f0a5a0b0c023821480432444430852f196608542a7854b08d2015426189b30e1e) (ReplayFast.packedGroup 5 0x3ad40088f31169a107477886cb1cf200b46ed80071ac606cc2148e650a1a2114764859b00062a3c67183b51aa2051c6a58213001608dc6948a490027366c011401196421db456d8010801700146cd8b2519a62d344528ce3005a376c005803b006e2c0c00b8014801700b46ed80071ac6338c1d98071141e352c3658e79164a002c6698053108a2d344c780410026000c01a801f80020122008c0010022011200ac6cb1cf22c946698053108a002c764859b1d6a1f540018007005a376c6b18ce3076601c45078d4b0082004c2618307185616c400686cb0dd62d545a680671aa22e3c389826f19a6358c6ed8e790a623d0c75a885707ae00541d18ccf1e62007c0fa8d29149239946748b5102b2338c54781e507fe11dc04488ff0f8e2e8200fcb5503d2007a01dc0031b661db419140359e62166c7648ddb1d6a01743ea84c318320c1c01a40178dca008a005cb2500862d345478ce3002600b4005818303460a8c01d852d000e358c02a8721164a1db479880411bb61b2c73c8005114a27a449884f11012334c75a806500a621146cd8a0f002e352c261806918320164615828503ea34a45248e65117a143c4b785b90c9e06ac02b4043969a02a2005cb250016074c346801e80830014778400b9262002c01dcb250186007e00281168017334c2968603164a1db43658b4d1cf2001445289e902a20c6427887990246338c02989d313b221ec00f88450a1e23e447e800b0b3216e457c849308b220543c0850b0161002e5a68a8f005a00144048eb5002614b400380651de2358c66983b5025e3cc46ed8e790c9e06ac1878d9b1a96015c02f82131a5e01a4005403598560162009cb250006004c010c76d000a229403140139062004c592802d00061db401080c30e2600d40f686e708fa13cc3c385b51625004e592876d0042030c5a680c1002600d42968baf106207b4373847d105a04b416a84bb19922f0201acb25005a009e3b68bbc802700b40018021002622945d78b250eda030c389881510362a4c2ab808d076216dc576847d093201ba010c003004e00d45a68825008614b43b68b2509e616645d780470c9e00840ba803b195a2e5423b8241071e09ac13683ad079a12940258977035e03540a28072806b2d340138003164a01445d7876d009e1a2c344806d08a614b430180350c06114c5d78b250eda2d341708ad700d62b140f5848b127237a201ac0350b322a5c656826d00d6122c25381590586058407f40358eda1a2c3448453006a004c4528acb158a28fc49c89ab1222143c0208498809f00b4592876d0e2609bc6568027003e22945d7807513f228dc2c08d870162))) (q (q (ReplayFast.packedGroup 4 0x1f4c7328133115e136200bc7770052005c5de802a80232d3415283ad14bd003e00780108057003c4454029801e0952013c00f0761008e00784f28043003c28140199592003a00bc18103521a2427e401581d60a145aa40138a5a02540a9836a8007000c5aa801e800f30ac003400b8eda000415040078b620162002c76d00020a52001c02d1bb6001c6698b4d00061db400b80010092001454780291aa2358c1da8ce3028e352c3658e791642014c42280410d0e3ad40088f3110621b940058023169a00b46718cd300521b946ed8013005a376c0038cd3169a000c00b88a50002012454780291aa2358c1da8ce3028e352c3658e791642014c42280411d6a004479884c300d2306400a802113d224c402c80191856056c14281ab03ea366c1ff40158006005c0088f31005a000402480410d9639e40038cd316421db402988451d6a376c5a68a8f005235446b183b519c6051c6a584c30a5a002c14980151d92166c11b8d2903ea292473282c11b3604cc1ff8d751aee07ec100804d004e022402d861b1591009e0b18467058211d40fb85950055008e6d8803101023b24652859b09860d841838c191856016435f823700461f2c589402387ee00cc05c8ba0802f00b45908026802b00b4590876d177a000c590804319a6000437280290092) (ReplayFast.packedGroup 3 0x843c38689007900165a8800316aa2cbc2cd802d1bb6366c00d80611ac6334c19c8a0f1a9600943b68eb5164200fc2a582d71b62002c09e8001005e007437281050fbe3544343800f0032001c3728db1005a376c3ea811f1d92046c002838519c60d42003c0071a522d340168ddb0006358c6718a8f00f205f43e781ab0692119c732801505ea0da4199401591ba2d32007cb21005a1db45de8003003a20c44128931127624e423e89110d7203d44578449030e0812003cb51164200bc01680610eda2ef40078d5110620004001854b1bb6366c00d8d6319a60ce45078d4b1d6a2d542dc8007002a046c01c8245070a)) (q (ReplayFast.packedGroup 2 0x2ef400b80210dd60ac4344852d116e08840578153002603cc05c8217043500065a8802d164224ec49c8911001a2d340028b51175e000c224893b16aa24c44128b2f1642030c3458b730012114c15c80010442004400e82270595000635d876d000220c432c802d0d29001e590876d004600b40008bbd0cb2) (ReplayFast.packedGroup 1 0xcb51003e01045a68b5100062d54597876d005a2c840028001004e3364003802f1062))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 559] = [0x804000800a0000880800050000000000008a4008000000010200080000000, 0x8a8000000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x804000800a0000880800050000000000008a4008000000010200080000000, 0x8a8000000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 559
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a0000880800050000000000008a4008000000010200080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804000800a0000880800050000000000008a4008000000010200080000000 (by simp)
  refine peel_all [31, 45, 52, 87, 98, 101, 103, 107, 156, 158, 175, 183, 187, 205, 207, 219, 234, 243] 0x804000800a0000880800050000000000008a4008000000010200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a8000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8a8000000000000000000000000 (by simp)
  refine peel_all [99, 101, 103, 107] 0x8a8000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
