import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1384181c4d9177a134a17ecb3512661b7c4c44271926609c2179cb0104de2db2178c93113150bbe364893313150bb65b7884910490ba65dd81ee85cf36e46e642e5939e264a14ccaf105310b6633b8276859f2da40f98bbd03d905ae7e9816b1fa90b2e78c83c31e350b2612d8126858f2e9409042c59dde3c02160cf6102c63d8a15dcff505750afe3f38b6c857b2dbc3678b35104905b60b68ffe857705b47fe42b995ee2bb45bf42b796522bdc4268b50856b16cc5be42b38d7e19d2158c38b179e0e32157cfa109ca3e8a152cfe90b6e3faa0b6cff902da3fea14fc93110d2219a143c92f050d0a6657d8b7e852b2ccc4fb8a6c850f24b40a741f383e62da2142c8f711f22dfa140caef15f22dfa13ec88d11d109ee2528bcf094d09e65b7878484ef24cc364867484eb13545ea84d684e724a44e3899084e324c40a7426f96d205ec2a7819084db05ec267426b96e609a656b8ac084cf0f041de815083db07b45b442659002092212fc8eb185e23ba12bcad715b20e1a126c9ff1402053a124c8fb11ea054a121ca9b11d108f6095812d02a108ee1a8834d028108e62178237810a03a20ddc913037508c6191832902a108be80d902a834b0694733422d834a3992115c1a51cc5089e0d28e60844b069472f410b821635f210fc10b1af5085e0858d78842b042c6bb4213821635d20c1c1831add08460c18d6c841f060c6b5420d830635a2105c1831acd06160c28d50841306146a74207830a3532102c1851a95080e0c28d488403002c6a041f5835233aa0f4c1a919d1079e0d48ce683cb06a467241dd831a33220cec19d197107660ce8cb6833f067c65541ab833e32a20c4cc9b0356062464641d7835632220e2cb650ecd070e5b0875683832d9432b41bf96c2191a0dec9290377271c4c441b786b605020dac1570d02247c33a41a59cb6000472e419183d22da20c7c11d004e048a0c5ca03140a053a0c3c68b16d506166a281591a8d060e6b18d6502fb05f45b441819aa62ee46aa410b9ae205746b941059a6234bc5d98d0681eb03d468d400b801634ac68d810b0016069c0d48d2b020a336c6758cfd001606a40c68d2b020a34b46898d151a0e33e467481b519b1042e6778bb119e1041668d8cd11752334a005c1b7020a06a467681a719be0694667819d197e042c0c18185030e062c0c0800b2052409c627400b801631720c0c18118d5062e0c78c74830f062c6414185830e324a0c1c1831945042e0c88cb0820b06a40d3818d033a067c6808d0319de33c46758cdb19ba33446658cb9195604140c48185191632346438c7b021631e2082cc9b020a32520dbc1a9034e063468b8d191a0e06cc67e8ceb19ba06d66648cc11746330a0d9cd0719de2ebc67841ab835631dc0aa8c788357061463d41a999c2056c67141a7831a0694666418d834e06a40c68189030a327464f8c97191632346438c7b021231e20d4c19f1959069e0ce8cba834b06940cf8191195d06960ce8cbc833f32940018ca6833b32cc0ab8cb48323060c0c68ca08307061c0c18c90830f062c0c38c808317063c0c58c72831f063c0c89027204a31320c8c00b18b5063e0c08c68831b060c0c48c8e8307061c0c18c7e830f062c0c38c708317062c0c690252046312a0c6c00b18b1062e0c08c668313060c0c28c7c8307061c0c18c6e830f061c0c49023204231220c4c00b18ad061e0c08c64830b060c6368185030e407c80e8c44830f002c6294185830231820c1c183030a408480f8c46830b002c62a418398c606065b18c5e80172d7c628400980122ffc005417f80122ff4005416d80122fec005416b80122fe4005416380122fb4005400780122f240054005800a2e3c003415d800a2e34003415b800a2e2c0034003800a2e24003400180022e1c001415980022e14001415780022e0c001415580022e04001415396ca2d845bd415196c62d7c5bc414f96c22d945bb414196be2d8c5ba413f80162d5c004413d969e002a09dcb47001504e65a2800a826f2c5400541298eee001a08dc771000d045e39e8002822b1ad400341138cd2001a088c665000d043e3318006821b18c4001410b8c56000a084c6290005041e001861b0001040e0018619000104060018617000103fe0018613000103f6306800881f7180400440f98bfe002207bc5fd001103962fd800881c3177400440dd8bb6002206dc5d9001103562b6800881a315ac00440cd8ad20022063c565001102c622d8008815f116400440ad85820012055c2bb000902a615c8004814f0adc00240a5856a0012051c2b3000902861578004813f09f4000409584f60002046c2790001022e13b8000810709c4004408184ce002203ec191000901ee0c6800480f3061c0024077830a001203ac15d000101ce0ac800080e3055c000406f82a60002036c0af000901a6056800480cf02ac002406581520012031c0a700090186052800480bf0284002405d813e001202dc07d00010166038800080af01b4000404f80ca0012021c063000900be02f800480570174002402980b60012013c0590009009602b8004804700ac00040218052000200fc027000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080130005) (q (ReplayFast.packedGroup 6 0x37b2005c00b1b8d11160058dc48883347c10541898882062467b444199e634320fad00303e9087e80081f48423400c8034209a002401a0cec19d1b5d07660ce8dac801706740058db0833f07646ca419d8882082410f8211033e06746af444183b2366221ec1d91b2d07d680281f482db3fdc0b642a59fce0a9221dcfe505490dee7f1837a886f3f841bd416b9f7a05aa215cfbb02d50d667dc835886a73edc1ac433f9f660cfa199cf51066508b67a7822c85833d3416083531eb50b061608f6888533c74212cf07083f3bcc20bcee5082b3b3c204ceb906cb0ce475242279cee089a10bce75042d0856739821486ab39bc1074339800e0d941aa8e6d067239f21aac3551d150d9674a8e96834b38f40d2420d9c760832102ce390409089671a81e4800f101411280071c660d947214007800e3942202ce1d07ff38241fdcdf307f337741facdcb07e736dc19dcda30427080c6c7420b9a6a075a101c34f0676084c1058d571a66080a19dc33b1b050d3e68e834799e634220d5cc87035508be64281aa83eb08bc0fa8347202107d60fa9018845f08bc1a78347201d0d3e0fa901682d705ac7e8834f1f8d05ae0b58fda86b30d647e7834f1f890d660b58fd8867f0cfc7e6834f1f850cfe0b58fd686670ccc1a98f5e86670b047b6422d845a0d4c7ae422d85823daa115c22b06a63d62115c2c11ecd089e113822b06723a12115c3551d25089e74a8e9e842f085c11383391d05089e1aa8e90842f3a5474e4215842a085c19c8e80842f0d5474742159d2a3a6a107c20f042a0ce473f421586aa3a32107ce951d3106960d2820f06ca392a107c0071cb10836116820d06ca3922106c0071cad0816115820506ca391a102c0071ca9079611381e506ca39120f2c0071ca507660ec8217033e356c10741d98676361a0ebc1d7042a08341028d5883af0cec6c241ab83ca0ccc19f81d90356075c1ac43f18002223c43343ef95aa2b6414984a882bf0564233816502bd080656a8200864f055c193430b89c60c2a03fc157010a0d2403f429f80020a7a15bc157056509de0ab82768013002415b43ed87662f541da43e98dbe06d21f3c3b7174e0ec21f1c98b18322642163cb6b0f7a30343dd419382ba138c0b881f702ce064a0adc2c7024902ce0ad80b287c31f945b643df8f722daa1eec7b716d50f6e3de8b6a87af1f8c5b643d38002219a0bfc17f0c090f464128b6e838b05f40e2427f800209fa1e6c09d16ca1a9a1e5c8c316e10f260ac815e82c7058c22f42f785ee2dc2016c155005907be0f78b6885eb0bd45b842c3800a0b0a1e2c15d032507ae0f58b6880d7000c0354235846a2db21d5c8bb16e10ea60bf8b42874f22fc5b843a195862dca1cfcac716e50e7655f8b7287331ed45b54397958a2dca103cac116e5079e0ab8674833f081c0cf8d391a6234bc099419f8732079c1cb819f1a1a33cc0f28333067e07640d5835903ae32145ca8c868733079c6838d0b033e0e5e67780bb19e10e564cf86cf13150e4e2e8817b03090e4606180c102810e0e5b4816f03ee07ca1c0c25b009a04721bfc9cf11dd0df6237814086b30d6464c42a5854a3fba1bdc2a51fd9079e0f38d24867f0cfc6624333866633521bccb6d0136096c1194377917a2dc21b9cb6b0fde1ee2195cecb06563b321b8ce050fe6381a1b7cf1912d23c6a1b5c1a908a61c6408f42f9831e0542053cb7105ee029c17c4367800a05421b2ce41035238fa1b1ce131c2a38147038df9178e37c21b0cecb11fa3b321afc7dd16d90d760748bad01cd0bfe0bd84d685f72dc417f8b9305f507c60f88b68863306a45b4855700a60642147c17716d1098e5688acd16fd080656c8293094107a65b9829916fe2b3456241dd851e138425241b3967a192a0d4c26316d1069e01881c8831b1e2c3c6814e830b155c18c418396d61ef460f87b8830301d404f81408217247c48d814e81eb04845d3812681e70efc1dd8b7c818b26346188988801706041ae810b030606746b0818503d20774005818d034e06a46a08d2f1a8633bc0d980f319de34bc66080c481e7332466e80f519de34bc0798cd081eb33ac66c8ce919fe344c07a8d2683bb077467c8201020a343a0f4c201020a07a46898d290016350a1aec33b1b1506066ce8d9b06ba06046c6435d833a3574108821f04130cec6c4419d84120d740f38d29033a07a468a435d9a7e079c6918d1b1a7a34c45da8d2e83cf06746888d0f0366067e0c48cf4833b06240ee8cfa8313079c1ae835f033a067c1ac818886bf0cfc663435d8666335a1accc9500aa325a003ce4d000e393a1aace87000a3a221a9cf5508a63d4a1a7cfbf061a3f021a3d00b02fe40320fad013001240520f4c1dd19fe07d419981a719b507760f48347067e07721a3c33319b10cfe6608cc301110cee6bf8b6f0f1d0ce673d82ad1cf108ce1198b6c866b05c40fb81f08667334404e8cd286633b1476c8edb1d963b3475f8bdf1d6d0cbe0a9815b02a10cb65b98ad5158d0ca600082cd051209fa193c9250cfe19d2192c32310060a12191c8071016092218fc341066e05420dbc357036d0c765b98afd13ee2afa18dc3ad01460eca18cc2ab099d0c564f789f1029d015602a8b688627138427181508623263c60d8990861b14fc5418b708617059c13d430989c6059c25243078546) (ReplayFast.packedGroup 6 0x3bb476a83e0833f16046d08b691b1a07fc0cf8da91b79146628d851888f314a423c422b8b0614a4115433f8a360cfa160c529058110f62c0843c844b14ac11240078b0214ac0d580071d8108562958214869f16040d5834f1c49085e295821688b714ac22d41d98b0207622d6c581033d080e0d58581040506762c0819c83cb160429581ab03c910a60d585810a5610a220ac581035610521a0c58103560d0219cc1ab0a56160419c420f83561604295820f1dcd0fee0d5858107f50fce2c081ab07e516ae0d58581069e387a19bc58103560cda109c5810356084a105c5810356082a082c5810356041219dc58103560cec6fd444b8016112a215c51b085505ae28d816a8877146c21d43598a360d621a9c51b06a511f62c1847c88f7160c23d422d8a5208b2199c5291e820cca2d4c5831ef1169e2c18f7a8b4b1b1c365814e8b471b1c365818a8b4305040db82a90759167e1b18dd91bc51676406880902a503b60778b9101d9166e4918925029d16662a7817703210f1e05c812281530f1c0548150879f0d0c13382b0865f3b2c1978ecc878f0f1c1e78b7c8b2f0b3416981408b2b2dcc580839c8b27107415845919a621c9469741d79de20b2c0eb458f96da17440bd82348b1b06ac2c08da1066d162e4e389928b13266c4c545878a363e6c2b3848308760d4c2c2c16d086e0aec2bf444594f229b2005c581088a002c0ff8d9e8017076400545839ede13b47b845819aa605a46aa451b8a362da22bfd00903e915f636b869f03cd03f626784d301fa13721f1c49d083a0f8a2bdc54d09f205422bccaff13ee2b222acc5590a9e29b22bbc2a3077a0f9a2bacd31026634ba208c41d082115ce5b989290add15c6018802c8adf2dcc58083a0830f061c34482b0856f1a7c15b456d94c2297c1ce437796e22a0c1bb422989aa08a426c42a785160a9a094c39902520f7a153c2a704fd10c64db843116e115ae01a802c8ad30c4c13a43e19dd63bfc78883e08acf0abc7d4456590d60f4a2b1cf951f4d15860b884e304e9157e29d8b7c8abb38143fd8e068ab716d40bf41d79df23c34791418996d60f7460e83de820b062408281d68aa715341898524845f021c25b41ab845e00fc0d5455181da00bc074454d810e0f0415841ff9b6607fc6da454982a212dc01b81d08a8f134c5e984d68a8b228c47645438412087a2a0c5d3074114fe6ed8de28a67280c29945399c0a1ffc703411b87ae046c1af45358552133a299c86f07a514c62ac8b6889bf16fc26f84d28a5b0b7416b81408a333e44157847f1f323ea428c452b9cd20a5c73545299e8610d47a244dd89be1372293ce051012381a28fc23d01d50e861cb8c4307410f8623b849b08f23cec23d822d0a3d05365b687ed07c1051e6988d2f028e05340a8452585520c0a291c54b16f914867938f3a80a30144265451f88fe3dec28c8f891f323ea228dcfc90ab23f2a28cc42b06a605b421b82090576087a26ec4dd16f9145e3f781528a2b1a040f3451389ba152c26b450f8cfa079a286c6a103cd142e5b685d102f60de2275c90b120e2dfa15fc25f09d502fe15f8b6c817b02f405f81408a132db4049823500d201940774507952a29c4536425d84ba07c2282c5d307390f863b183e08a070ab4280c959075913fe54a84fb94e629b20e8c1cb176e074227cc291077a0e3a27bcc2307a113ce436888307a513c622380b9082113be2338465028113b65038b7289d705ec2e8839311de23ac1568559099d13a643883d2857f1a643f782bf18420f5a273c5b7072d13962eb839c89b706a41e842e996d20ba40f6446d8b6e081a1bec46d06f9097612a825d16f9133625e84b7010e0ac2265c031017e065c01644c996e200d425944c7908e20b41e844bd83ee07ec13343c984a60f420bac175079112e60e38bbf039112de0fb81fb02a112ce5b882930a7a0bda01dc03b03f607320d1cb7315a627b410340338066068c01644b18daa079a170c2e105c6050224ec431134e2dc224dc2cb1e4d03c60788ba101d5126604380ec892f3e047cb422b9eea3d2411544959e3e3cca249cef51e1d122677a8f0888833b447734429800e3aea212cea71d750d567538ec0844b08941aa441f9c16387a20bce0b1c49105619d8df48813377c6fa44059bbe37ea19bc3371b99080e1018daa87ff36446d543fb840636921fccd911b490fd61b284291e690d9619c84251e410ce619c841f1e150ce619c84171ded0ce610784151dd1083e0f284091da5079600383651d79001e19c81e5041e001c738433986723aa20f2c3f303ca101471b43f3869e0ffc710434f86820fec706434186760fe46fb433b86760fd46f0433b866e0fcc6e7433784260cec6dd42138406084c6d342038416080c6c9432f8682240c4868337065d0ace497867d02ae1a8415942d982ae1a5416c434790aa1aba152cb3d0eb106260c4844083af062468f81d7069e34da105c18904160d1c690416b82d60a9221dc16b087510ae215843a89073e7c7d744819f3e3eb223fcf9d1f5911f67be8f8e88f73df47c644799e7e0cca23bcf171e5911d678a8f2c88e73c5c79544719e2a3caa235ceef1e0511a67638edc88c73b2476e445f9d8e3b7a22ecec91dbd116e1138eb2834b38ac0d244599c5a069222bce031c2d11567008e16889b380c70c444b9bae))) (q (q (ReplayFast.packedGroup 6 0x164408242e79b920b9a19dcdc90b220cea005cdc9001637546f6416d8d3605b215dc69b05751aee31c8eea8d7337246e943259b9237420c1c6391dd900d60c1803484cb0c9413282848a2f1fb428b464b933e2cdc367898a806b0f7c16385b70c9500b601a802c8d6f05a41cc46b5966e0e52107c99f166e1b3c2c540db8942036c25241e59b9218e42c881e508821a7410745858d3610ec2c24321804a0c822fbcb73123a068a2e7c5d10bed16fe2df85cf0c5d105e20b82048d6700f435746b196e62b5410346af82ca1ab629e81c88d57009c02782ce8d532dc429e82f48d4f2dcc48e86248d3b184475b469b9fe2174c7f9444b9b92374c22546999bfe0d8a34bc1a907a11a565b985b708da31041cb46938fe6092c5b6469183362da20bac16502e9167e5b68df11bfa167a347c04f02a11a3620f8224876b0ed45d583b6893f0a4c24f468b9c0a091c7034687810e10bc07642138b22346c2ba82128c9b053c2c483d2826f164409b85b08b2333bc05d8cf0879b37946fc864c868f0b5c761420b828202641d64137841604142c88d1a822b04543e68137079a2c341a38b128d0b027413b4661825a19822dcc5d10b710b0e2f7826705860542341c3c101220fb2182cb71052612cc18282f485870c4c161467f88a623aa04acb7105120aa417b8095075919ee765831f1d9919e604d86708cef08147078e228ceb0d140a0407b80f60542339c1650b2d19c61d68be1075d19be1338577076602440a8437386aa0caa094c373025119b60b284a08cd70e1c033838e82f300940e6415f82f2057a102c63b0409089e31d8226844b18ec112420d8c76083222cc63b08b1069631d81a483cb18ec0f244298c7610a2107c63b041d063e223834301360fb40c782668a3f01e428f46698d8a26944c946678282059433146658ba2024c1d8466389de0c4c13d429b8112079a146c345053609fa061c9f7153629b2016c0c3009a00b2117c38f07160a341174661806e03c232fc3b700c20eb232ec5d3073d196e1a1834b131509a65b9891d04d1195e5b98b3512520e7229fce1306c60dc429f46518a4e2daa327cecb121a3b32326ce111bb21022325c1690941192659a86e1037901de03b84d88c8f094c1cc45f782f617da2aecb2f0ab9191636f818c8c872cbc139464186960e7231fc5b7073d18f604d8447075918ee71882531c5d06760ce8da11b5118e6771834b1dc118de5b58ad70d1205a441983988c6b1b240da46338e4e1ca40a940ad8b6e0e7a051c41d02b5028605080a3071902ae05680ab071908de0a080bd046d0a7614e827e8c631b5436c814e8c5f07f40fc8b7c8bff29b461245ed888e063a0c2c1850aae0aac5f784d08b5336341ff8dbd1b7e07fc6cf83f88b4f042c2ff41298252054a23ec0bb04e226221b7cf231e4a0dbc782848888af3e9c1ac432b9daa0cac2e1444d88ae11347028e071bfa37c45e38dee88f7266c48e899286371b5436c818a84bb2da41df83bb097a097217cc1b7088e0c6c17c447988f211f2199c33308f90856199847a840b081410a41d983b237020cec19d1b8511f62d3847c87eb169c7c542c185823c7c79c4227845614ac0d5858107e9085e10b852b044e3ad21a6c2171d610b5e10b8eae85830b042d4422d9e7a08b2153c2d7069a0a9a2eec8330bb916662db85ec834306842cc45038ba6140a263c4c716dd18b634084b080670b540194619809a18622e0c92b0b8118ae33c869503cd0d5e232835705520ca227bc4f716dd0ffe21e83fe8c530d0c22182ab0769189e04781228c4b2b5c1cb462396020e5a310c27f0281187e79d822c84d72dcc502826a8adf2dcc48b8ad70add0e861d08b728c3b048c5cc81248c3711e423d4619816e065c2b8461784260cdc17381ff1b3d18362d48f3705810dae306836a8a433c44290822c8c2b21cc1e9461386c22dc2308cecb17be3b3224ac4950455183e7c385868c1b014c5b4460b96762dba304c30d14d9052e351850e828b13740a2814b0625181e5b68def06e237e470745b19a0e16c219ac33516d118160de8c1504e5180e4c88c15131118060c583d2814b133c05284d68b13249c495814e863324ac35181e6851f0a3c18c43639c2a0d8c6f78df88abb24742c445398aba14e40a945ff933e262a2cece050b3a381a2fec28b01e217ee05a80b7028117b656b85ec8bf3169c7c443a9906a2a1c1d445f78a9e133a2fac6e10dbe053a2f9c291071117c608e8bad023d0e261c78ba1071117be14881508bdb0a4c217838e82b712744c540498092056a2f5cad5159117a65b481ef173207c22f3c6cf134a262a040c08101e5179612780f28bc7096c0c845e1809e00bc0e645df87a206a40f9429f91060a7a2eec837006e03aa2edc1690399176641888370395175604d811e8b9b0af40d481ec8b97059c27184aa8b93048402f811c8b8f1b8413845c58b76063c18d81508b873adc76a8ed706c23a8c21245c18dae14322decaff073916ee0958091024503a6074806301d516e604d83ac80f3072403c81ca8aff04bc0988b7c886b02b40a8407f813201fa215cf9108fe10ac0b685191f323ea41a9843705762ccc2bf4311883a10d418845b18aea082a2d7c38517c20e1a2c1c9cf0dba2622294c49d08a60f944c8451b96d205c40fb81ee87c3146c29485831db6) (ReplayFast.packedGroup 6 0xf22057c03516de2dcc38f8b6b029a27dc50184ed15ae15040d18b690a96155418380af095e1cc436080b9088e037404e83e90319037630e83ed047a04bc09880dd0abe0c22057cb6916e62dac5b7814d13ee13b401a8ad70a820c1c0d1830302fe00d45b78b730e3e2da45b5814d13ee2b5c2a084ed0606138c18381a30d8202bc05c8447047a03dc07d80f901ca12b425080370c6e03aa0bfc6c1015e111c29d842304a2197c256817f096e00dc24781c681fb198413340af860e15545de854b088e02e41f384df09a61c742bf84ad006e011c03580f5015e096407e43738916123c1b3c1cf1722073217ac25303a1067e0cf832481b73b5c35d40cd8d86212437f403596de2cdc5b881a316de2dac5b9814d15ae150450189f709da27b41d0853d084200f437e82f5019a00f429e830916d61a440c68b6902ae1a042aa83070b2e1acc0b28253049e094425280db039a00d45be84af03b612dc38e83670872100436a85ba86cf1a440c68b69007614540a8809d0f9a1a4c26d858e86cb08f430e432f8ce600ea195c4b70399068e5b78b6b166e068c38d86df0dc20bee5b9818b029907962fc85188347386c6c685ad033a1ae46ec8de716d62dbc35a852b0b520c946f186991c4e0834683844b089a069459b8f2f1f622dc4751845b05ae068c29e8315061207946f883731a3615d41b28409079a388c1028eab06623b140c1845d08d62dcc7ee814d13ee3e4436c86bb06560bec1b3432b9daa0cac19782250a4e107a214c08901d90dce59b858283cb07945b78b3716d62dcc0a686a714061f6c1f4818c862b13b40a641a396de2cdc0d141e59b1a16b40ce844b0d7237646f3844d1bde37f45b58b6d06e2384c22c8b6f0d6a14ac2d483251bc6181c714820d042e341c59b8f2f1e0a14c47d88e1b1c4608141a681e50e360c5436e8f7f1a3615d41b28409083e089475683311d8a060c22e846b06e6155c5b443739d6e0d8475f872d0d763bfc7888b691b4211dc24d81ff0c36187c21485f908821b343068f850b0e3f720f2cd8d0b5a067435c8dd91bce37bc6fe8b6b16da0dc47098b6f0d6a14ac2d483251bc6181c714820d1c36388c102834d0896113422c82171a0e2cdc7978f051f623a8c75583311d8a060c22e846b03ca2dbc59b85f683cb3dfc15785831a3615d41b28409083e08941b986bb1dfe3c4423b849b0c36187c2fc848116d236840ff81e50d9a18347c28f9b0b0e159c7ef83530af205ac7c8816d1f2a08447d386e503e91cd63938e0e86031084180473396d236840ff81e48ad705042cb856a8e1711c4788870a86f727b422242bb82d60cfc0b6837b04220aec0fa46d99efe0abc36c45a788722df2081c1030b4d1cc62548bb7094505d60ca81748e5f04b40fd806a8c5b1a7c316472d86c23b52395cc2707a11ca637f8c26829b2dcc5988638817f02fc0a681528e4f0dc46f84633800a18ca35bc88b0d6d1c9604d825b0be10d9e75b8ebe84973814703859d0496091c1b346cb83f21b2a0e0c05503810dce751837316e11c8e15686708ddf36345b48da103fe1bba2e1c6bb0c22170a390c5f50ab91c7e598853113da111238ec4b70c5e10e432f431594f21c6c36f86e1062a1baa38dc99b13151bb622386ec8e330d0c07983ec8e2308b438446ad807a1ab2386c34301e60eda0a4c14902891c2e793861b0c3e1c262fc842a895b12bc25684e30db51c16713820c8e031f6c1d046ff90660f4237ecb71007a1a6a37dcdbd0649082e0db820a8df31a042be46f79daa1aea37ac0bb0ab90c5e2a4823d0d8d0c3e2bf861c82b71a6c0ad82f685f70c3c18b82fa8ddf0fe417346c9807e00f41d545a78d92169a376c09707591bae6138a6c8dd30b9c6f246e785ce1022372c33f01a30dec15d40c7818e03440e742b985722b221f0cf051bfa14fc713820d05ae37e470784631d86388c76c820503063aac2358ebf07c11b667828eff0db11b8e71182048db70edc32f84348db33c4423b849b0c36187c23f85f91f323ea436bc3530b090e0604d838087e70fcc11240c18182025c08e46d393ca2a6c61384448da317d40dd46cd9df63c341658f228d832cdc36e89cf0d811b2e12781ca8d8f024430e4591811e04ac16443dd87be0f741298590864720b41ef4265864609922bccad70af11b1604d85f08d83266c4c946bf8d4218b235ec42508811ade48185808d372dc421082f68c772cbc134463996e62b5c103456591061592275cecb09d63b3230bc4a9094a16dc35b460f96de1e121acc3590b09150e23885430c3611fa107c913041d150e75b8ead06623afc0c185c31dfa150a22bc4570b09150e78886bb1e4e3be42a145b1885211022c8c169039d16064768c0711e1150e786861f1e4617e43068f991f0a3ea47ca843b1f4e05b41ac8543086f10dc15d452b8b2216c21b2cdc90b22185a115c69b0c1d089e31c85911b92089a0d5c6390b22372431d822b0a5606ac2c083651e6510ae34d842a8b0f1a6c2c343e18c721a6c1f0458d9b9216442c645198d361462220c6390881001e6e485910c76001a1a7c5911b920d3a235c63908d50b1631c82c48407164410144298b22372421444158b22372420a43418b2237241a043398c7237242c8863b06710fee2c883fa87e716446e483f28b5716446e485aa866f16446e48336820b)) (q (ReplayFast.packedGroup 6 0x20cc2a8402f96d62cd45b483eb081a063c11086dd0332090c26d85dd009e00bc01385d909fa0ba2121cb69031e06642888028844700540d484db09ee094c293422184b617b20c7cb6b16d20fdc1f58403081a1d340c785d108060fac1fb82d116e211bc3a68b350dba08844e7847b16d2066411185b70af5088e2378b350dba0b445b882db139e11ec1f583cf00b20b840ac82e30302099c5b584c716d20fdc2018223012605443a385c5125209c41da8655055a090a0c7c09b04b618740c78b6903322cd448e87450c4218e431284ed0a9e182c034805f160208d20c7c18f04ce16dc1c5838f00c617ba0c7cb690136187412d8199166a0a0412d8929031d0a062e28207072e13b42eb854f031e182c58080690b1d088e4e78b3507720ecc156892905ca0e5c4cb89a305e60a0402a88f911dd088659a86dd139e11ec1338b690442088c1d989290e951d365b4819903ee2da42a785e88e9715342bd81510d2a0c3c3a3c5d1060d11be5b4874708de05d23a4c78d09a91d1e20682e100fd1d162e986a68e73099c1da45b9855a22342dc42b984c60ae2114c313045209d41518173047917b604d85ec89ab2dcc39c89ed0d1d12664f686b088b311645b8443596de1e1203dc1f1005201ea032c5c516e50176032805d04690526148873080f300f403c404b809607b20a2c49102ce123c1c4866b0869050e0a2814902860c4a055c12b0931028605580a109a9128e20e8085070d0e9e60183a685170a2c251455f8abe2dba3a1c2ad09a11cee4fb873a805307c401481908e831b744e780c483d72efc0f5473f87820e2a1cacb3507291cf62de8b6c80ef13b44fb80768e772cbc54d85fe8e732b545b9473788a6111c4c6407780ee133a150c2a102a100e601c812d01d502be24d861f1f223dfc2fc8f9909060abc057414d829a2daa39ac3530dc51cb622989c707651cae044839884fb271c13e429f853e145a394c9a516e11c9e2fd8141009a03d211fcb69096e05440b885e881e305ec12d823e80f301e4078471d896e07c2389c05511d11bfe37086df04991bf62c186f98f161e3413840f1847a03c2126c24d029e09c41f84395923a0e52372c1f7096e08f436dc08701d905be0fb816f03e1049609581248db3021407646b583ee07ec25b82a30d691b5e5b788330b991b565b6884906bd09ce4d2827307cd0dae1b583d0886710cc31b46c780ce01741d9405f80da017c1d9453f9bc6167c6ff853e8d8b271c44a88e881670f04048812b01651aee2e883b8836f06dc2dc41cf861a2a040e746b981220fb4036811e8d6b1b6c1814353826e10f46d486fb1bca0cec0a68b6a84133ea41a982088d2f2dcc59a891d040d182e5b481f1014a12da07cc34101f1161609586c6887737c40e344379d421192104c43b0b0a10dc30582088d1f2dcc1388b2f040d19ce04e871302390de65b6816f06f116f62de8b728cbf074403c868e863b2dcc59789290639193e13383888c8f13bc18146378a76156a26cc30d0a5e030a200cf9108010a8618982a109b118ce0bd8b6c8467025c119462796e62cd4134462596e62b5c2e246238c462dca310c62516e5158e7c882af0ac518660ff86fa8c03014c12d86008a8f05c427185468c03113c36240af9e0a1b3424d860d045a02ba10fcdd91bc6087c5b545c5872e310410345ab8256189a29cc0b904b6026c22385c488bf3adc234845f1d963b343278ec312060b5c29c85a99c1e0832066c105026e346c0668d068b4b280c0c6416d85ae05b22afc6c3069d0f8670d83e08a672dcc59a86a68427341c109452b802a149e00980170a91146676c81828a2b0ab447444df8d1a0dc45b5448b96d6105424540fb866603ea256c3611d45122e1b8868c88d707442ed864688cb3adc1b086bc88b716941a743c3928a0d0c1e183ec824b02440924417966a0b9207cc4170e4e03e2180c03d0601112e15688950c790b9636e82e4884b0d34761421f880a053205ac0b508950826104821e867f181c37141f5820a0fe20b6cec302d73b641d140db8dee036c32784250b3a1a32068cf871f2a3eac1a9816b02da07d4068833f055e3e9a22ccea106a9112e04b81248883011c18944238c32188220fc09b0c390d561aa83610ded10061fa8f99055e3ea424186d6845f10bc11741078202041c300410381fe040a10bc459042d06960d2821687bb116422d4211834a116a0b6c16d042108260b682088307060c23543cd83063bfa1d1c1831df907660ec86b8833b067435c420d9c520832192cdbf064906260c483dc87431bfc5b7434f8e522dba187c4ed08d903360668b6e8613247c37c42e78e562dba15bc67d056d0a3605d869685070a0c14642a788ca0a9a0d0c1a116d10aee4918532838705a40e1422b9336162a112c57f078d01260968048840b34c46978633028d00b6169802c83772cdc0dd4195832e06540a041c78b560892016c1970059068e70d86e282ff383c20b414d8e6a0f3207dc3f5045503e61a7820481cb0b9c20240e1965e03764cd8990815f17e47c28f991f2a3ea47d38353057500d65b58b6f034600d45b9814d0e3e2b5c2a084ed140627dc50280af17ca2da42a58555060e037401a86c116dd037605c80dd0612138c0c9853b0e620c0c07083a3061d0376598823d0c3a02440a8804701ea06a40f085490bea) (ReplayFast.packedGroup 6 0x30dc103406f810e02ca036c251086501a6499857c80c706a4339405185ba014202fc9190d7d01662d3870c805f17441d740118f1a06343c5810b0c2900362068b69001a00445b8802f00fd013e499850e805f0b4c2cb84ef02e9009e2db820117de127a008c5d116d200bc0068011081a08841fb841f04b6026c08e805316e62dbc02a83810806009c034804f00b200445b4840d07ee096c04d811d00a601542018a9b0d8a130c1d6405982f60c4c277815700b214c426882a3047e1a4202cc4ed165e29b43c5878d031a09c42dc8545020d013e110841f04b6026c08e80530f0a05d45978055070201a40278a9b089627dc061878b0d8a23a447688a305f226044c188f511f61e341f8815d06f2054c0a7862b16d5013e041806900a6015404d874702f60c4c0a884b70a260c0c13a824502ce0ab4298855503c623a439680b116fa14ec1b34027813603c2008cb7316de00bc0088b2f13ee008c36e802701861e2c53e878d04e20b944cb802116d5009e4e88a990011008e54984fa8043131c15c401f81c60722008c01116de1e3a008cb7316de2cdc008899b123a0b92008c435001a103403f801100422da45b78b3702f617441fb83eb0806057c037854d09de05043a38513011a022c29284cf09c60dcc2aa8549071e09442f24011801a10345b78011003e008c000807f02be0502011c78d081600345b48b6f166e100c1f583f70022007c5b980230dba273c23d804f0aaa152c03882cf0f16063412a84db02be09c40ab8253028211b431b808b004d013e5b4840307ee2dcc5b78b3707d61b744e7847b02f601bc0f7402781e60e3a011cb6f0f0a2da42768a0316de1b744e78b3708f617440af8023059e009c0c584db02ae094c0a0852b0aa5009e07f818c80232da45b786dd08060fdc59b8b7307d6004436e89cf166e11ec03840238e8e12dc2a64011859e06a426d84f705e900360178b6907ee0fac201840d001a0554011801f00420b4c5b8838100222dbc5b58a9b166e1e2c4e786dd16e627dc00484ff098e088a008cb6f166e1b740088b6916de01b40388b7280230b3c0d484db09ee094c0e8400d96e600bc006808d013e0b345b8808b07ee0fac201840d00b22da40088001001e009c2e88b6f009e017c0c680890b82018c2584071966e01be25e854d096e1d1c27c82a3076a24a4187406d96d20e040aa878b02161b02033cf7f03c901665b785d1165e2da402c860900220004007804f0f161e340c680890bea09c40f3809d0b421aec2e0895d00ce0884189863f0c8212ac398806f028209fc19482e106f62dc2031c09d0b41009e110841f0136009a02fc929036d01662988a9b0ba209b2027cb2f00022da40278b6b16d204b4597800f0136009c12b8207073e24a42eb863c809f107c4e780ed0cd224cc0c6402793ee174435d864700da0c4a006c02f16d20fdc1f58403081a2dcc013805f004e100c5b9802f16de2cdc5b58b6907ee0fac36e84c7001a01640a08181009e01bc039815901122dbc59b8b6b0f1a09c429e82010b8a1a3c1cb87470316175c2e086c702a212dc0c982470311013e5b8806f00e201cc0ac80590302022459b8b690f1a1d2413886c102f20e7423684f90272128414b8375009e25642e0864c809f2cdc0ac878d04e213943c28b690d8e0ecc0a884b7009d00365b7840316e62dac1fb83eb00fa00340ab821b0485017e04d825b023a187402a805300be2da412d809b16e62dbc5b5808900b2018c0a0818102b201cc038806f0f1a1d240b789f714aa1d1c2e8823f062615542a58151096e0c0c1e282ad048e091412088e90e5a02c45be853b094e16dc0c4405f96de2dac3c682810d221e343c5800d00ea01c4037874905a21e14348878b0f1a09c459b8b6913ee280c52a818b0e8e17d42e88513031e188456b81b50d02140c3ed895d11d208d402f897700f609741e142d18c4e05bc00c83ce850305040ab824284bb0a5c01a416f96d2189c34785b709f205440b785310dd60c3433141398d1e2b441388b370d8211b41ce86dd061a14dc29d86eb0a6204e412e838f091a09d454982b91382088a0bcc08913ee062c3a385c109621744363809d0a26054433183ed0ac205e40c9424383162cdc3c5818d04e21a3c1ce84e504ae0a5c1e982ad12b2082a111c2710d1e264c4cb826284372dbc3c6407d96de009c5b98b6b028206043c68b6f0806056426a827100de01c40398b3716d20fdc1f5840d0f0a01f44fb818b0e8e174428982e5031e266c4cf86bf16e203b429e805f043501f6017815909aa01bc038807316d20fac31383cf003200740c9821900fa01ec13d8531061a1baa10dc4b706cd063e1e782b10ac2064c18581798aaa090429d80f2809f01bc038807304360f142468366804f100c5b9802f16d20fdc1f5840d0442009c5b786dd166e2dac5b4808900b205040c0815900e601c40378b73009e27dc50183930ba2088c4e780290d5614c42ee82e70f1a063413885c10962027438785150759013e5b78b3716d2088c01485310dd617fc18685e103f617740bc85de804f2dbc59b8b6b0f1a1e2c138802702ae02640c5818d0d1e0e742728257052e0f4c1568500804f2dbc36e8b3716d6013c307869116d207ec0a0807100de177c0128027039a03bc172853d0e5100be5b78b7316d205ec017404f84a6)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c354438989be10ea1c3c0f904790e161de85f286df124c1b742c9808e0b221c0cb6f0f190b8659a82e083d72da42ab817b06e6096c02981ea843f3684058800b033e37a42268d07026e1bbc6f286990e0a085c23481831db23b0c1a6821f0dc50df678281d6840b1a340e3865104090526778849302910de605e86d88227044c474433196e6062c19843758b861bda1b9cb6900a6155c17341d9855607621b5cb6f0f090da61ec83d50c5d0d8e45588ea86b32dcc3138c410a6505ce0b984e309a50d560af81408247111c091435384ce054415183b6867b2dcc48b8620866f07ac0c842098bf20822119c5d3160208ca198c63b16e5068e12d81a281ff040407f818c865b1384271823d088e03d42dd844085df2694177432988a614a430180ec85f31174231869d1d850bd609b83f881bf037c07a42f38d9e0e82173cb6902f6178a0e5c01d002e193a071c66b070e12dc07181ca8347181c0d141d9813a1a8c227867081d71b7c37081d881d303ac074865e85c7177439580ec85c317d40de42df96e62cc41ce42dd96de212417342db9bfa384a16ac3430e710b464cf82b98d121c0a0a6c4c102990ace54d86ea849b0bf412641638872058a089c11311e10a065b481770aae064213fc98d186a262a13dcdd90119065e0cb8b72815b174c05642058d160812136c2710bcd00965b481fb03a20094167426384c601c212eca0503160a1c286425784aa2dac159818a84ab16dc038424796e210bc01e84b284873dfc2fc404b96d207ec02542358b6e1502115cb370e8108a630f860d06661002111c0870e7d036e75f86f701b63b32110cdd916d637e42028df1019b033437742099f321204104421b86160624100c01b01cd079e05c80bb131107965b481f1173a07ca0ecc14f111a19320e9c16508ce12920cbc9ed032d07260958686837f2dac56b868907bd06de20e83ce836b0a442708616832f2b54038418f883a039a0c4c30b023906062db862282f3011c07a4175800a12da0b7c1f702ce074a0accb69032e096c026838282ab11842b44153820203fc0c6414d898a064206dc6f701b6240c765414985963c8a0a3cb7313da0cb209cc9890c06264405d849d01cd04760a883130291002654f80088217273c23d410780aa146a077c52f0615039e11e86db02a100264ec800881af2dc41d383ca819f05ec014406f96e20b54264406b89ca09c45b9403396d201ac1a5856d16e600cc18e8b01074a039c5b6403380d60d2c2b685d314be309c236834906860d1401987850a5e3684058800b16d207fc6c685ad1b521bec6f4844d0d221e343c580cf172200c401e837d02822dc475085e71a0e04dc3778de51bfe0d8c1ee806f00d60d0c03a8b7280df346c2ba833b029a083416b806f0522035c336406f8aea0d0c1a585e71a0e14bc1a48345028205941b3837d1e0a2dcc79780f905963bc40ff8d8d02a2041c372806f012211f42298e1b0ce21b8c75583311d8a0e8c22e8f11058a11dc793861f08f22dac7ee83431e5e0d2c35886931efe09ec6ec8e070bf20d04346835503ae18347c28f9b0906159c1ac84bb0ac5039e23085ce81af1ac45b540cf80d60d0c5b98075184e2da43c28a5f0a5e1a4407c803300d60d2c236856d0ba611845b586b1019e3dfc6d080b103fe36342d68da90df637a46ec853f1e0a3f745b983431e5e0b2c778800b089a1e343c58d1b0aea0414377821f041a085c0738c2716d21e1452f852f0d2203e4019806b069611b42b685d308c22dac35880cf06920d141338291060e0e1433684a90b7a05042fd84f516da01342b883810136096c164851d0a22114421f81ed01ae156c31740e782a208f4043806f012216bc34982931c0e2dc475085e705ae341c07780e70682023405d847d04a63aac1b58e1b06623b1434683a308ba0d542328f11058a075c24484771e4e08b430684950c360abc2fc8f8709023e6c2b3849708ad033e1a4834b068a0da41f180a30a5219b405d81410b0a0e040a88b6d0b7a0c1a035c78516d21a4429780f90066099c52f8a530f1a1e2c085878516d21a4429780f90066297c3c6878b184e01ac1388b7280d7099c236857b0be60f8c067852900d5042e06a857b0be60e2424e842f0a920a5c1d586c9097205a40b28b6b047a01bc2fe869310661bc41ed410787c6028c29480bb062d03562db868e80d716140a8403396d2011c096878516d2005c5b58b730d2214bc0fd836702ca376423080f9028e14ac1658ef114be1e343c58c2700d60d141a183491e5e050406a8c270f1a1e2c1388a5f0d623dfc7ee8da101622da43c281ff1b1a16b46d486fb1bd214fc005844d1c361c1410b8de304a61a440d4828d04b60f2415e857100662db46f786070dba341c16f851d1d420dc42de85951bf21b8c68d82d708be0fcc7c88f05058a0abc2a140d580ea1c9a035c03716d207ec035827108da093c12882cf03520f242fa8261020e0a5c1c480f3067a03545b888710e61041e1e982ad0bea1bfc446850506060f9c1dd84dc81f3059c0fb836681e32dcc2cd863881670f445b481a900a6066c0c840b183b236cc0ce85ad1b1a2f0c6da404196e201040df409f825608a2046c0f916d5022e19b835281070cdc39a407f831a2dba03ec45b16dd01ee07f818c80eb2cc437e4073922608aa038cb73073e) (ReplayFast.packedGroup 6 0xdc40bf8dd90dcd06865b981a5126224cc0c6410f821e2dca00fc01f1d59065e2d88488830f268c1d04175807a03e4149838a82672cdc4f68271026505b668382f50dce08120b4cb71007a10bc149824717ae1aa206dc2cb1e0a3bc47518d0701b60df430680d1092a12242ba8732829f37bc3738da107f504462c48110827f1ecc18c413d8dd236841fd413585c60542099c50705ca265c4bd82990bd5045e59a827113150446315814e821f2cc40cb401f803e1a32069c0d306e216a2069c6e901a5042625a873081af0a5c14980d682071b3c59a82d081bf151c15040d39be237e400f820c81973aac02040b18e2e346a053cb350c09018e2e883ac80bb05ec137871f066d0166598891d0af101061e183a2805f2dcc2cd8624803f3764373400b966e002c4cf86cf00aa043400f834b0082262c229840700c618d4198401f8016007c38a870f0c6a02c200fc19b003e002c4cf86cf0352015439b8b7306b214cc313847b0ba6254c276802f0d6a0b3a00fc01f0696002c1a1864a80830d2c4c98b3516e5007e5b8800b003e010438a8421133e1b3c59b898c808301540d4805d003f002c00f87150e1e18d4058401f8d9e002c4cf805903520154065801f081a03d40538109038219640d980410f25007e59b800b003d032e005899f0d9e2cdc39b869116e200f40d48055019600b406084f1081e1e142e4806e8197002c59b801e81632cdc4cf86cf1326246c0c640a78d9e20cc099406f96e214f405382f7051205040b2832a80b3044408782b8805f06a404885f0803f267c367898b0206246c0c6400b8d9e007c5b98b3501be002c218865a80172dc400f834b00aa06a45b98b3500de3ec4751805906920d140ca83431e5e2f8477886cf1316180c4d489991b42002c0ff87151a360ecc6d486fb0162113409e8453034a0a4c7bf8b73166a3f7416581a900aa0abc6ec853f1bc60f744e388e5119a3c1406581f903fa0b9c04d8555005e0a8c25f84af096e1cc408b80d281973adc7668b6d1bde11a41b888451bf20b140f485a908e204fc30d80cb1e223c9c30f81010e11037e5b98b3506960d0c2f340cb91ca13ac06540d38b6a0ad2037c1a100de0f5202cc01f06920d140ca81a900aa0b3a00fc01f01be10645b8805916e61b3c59a82d080b3007c06f841b08260f94069805881bf2dcc06f801f08621b3c59a82f105de01fa06fcb37003e2dc4216842700b210c4367827f131a114c069c1f703f616fc33740cb9d6e05b202ec0d301bd016602a81a90d220b3a00fcb3700aa032c087801f16e204d40b484bd0b6e06a441985b50b660ac40c38059109215cc094834f02e901662d985b516e61b3c0d4805516da17445b684bd03f207f40bd833700ba155425b82a305a201641394169833606a41674135844604d427c84b6826b066c0d48055059d047e2ed83da81b31b2c12880f2803f032c06c8833097a047c2db8bbf0a7a0ac40c3839902d21e5400f411f85260e3a08bc091026a10fc08f40d9835201541678690819720cc0658b7107b2036425e82c9071903660cd81a900aa0b3a065cb73035220cc02a83df011204341f1822f0b6e0e6408b82710196036410380f503161c3c25843e3833606a402a82ce87bf0f7c25e82b087bf06a402a819b059d007e01e801e845f12f411743d9934a1b3c0d4805501121c0c06580d90e0e03d21a7c6b908a210fc31742c98522133211ec063069d023e047812b024d005600b8015047a02e4164436f934a09c420b42d192520dba104c91d159104ce09982d082933be424981491e5208b410a82088227223c089419f9c362da40ff819f0dd208841dd42b990660ae21b2c44706c90dbe4d2858a82930dbc0a443d5869219d214ec14104760a721e6c67b0c25060e28c83cd03050f4e15585d1089e19e21d1c16b07460f3634e8ebe8487090c215432188920122021c04306410c9604385ae82f304b40bc4137826e0c946d082f4866f0cdc5b443bb9bb22dac33b83bb06e237c437343cb8aaa148a1e2c53d08d50ce60ff86fa842327044cb8992838f096c2ea41ab9bb20d0207dceb700160ecc6d486fb033a11341088469058a11c46f18df90cee3aac6838575038e16c40d5833906ea3bec24986cd05823ca411680fa85db2dbc36e82ec81bb247406e4105820a0c946d081f4876f0ed40ce844d07560eda171c2e316d50e8e76d83a2869b3b6c1e641839db6060a17cc34d05f10f0e1a68ec485af0b5c17c420d9c2208321ddce110dc502c60588de8801702c4005419d833a37a21dac19d00150ea62c6840886f316346f24137826e0ffa13dc1370879041608283fe813f04b404f408b811609ea007c00f06f10236045808c85e70bcc5b743a195c20ea208ac5d3022906960d28b7282030e845b9407b820201ea1d7cd1b0aea0cea1d3c3bb019b2dbc59880cc834b2cc424c40cd9b4202c40cf83a71c36069438283b5019a0eba136cb3104d90eee3c28b6e8773111c392414b925e052a1dbc70503490ed66f4859e8767041421e43af9bd2379434c43ad82f606121d5cb6d1bde0dc416d43a7801637a4226416f8a7a05ba143c2870b290e8659889f70b79080e68d857504050e2616983a083ab075413a434186820e221d2c43716e10dd675b8ebf06e90e8620e82cd007a08da1cfcf7f08e6186c29080668717)) (q (ReplayFast.packedGroup 6 0x1ba46fc80d3042e066c0548091083a0d0c2a682cb1de20abc7d88f0516e23a8c0b4853d03660b5c75580cb1d6e05d41628ebf1e223b3423886f70936075c11683331fba10ac2fc81a11efd031e1ab803d04720652040c52b083a0d0c1e782b103ee059c07c851b03260b3c063853b0aaa0202089cb3101aa02da085c25305d902de295854d070a15ec25b8167016e146a083c53d01f215243568487060d032629e80f905260d5c20e83430b5e0e142bd84a3016a00ec06481650ad503de5b8853d01f20a4c123841d068615ec251832e81eb0a8c27084d081d3041c0fb8167016f073c2ac40a9812200fc02a80a8816b0d5c05a40a995ae24742a08315060e1b74598819b00022db4006817b0a26273c360899316e212741ab803d0a7a02d40ad80f90d96094c12884db0bbe06440fd84b70aaa02a4284809307fa101c1f6400183362b5c48e8541062a0c1c36e8b3110920c241e4818d000202d40858b70816b108401e853d0d6602f40744091812224c4499818c812b14ac07c8267007a10bc356859901d215ec0a2865d0546121c1814091807e2cc42c1408f8f161e34138408b86ae00b429e8195028213bc086816503b901e6016853d0cce03e404281b680cf27b45988661047e1c7c2ac8b71061a01e201fc03f126224cc0c6403f80ce00fc09a406780ce002c41982bc80cf1e343c5803f13ee01545988067175a11f422981c70e79019e01f8b3100ce022c34a819b13ee01542de839d16da28b4392825b052a14a40a68179061a086a045c9f716621ac201fc785007e002c41982bc807f066c01f82cb1e0a363468d8575020a341c1bc8055012a0d0c05a84470d0612dc16781a30766067434c83b91bde37e45b683710b523bc40ff82131c36007c0208f111e4e0ed4226821705f20b142388da1091606a43c680b9055e022c5988fb10816091c048845903ae08b419980b70dbe19140c5808f1efe17e42158fdc816f102c1238343016a111c34184b7059e096413081a901722cc41e4831702ce146c07c81cf0a9603dc2ac871901e6169404e829b0b2502d61488577046a072a04ac03f1de202d468d83b31b1a04140ce85751a0e0de434c83b5089a084c0ff844f1b420cec06982171d6e3cbc16582af1f623c1470d808305f2109416281e908e23c44793861f08f2025205acf2f007e0b2c77882af1a360ecc6c68105033a15d468383790d32084c1da844d03fe01547d88f050e4a2db46f783711bf216a410b8e1b067e007c17c83c3030601042388f111e4e187c23c80959fba06941214091896e1e34598853d007a10bc28f80f9070e176407683c902a2022436f86450006047c0c5829e807f024456b8541062a0c1c02a80c1088e02e4092810d00aa030401f409195ae150418a830700aa2cc4048845303ce03845b880f5033502460cd8ad70a8201545988113012204ac09285f1016a02dc05d86f50352262c1e48b7113421acc29e803d012a0502089c0550e4a2db456b8541062a0c1c25b878b0f1a0b3c0d4811316e2038439088d9057503d601e853d087e1144294851f070e1b2c12880f50652137404483c503b60752089c4b715ae2cc429e803d01f217641e285db02a20f4434082c7000617d40c585650a2d022e0458066811f111446e84e8811720cc00582bc80cf022c09a87850336341c13d82030c32363410981ff00aa022c1dc8def16da0dc40ce82db0aea346c1bc8df901a63ec40e08067011602e402a8447024a2b5c2a08315060e12dc047803e80cf111c05c834308220b2c7788055077237bc683827b040618640ce82db076a113410b85751a3636341bc8df903fe04945b68f051efe368420a817f05f20b142388113022a3a8475580cb1e223c9c10a8e1b091611641be822d00ce3f7209ac9f700aa0ee45b68b310b79030605c8ad7062a150418380c1032a149419681e103be14d2060c4470172025c060836503c2158208ac53d007a0bac07c872f05862f54337411385963c147788d0704f6080c30c819d05b60ed422682170aea346c6c683791bf207fc20a817f05f20b1423882af1f223dfc5b88ea302d214f475580cb1d6e03e46ec8fdd1d7e3c441e683f30dee1af40a4410d896e02e4210803d0a7a176c07c8387026900fe02a80b9088e049456b8541062a0c1c25b82cf0352043459880fb16e2266c02a8125096e11ec1e488cd03a20c5c01f837701f103ee36f8330811f02e4210853d007a11ac1c384288117066c59885830f0a341c13d82030c3206742ba8d1b1b1a0de434c821303fe3f741da844d1e5e3c145988fb103823dfc02a810d0f16368419d80d3042e045477882cb027604045b68df10e4a180412d808b0706114c75b899101862a6c212898908fa09340f48645011e05e44588f111c36044c1e68ea30496376407d413b83823dfc683827b040618640ce85751a3636341bc8699076a113410981ff1b420cec0698217022a0b2c7788fdd1e5e3c147d88e1b03fe3634683808305f20b141cf804103563ab208ac78b021a3f747978fb100aa2b5c34b83590a660bec5018f9105fa0fa439082af08a604ec08a8ea30e4a381c5b68def11ca233475b8ecd07c101666c68b311f622db46f7837100b21ccc05740a5872e11842e980a482ab15340aa41e982d612b406541c196e606944988933031906ce6f78df916da) (ReplayFast.packedGroup 6 0xe5b6800305963c147788d8d0b5a346c082819d0756386c38283b703fe36840fa86e9067e0be416284711d6e10940f48f111e4e0dc46f78dd90dce1a34756837503ae08b419986f9055e2cc47d88fdd0d62090a001c00116da2cc456b820905e620cc3e281be80031e14683827b1b1a04dc0ce83ab03fe00041658ef116da000c75b8f051c360edc3828075005e27b40cd8da105ea1ba419f82f9084a07a41628f1108e23c9c01f8343083a153402c403f96e23a841b08eab1d7e1bdc0eb803f1fb900be0008b6d000600bc5b882cb1e0a386c75b8361043e11c47788d0704f6363409b819d07561c14750834702d63c4479381ff1b420bd4374833f1d563afc37b81d71fba00fe1168333055e3ec421585f91efe1e343c5807516621b740c384c7026500be0008b6d000601d4598802f04a60bb2017c03d06ae14f41a184b902ca02f4063809480031e14000400b924a18b2000c00304562db400040038f0a002c1658f051d6e2db41b88def1a0e09ec1da84550406346c19c819d0756000c75083dd16e20d842348ef1058a11c42ba8d8d06f237e42d4834702d63c447938e1b067e3aac75f86f703ae08b41998f91055e11fc017403196622b544f6871f0cba0cd41a9402f80160b2c782800316e20d847788eb71d42341c13d82031a360ce40ce83ab16da0dc46f785751b1a0de46fc85a9068e05ac7888f27067e3aac75f86f703ae08b40ff8f9116623ec46d0848b074a12246ec82c1044e00c2005c00b0335008e05c84470b0a2b5c2a0831501820c1c023802e80171e140018b7116da002c05c84470b0a2b5c002891d0a820c54183801106260544181815d0ac20ab429888e90576063447689830c560922008c0b9166214ac0bc825303520f4437080fa80173adc5b683711bde341c13d83b508aa080c68d8339033a0eac0018ea107ba2dc41b084690aea2cc47d88f051e5e1e146d08d8d03fe0de420a8df9041a05fc1a38eab0a323afc37b834d1e2211d424d861f0666002c05783a51c361a32005c55d0dbe1b840c58b3101ba0dec46b80108007386c011805d00162db40cd8785084202e41a18b3115aa27b432e85770dca00b4223858500ce094c1278251007e27b456a8b31000605e409681a901da1e2c1e880890b8e17d4279812880bb3dfc13c82cb1e0a3bc4683827b0406346c19c819d07561c141d38dd91bc60cfc17c82c508e23adc21281e91e223c9c10a82af0aea2db41b88def1f6236340ff82130752007c34683751fba075c388405986ae01e400b8047021a16dc064403f868615dc223823f004215542a585590e1a1c6418682a9012e0d9c0b081408047008c0cd402f83c600ba018cf8707ea3e6c068402395ae002c5988023166217da011c7850172111c2c2808b06b6008c2e986a6805f15840a84023805a043415184e10dda191a005c2cb1a0e09ec1018339033a0eac70d87051e5e0e9c75b8fb11e0a002c7bf82af005e1e140058f7f0596341c13d82031a360ce40ce83ab1c361c1479783a70aea3adc5b683711bde2cc47d88f051b1a07fc10983791bb2053c19f868d05f2109400f837503063afc238834d0c363c4401180ae805f3bc46ec8de3067e0be421281e9058a3c442388f270c36187c2fc842b1fb9008e6c68eb716da0dc46f78da100b212b42d8400b8596341c13d82031a360ce40ce83ab1c361c1479783a70aea3e4475b8b6d06e237bc5988fb11e0a1e146c68da103fe084c20a80830916007c6ec82f9084a0dd40c18ebf08e20d347888f270c3e0ccc0058b310bed002e77881d70c1a0fd47cc848301a2017406d4005966200fc002800b10661b0c1e840218686111c337400580621cec598803113ee00145b8803f0caa1e2c061802314fa0026598800913ee1b7413882e5132e0082002c09100d200c454d803f0ca600bc70d8d0704f6363409b819d1bb214fc38283a703fe2cc46d082f51bc608841dd82f900c63bc41628f05059611c41a1878b04a6066c002803d08423ec429e854d01f212cc14983cd0da60c047bf8231063e1adc75b85810b3a109444781e90c623c441e482dd1e4e02c43838df1042a05b46988ead06ea16c40eb8489045a0b042fc8f850b0e3f72034c031007e0244006800480c72cc43c6878b006227dc078402f80aa02440cd802f068600f421086af0a5605bc3568063071215ec2658487050608da017c78b16621e34018802e800b2cc45b68aff1092194c05f800500d2094c1764069816a066a031c4cd03a100c6018878480bb12541b08196806300fc03486550ba202a4048841d0686153402a8b3103360174276831b03161d1c0ab84b7059e06a41e4852b0a92074418981930062149410c835480bb066c683827b1b1a04dc0ce81ff007e01a40318da105ea1ba434c86551d6e02a41658ef1012201545988f050102094c70d80cd033e1c1417c8425058a07a42388f111e4e01740cd878b01aa032202ecb711d420d847558ebf0dee075c11683330dba0abc5988fb109b6017406540818ba210741a1854d00aa14ac0408313010a02dc20e83430a9a041c06440b796e202dc074854905461d1c3238487090a069a065cfdd048501a601f8b6d012202a420e834300aa2cc43c5819b0f1a032c08581130316020404480688197341c13d8d8d026e06741d583b5089a368417a81ff1bde))) (q (q (ReplayFast.packedGroup 6 0xdcc5b68b310296062c143400196e62cc4005800104d2297a005c0010065002642483c8800300045b940078036006400980b9031d000e1668002800b14f40e48188800700f429e82890d35000600183d30001000e003873b033600040038b3113ee1e2c0a9806b000e2cc4002800113ee2a6c0058003001a0d0c0a9878b09fe030c53e84d901f2002429c400d89b203e41a1841d0a9a2dc407b8247002202b416682d304be23b422982ad05aa082c0b2803a80072cc426c8a9b13ee03fc00182b30f16066c03586950136003400a88a3114e1bfc4c5401596e200442178293064900465b8842f02e9003612f88ed08a61c8a005c00713ee189a003c785000e00340058b7100f61e2c1b7400d803e0d0c00080050f161e340068093078219941f682ad08a6005420e834316621534078400d800205ec2e8800b16e2066c00f8007000a2cc4006825b00010036006853100461824276802703362dc40bd85d1001a14c4011860909da1d1c25b82cf0a76152c2aa841d06860094022824f01e6008400882ad139e0052013c31309a60ab44e78014804705ec2e8800d0a96155429880f90046005c15180270585008e07c841d096e05442a482cf06ce00dc355804504a2093c06c8165001e00840118140804f0b5447e867e804713bc29240218626050c26e802b02c5007e0038074802b295447440118ba20ec404c8646801b03d438e400b96620014000800700161e2c3c685d102f61b744e7800d04e2091c4c9836311560dfc298801f057d002e03a80078f0a001c00083430136111c1f684bd0ba218f412d817b03360b3c0f880470aaa152c25f84af0042059c0c9824101e616d429d85cb094e0a4c38f8b70800f001c49889330319001e59880070bce346c1d983b51b1a04140ce844d1d4607fc6d081f50dd21a641ee83951de23cbc1658f051c361c140d2819f005e3f72003c007126224cc0c6400780222dc4000809b04b617440cd80070686111c00a80b90c7a14e42d583ed066a00c41df85550a9612fc185853b0449001e0088b7106c23a840038eb705963c147788d1b07660ed46c68105033a11340ff82130dd21a641ee8469058a11c46838da1075e034c1a3816b1e223c9c7978b311f62067c7558ebf0dee002a008c0070002096c0cd8011088e02e42d58059034900461658f05000e3bc468d8d8d020a084c0ff83b3033a1ba434c8dd901ca034c1d38d070aea368404682f9058a11c475b842503d23c447938f2f0aea36840468b311f623c1470d83411d5a0dd4005c1d71fba08a2003c91d00462dc400080110dea001c0054023833610bc000809b04b617440bd8b31062a0044149853d01f21d1c01a85350052099c09c80e70e5a17ec2fb836d0cd9007e5f78742802302e412d832d0136111c1e385d102f60c5401187470a2609d41c383650aaa14ec0c982450449002e12d809b0b1e142c2e8817b123a0c5428987470022002c011812306ca0e1c04f82450a7615542bf40118dbe1b8419840078002001a005cb310aba03145b884530a7a18740cd8386800f247456b8b310e0209a41f48a03031900063c2800700020044221819b0016280c15380530d9e20cc59883d100fe0a3c02783910479002e1a18b3103361e2c3c6800b04e21412008cb6d000e00042ab801109da27b450186cf10662cc41e880b300fe0bbc027893316e21f5c0ec84e705260422008c0070002155c598819b00a61b3c36b878b0f1a09b408b82710d1e2dc421886b10a7a009c0dc83048017155c029844f0d0615dc25b86d6800f2db40038101011d001e000803f054e01442ab8b6d1662014c05c80071092002c276831b00c615840cd83c902ae03f40a0862902320a02005cb6d000200fc0058169000e2124029841d06862cc436e878b0f1a066c1e48112800f2db4000803f00163bc47ee857505960abc6c685ad1a0e04dc0ce83ab1c361c141db861103fe0dc46f78b311f623c1468d8213008604f42e9833f028e0be400f8f7f058a01042388f111e4e085421585f9045a075c37b8e1b16da0dc46f78da11bb2001a005c0110016018c02e40118686110c3418010807f00040b482cb055e36342d68d07026e06741d58e1b0e0a0edc0ff8b6d06e237bc7d88f051e5e01d401f82131de21ba419f82f9003e0b1402084711e223c9c30f83331fba10ac2fc8f7f034a1be2031ca0303190176598863912460632021c053088602e4092834300a20aac2ab81850dda05c40bb852d0c8e13bc15080430846124419686b5091a077c0e6401195ae0aac2ab8b31123a09a418a8541004601dc00882a0807f2474598871b01c21b7c46d82bb031900065b680010202000e07f878b04e100061b5800110662db40018a0513da280c01f8849031a19f415b869f155a2ad436a811b038a1da415281c3073100be1578f7f1d6e3ec4017403f96da000400182cb1b1a16b468d8105033a0eac4f682af1efe168c5018a0509da07fc75b8b311f623c1470d80cd00fa01fc3828da103521e340cd8a4f0cfa07d4374833f05f210947ee803f1de207a41628f1108e23c9c10a842b0bf2187c7978343088e09c434282d904ee1a0c1f687d7097a0ef427382cf008e062418981510a7a1cc40ae8b710492035a01fc83300fa01fc19387c3037d000e5b68001000621242af402f85f210940f482c50e15) (ReplayFast.packedGroup 5 0xa445b98929061e003c02684cb03e6102c201806d002d00460de864305c203ac44688b1002223c200ec00b16e62cc40008929138e13b4188859516da05ec12d839d0ba62fbc2688337009a13bc042823300b60e6c158401984b607ec023869103e5005e1b485f280171e1400b800b0aae2dcc59a8019033614ac129828d0095006600b800b0aae2dcc227812d03f6014c00080490c3a2db404e869116020082005c01716e60064367800a80332dcc0008b35003202e405d81bc8033005c0298b73000224a459a801901461b8436f818b0cae16542e98b6d0b22009a00cc01716e600044948b35002a006401385d309ce007400f40198032080200fc0530aae146c08e401d84362edc0d681b101560d7418980850516065200bcb730002005c2a781990a5e007c01b81fb008e17642e6801c802f00044e38b7312520c4459a8785002a079c0118017006e04b42ee801d0d9e040c053819b13262dc412386f3052614f401d802b0806123c071402396e6006c002401f966a000449489c7002a079c188801b01de14bc2a780010436039c2db81810c6600d200ec047025a07ec49489c7166a079c18880ed0112066c00e892916020b7c5018a050bea0c6403f401d96da096c167401b8002271c4948b35002a1b3c4198103014e264c5b882470de60fdc201802b004a0c4a002c0011252271c59a8015000e0c4c00d8bbd000a005459a8001138e24a418881e7000e0c4c00d85310a9615540cd80430002006c5de8531166a24a44e3800704360474304801d032607dc2d28157003e1b7c0008041027e15ca00fcb6d04b6008c00f815f055a08740b9400596e200140188649007d010e2db85b50b660954273857f140628142e98af915de03b42fa83030112264c15689a311e20a14132832280372cd449489c7000e066c18980430089001e00c801b000e04e2022c11d003a08fa021c18109ce2db42e982fe80832cdc00089c707a21e2c3c6869103520b3c02a804702a208fc0ae853111d609f40888248807f0bf40c5403580ca029200fc1e5003d00861748020806710741a1815480632dcc038853d07dd00ae29e802d0526185c007c4ed09de09541a884a2800b001c18982930a7a00b40e9823b005600b400383130a7a0a4c0e9823b083a02e4002830b0b6a16cc0738031010a003c050812f02620f2a017cb730002245c01740318b2e0a72017cb731662000419e83150ba6009a015c4ed09de095425140278aae037a012c0b90256021c30e80610b25008e0b3815909c60a2c0a0402183de07b40be81a906bd007e2f481f30a621c4a00ac001021d003627f826280171e343c580010336)) (q (ReplayFast.packedGroup 4 0x2dc44d08003005a00f400681fb008e04b401c85dd001606bc2ef400d966e0014000862716e6280c489826b0bea15bc4e381bb09da0cf42e9862516da05ec18984d7060614c415688e900aa0ee2005c121024e03b41fb8057032a01ba004c0b906410016002800106390016000800b0dba00145b98461166e13b40de800d098e0022006cb71048e0a4c169800e80132dcc494839d15f208440064005800a0e4c59b800b00022dcc49486dd0021001600586dd0f0a2dcc59a80050a9e06642978015006e07ec00485d916da136c0674015800200142a7800b16e624a459a8583002a05ec019401580162dcc59a800112521b7400840058002002c4e58b7312520c4459a8785002a160c17280051066040c0cd86f316e2091c149853d007a100c0da80e30702095a002c19b0f0a002c5b98b35000a07ec00086dd125200440bd858313960c442958253049e094426d85df00521aac02a85310a96155413e818d0d420a6c076840701e60ac2002cb73000900465b68b0110921a942ca862307ae1ebc3c6825c80131b74004819b0a55002e000800b09da2dcc59889290b2a2db40f5800100162dcc49484ed166216545b6817b0032006c00584ed0002271c5b98929166216545b6817b04b61e14003801d0a6215542ac86910f160c3407c81510022) (ReplayFast.packedGroup 2 0x2dac5b48b6f000a0004489800300be1e3417d40038006004c59b8001000a244c4e3820f000d000e59b8001000a244c5b9856f0c4e18941358a0316da000c01780090da1000e00280010ade2db459b891302f6096c3138b73140609ac2fa89c7041e01cc0dd81e71326)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080084000004480000000000000400a000a0000004102000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080084000004480000000000000400a000a0000004102000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080084000004480000000000000400a000a0000004102000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 52, 58, 85, 87, 101, 103, 114, 171, 174, 178, 202, 207, 219, 235] 0x800080084000004480000000000000400a000a0000004102000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j16.mp hpred)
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
