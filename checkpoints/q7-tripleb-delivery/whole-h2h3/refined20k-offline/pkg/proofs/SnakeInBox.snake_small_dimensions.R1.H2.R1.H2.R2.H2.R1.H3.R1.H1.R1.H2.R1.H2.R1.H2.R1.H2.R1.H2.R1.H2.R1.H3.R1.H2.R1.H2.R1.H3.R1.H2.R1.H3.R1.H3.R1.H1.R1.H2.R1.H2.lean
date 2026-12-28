import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3746d89d)) (.fork (leaf 0xd219c31847) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239c728a9)) (.fork (leaf 0xde19c2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd159b244)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xea1541a815)) (.fork (leaf 0x340580a012223846010) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x103e003fe)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61b435863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11e88c)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x7)) (.fork (leaf 0x19224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xf8dea25a)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12689c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13a844))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb956b236)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf05d9256)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61d439863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd85a9248)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10a60d264)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3a473867)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x120890)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfedf63ea)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe3dc024e)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1da394568a5)) (.fork (leaf 0x1422744a88d) (leaf 0x2b9))) (.fork (.fork (leaf 0x10218428821) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce19c31847) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb5563234)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1021f43d86d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021c437851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd4da2246)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150870))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x107607262)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f88e)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfbdf03de)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1d439855) (leaf 0x146685508))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe0dba24c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x17627c4d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x111e1c436)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1d21e434867) (leaf 0x13b846))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11d80a)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12622c41803) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf45e1258)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb035e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1722644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21bc3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcd593242)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xba1340e80d)) (.fork (leaf 0x14224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5388)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x117e2826c)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb355f2bc)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239464869)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x107145) (leaf 0xd2d9e33a)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba16c0e81b)) (.fork (leaf 0x1a626c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1d61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc3d802fe)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5702e)) (.fork (leaf 0x11e23445883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfadee25c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d6394718a3)) (.fork (leaf 0xe21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x2022043c861) (leaf 0x149862))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf25dd256)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12581a)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1da1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xffdf83ee)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39837) (leaf 0x1458da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2844e81d) (leaf 0x63e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1368bc)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ce19c23827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d53a8)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd65a5348)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa2d44e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10960b264)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc758730c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12f82e)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e638c59873)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe2dbe24e)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1422744d895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x113e2043e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc05792f0)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c470881)) (.fork (leaf 0x18624c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12d8aa)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdcdb2362)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10e615266)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcf597242)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224446889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021e42c839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe75c738c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x107163) (leaf 0x1378be)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x138840))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb255d2b8)) (leaf 0x1be2844f89b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x102145) (leaf 0xd1d9c336)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16625449883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1318b2)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1d61b435863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc357f23c)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4e01c)) (.fork (leaf 0x19226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12e82c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b724c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d81b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba56d236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10ea1b)) (.fork (leaf 0x2022043e861) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf15db256)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xea1cc31853) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x720dc1a833)) (.fork (leaf 0x16e27c4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de39c71867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xca58d240)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xff5f73ec)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe45c124e)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1422744681d) (leaf 0x2bd))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x115623444)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb6565234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeddd4254)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021c434851) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd5da4246)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1328b4)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61ec35863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10213d) (leaf 0xc6d8623e)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x610a212422843084)) (.fork (leaf 0x13a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12781e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d639c71863)) (.fork (leaf 0x1d21a433829) (leaf 0x128649276))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbf57723a)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f470881)) (.fork (leaf 0x18622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf55e3258)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1e61ec39863) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b1360)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644a889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10de14266)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac3384f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xce595242)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1341680d)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc638a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x118e2a26c)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 8 5 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c31847) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xb4561234)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x104a07) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10a16f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123896)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1aa2644a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605262)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d61bc35863) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4d82302)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x6a054)) (.fork (leaf 0x19623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfb5ef3dc)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xf21d439855) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe05b924c)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b434)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbd5732e4)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x20220438841) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xee1cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae27c4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1b42682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x121812)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19222424809)) (.fork (leaf 0x11018f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x130830)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3946a8c5)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d639c728e3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8569236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12b826)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1d439863) (leaf 0x13d673282))) (.fork (.fork (leaf 0x104147) (leaf 0x124898)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc8589310)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2744680d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfe5f525e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe35bf24e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x13a26c4681d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x114621440)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e63ac71863)) (.fork (leaf 0x10a169) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc157b2f4)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x5)) (.fork (leaf 0x13224444809) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf7de825a)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1101ef)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdd5b3364)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134838)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde1ac2782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x16228448889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac738e3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23746a89d)) (.fork (leaf 0xd219c31827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb1d5c2b6)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c72869)) (.fork (leaf 0x1de1bc3384f) (leaf 0x140850))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xd1d9c244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x12e25449883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x131832)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xda1ac3182b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc2d7e23c)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x87)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x101153) (leaf 0xf95eb25a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdedb624c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf61cc2d853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 20 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2022043f861) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf0dda256)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10a60d418)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc9d8c240)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14620c11803)) (.fork (leaf 0x11718d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xff5f725e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe3dc037e)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x2bb))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11562326a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x139842))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5d64234)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021f43a83d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xed5d3254)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021c436869) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd55a3246)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x10760740c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf61ac3182b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xc658523e)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xfc5f13e0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xfa1d439835) (leaf 0x144858))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe0dba372)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13583a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d21a433849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11d88a)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc70881)) (.fork (leaf 0x14622c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf4de2258)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0xf61cc31833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdc5b124a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde19c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21bc2782f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcdd94242)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16224447889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x106a0b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe6dc6250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11862926c)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10f1dd)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x11a804)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x102a03) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d239454869)) (.fork (leaf 0x108a0f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10c145) (leaf 0x123816)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x105e04406)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4581300)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xfb5ef25c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdfdb836e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21c434867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xbcd722e2)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438861) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12c828)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12589a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1722d41c835)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1de39c638a7)) (.fork (leaf 0xe21b42682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcbd9031e)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x15222414809)) (.fork (leaf 0x10d18f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1005f93f0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1cc33837) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x116e2626c)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x112a23)) (.fork (leaf 0x1021fc3d85f) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeedd63aa)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x101147) (leaf 0x124818)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744a815) (leaf 0x151872))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc7d8830e)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12f8ae)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe2dbe37a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11462126a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x104169) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc0d7a2f2)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x20238460881)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf75e725a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1e61cc31853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdd5b324a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe16c2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10e615428)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x122814)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1035ff260)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x10a163) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1a433847) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xf61cc3585b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc2782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x103145) (leaf 0xd259d338)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc357f2fc)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5602c)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12e8ac)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdf5b736c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc33863)) (.fork (leaf 0x1762744d893) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125643274))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbbd702de)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd9dac248)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xcad8e240)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12222408809)) (.fork (leaf 0x13e23c4580f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xffdf825e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe45c1380)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13683c)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6d66234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d5254)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021c434831) (leaf 0x13be704de))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd5da4346)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x108e0a264)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61ac3184b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc758723e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2444688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfcdf23e2)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10915f) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbfd782ee)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e470881)) (.fork (leaf 0x14624c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf5de4258)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e61ec39853) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdcdb224a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x154878))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10de14426)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xced96242)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x109159) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe75c7250)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c728e3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x13783e)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb4d62234)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10817b) (leaf 0x1478de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021c43786d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x106e06262)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11f80e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x73066)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfbdf025c)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe05b9370)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x17627c4d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x111e1c268)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbdd742e6)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc778bf)) (.fork (leaf 0x20220430841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb024a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20230440841)) (.fork (leaf 0x1422644b889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x121892)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12223c46889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1308b0)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11762744c)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3785f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12b8a6)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd7da8248)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x620bc1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x109e0c416)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a473867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x120810)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x11620c05803)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfedf625e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x108175) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe35bf37c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11e80c)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x85)) (.fork (leaf 0x15224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf85e925a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1121ef)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12681c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1348b8)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x103e00260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb0d5a2b2)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc3bb83668a3f08644ce82148a3b0ccc19783528a370f0428cc07d01c5145e19c833706a5144e184830f06f514466ec8de8885b10b460f450d885a3072285c42d183514062168c1889f310b460b43d587aa2cda27bc3d5166913d61ea8b3289bf0f5459844dd87aa2cba1edc3db165112ce1ed8b26894f0f6c592449b87b62c8a24bc3db16410f761ee8b0a892b0f74584449387ba2c1a248c3dd1609123e1ee8b02891b002c57d4489882e2a9223fc417154511ee20b8aa088e3105c54f445d87fe2a0a204c40914e5113e2048a70881b10345324427881a298a1efca55084e0f7c5234449884e290a221c9430ad110f649f855e827b24f409e443b875a0e6a21cc63b0c7a257221bcc310eb230ca216cc13000230520d3c1a71291103e03e8074880b20e441d836688070b9402982ec87c3251c34b89d30d290f7657f838f16010f6e58e8b1f02a7054c4a443d7961a265c58743d596560eec596424195d62ba44c88ac081df03bc56a400b80162b9456a83d50016104c20b8ae504822a545528ab70016105c1ff8ae504822b9c5668acf15822acc551842d15250f56554898f1555090656a8a8b130a2a32005c4370482105c55384131532103c544840914f20f6c1eb83dd07c2100c1ea800b1bce3794504400b8016285a1eac3d51449100e2018a2e87c30f8451e43dd87ba29321ebc3d714b90f6e2028a6a8483105c20983ff0812103455d8abd15562a9454a8a97151a2a145398a6508720f7c1ed8a45148e290451a8241146510e652a860d14a110de20b841307fe2b445698ac108522adc5528a97085b2a0c53d897f14f910a65608aa913162aaa213c42714620e04519442787b628d220bca9b07262a72209c3ff081e2a1a1ffc413082e0ffc1ef83db14ae29645288a45148e290451a82331465105e2068a668827102453a440f881e10342028a68881f102453b440d94be000c530440994da0e2c537440587ae0ffc52d43d787ba0f5c52543dd87c20f7451d43e188060f845164403880610146f28de3140d10160058a1488070f5451143ff87ae0f7c52443d787ba0f5c51c43dd87c20f7451543e187c20ffc6f18de114090ffe0058a1287c30f5451043df87ae0f6c51b43d787ba0f5c51443dd87ba0f7c6f08ddf14050f7e0058a1087bb0f5450f43db87ae289c1ed83dd1bba376c4ff43dd801628321edc3d514350f5e1eb83db1bbe377450043db8016283a1ebca1d07ab250450c400b927a282a004c00913a2002a1e9c009139e002a1e8c009139a002a1e1c0091396002a1dec009138a002a003c009135e002a002c00512da001a1ddc00512d6001a1c9c00512d2001a001c00512ce001a000c00112ca000a1c7c00112c6000a1c5c00112c2000a1c0c00112be000a1bfc943127e25621bdc941127a255a1b3c93f128625521a9c93d1282254a1a1c00b127600221a0c00b1272002218fc00b126e002218dc00b126a002218bc00b1266002217ac92f00150b7e496800a85bb24a400542db9242002a168c91f00150b16461800a857f230400542b19032002a157c769000d0ab63b2800685571d8400342a98ebe001a153c73f00050a9639e800285471cec00142a18e72000a14fc73500150a763408006853719fc00342998cf6001a147c679000d0a2e32a80028513194c00142878ca2000a142c5b9000d0a0e2db800684f716cc00342758b62001a139c5af000d09c62c4800284df161c001426b8b0a000a134c57d000d099e2bc800684cb15d400342638ae6001a130c571000d097e2b7800684b3154400142558a9e000a129c54d000509062a58002846715240014231800e151c002422f800e1514002422d800e150c002422b800e15040024227800e14fc002421b800e14f40024211800614ec000420d800614e400041f3800614dc00041ed800614d400041eb800614cc00041e5800614c400041e1801214bc00541df801214b400541dd801214ac00541a58012149c00541a38012148c00541918a3a00220c7c51b001105ce28c800882cf145c00441658a2600220b1c5110011058627c800882bf13d4004415d892e00220adc49500110566248800882af123c004415587c200220a0c3df001104be1ee8008825b0f6c004412b85620012094c2af0009049e1568004824b0aac00241238552001208fc2a70009042e152800481f70a8c00240f98542001207bc29f000903d613a800081e709cc00040d784de0002061c269001103060b38004817f059400240ad82c60012055c161000902a60af8004814f057400240a582b60012051c159000902860aa8004813f04bc000409d825a000204dc12b000102660948000812f0494000409582460002046c0ad0009022e055800480f302a40024073814e0012038c0a5000901be051800480db0284002406b813e0012034c09d0009019604d800480c701c4000406180de000202fc06d00010176035800080b701a4000405980ca001202bc06300090156030800480a7017c002404980ba001201fc05b000900ce02c80048053015c002402780aa0012012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x242c4a789110a81066e29b8950801311e400483cb0a0a14820ccc947033226540cd44c78b2e0e4c37b87e30b75130e4a884c71386130a143c287128d02be1c980ae8e73131c4a844bf897e2542264c4c912a1106e20d894e8e6f001c39b46998d32251a39ac0010e851c9e1e188c68e4721cc4a743d187a2248a390c0050ed51c3e437894e8a2b21dc4a743d387a6145213bc00104ed1bd61de881a8de70e3c09843e3877a0f8a342c3bb0d091bc61c580748dcf0e0401541ad835a2522159c0050565107620e894e884b10944a744238846253a210c421129d05a61dd816889330f0c24c41a9835225220cfc19f128d1b960cc894680cf000c0334195832a251a370c19b128d06760ce89468ceb054c4a186748cb30e3c32c426d800e09b217ec2fd12951a5634a89468dbb1a5c4a346918d22251a36dc3d312550c16182894a85f70bec4a546d791ca2542368c00912611b3646e89508d43239c4a8458b91c62542260c8df12a1124e260895088f70e2c2c5440d8012148205ac493016a2bcc57a8aeb15d209040848ad515b22b142068aa901762aaa05ac47b15aa1b3435080b5081a2b1c55684710caa195c22784270cfe112451f897314811b3623d8ad50d422b04562840d016b2aa405a8aaa8d97334c2dc8cd48d871c642e24197832e251a360c6a30a551ae64a481750296069a33fc67f14a511ee23d8adc8cc7198c6d646a58cc636aa350c47b15bd195e32b8a7e8cab19545474693916a2282347c03900b20b9a346c2b71295120e6c38d890d1a120c4a7468d9b0e22e46c4468b99060c44642465387160ccc3294689977a1bc45df468799a61f5466a468385ca047c17346818a3a0ec41d0457b97f21cc45fb455397962f345de8bbf176226b45d44399873226241d145358ba61bfa246c151084511fe176897105d1025604b8095034d06be0d7894888bb252c15b83cd008910a63e887cd12b9107e3ba8779082f14d44a840eb81d625c40734413843a085a1d3c3a707920e8a1ffc47d02de117a1e7c3cd079e0f762d5861c87b715ec4a843d782761762180c30112950f5620f894e86430e042a9413b827619ac4a340ef99060c84642400b87ae1a041ea83db08122c6c1ee847f08ba002c1ff8413082e2bec5748afd155210a40778aa915d229ec06240ef95062a5c0778aab15d6180c54640ef954a2a4c5518ab9159a03bc570445d88ba2acc2468241159111fe246824108fe2b34571800b15f91a0659c8b4287af2d5c5aa8681168a0f5c5a3468188122c5c25984f7092b2ce45a04409892a1a0423d8ae3081211fc567468195f211ec56e8ad515ee2bac4c98ae888f710245658ac9085210361ef8aae88130f7c22e8ab487bf11ec34086830812103433f83de8d07195c54046818caa2a4233fc94b129229440288a4e8cfb30140038c068cf730fc0028c408cf3252c62682cf189d19c668688171a1d19b63368d7d116635fa336c9471afa11bc6bf46639b52135c6d3465d9b920f4c6e544899ba200246e9447f88ba2ae4244865508262a5222ec47f0cba195c22e465d8caa2a4a32bca7b011229f221bc94b186630c421b8297129d195654585ad1519194e03f80748ca304341bd464f82a616b4373820e8c9b35742158d5e865b21444f68852864f0cb4193837a8c9705242f7464992a223744f988e48c8f023403981fa898b13144a840459296144c1bd80450a9519164a8890b105e237231ec82710520d9a31dc693128d135e47984d712a118c631082730c5f18b41bf4629839a073c1a9460d91de207c473424b8e3a092c4a3460b88c2118c4ad4609930207fa303c21f027208022ffc0e701da1c6401d89468bfb136411181fc8bf7073c03a45f9843e073409a82008bef0fcc1f883528beb252c40b830484e71884139861c8be3144c173454d8f9615343e045ef843e085a051c20f042a028c2f6c22106f5179e38c871d0782178e04380e28bc3093c38045df8c9619344ae45dd910221f443d887f06fe1914323895c8bb735744418d5e8bb307ec4be81fe8b9b1a84352895c8b8b1b1438045bf9216150c4a745bd8e321c022dcc7e10fba0dfa2dbc999035916d62af88dc8b6720cc418836685ff0bfc4a545b196e62e222d7cbbd044a2efa2d1c90b0f0e167e3aa859d8f96275c3e2459b84d60a241b345958f9627643e44593929206c44cd81aa8b1b197c32c45899b220f0c6c9454d84f615322c3c8130a7516166538cba8b07346c1de8d1c8aff36cc2bf45819382131a2b4c5691b7915fe2b48dba8afb21f443d895c8af713244d384be8af321d44a745778cca0dfa2bac94b08fa0c022b9c4d503a213122b8c4d5098915be4a4847d035515a66db83d11b71159e36386c506cd157e3c4855e84e309c41b34287850e1a422afc78706cd06c60d889488abb1d644a74285850a0dfa2a8c903121225722a7c7c913ea1f0a2a6c2af06fd152e4a5830313660bfa181c3031295152635f89508a8f130c4a8454585760ad41a945439292054423b81a685531f0415487c68a83054420d453f828a086229ec7550f8114ee3e489ef0f8d06ae0d589488a73242c4a8453787ca14d627584be8a672034408895c8a571f3c29545318ffa1fe44ae452f876a0e6c296c33b067a0d4a295c7d306fd14a62758093041d149e080810306f514964d586d68a47) (ReplayFast.packedGroup 6 0x1da483c4d700ea01ec10181fc920316b410748f7921e16ac3e0442796da07245b743df96b613e2120c3df0482109a479c0830f61239664688e398c631da34fcb6d0d3e2dba470cd5d1116357a01fc0e7007e038a0decb6d037a2dba46fc52b0b3a14ec3a985a106fd0f564a783d51366108a46ec7d30b421f1a469cd3f1aa123365ca8b9c918f044c1bd48c588521f2a461c2cd058e0d4a460c091015d22f648584f1129d09ee3e5827b0f8122e65758ae90222045c1bd48b39996338203bc0770de122be6708cf4912f30841408c22912301343f34295852a09da43cc3b10735099e34882670db921de6aa8d6690eb0db41bd48738f5a19c42b48743092a15fc27b46ef8dde0dfa438c39f13760e6a437cb9d17610aa615787c8850b16ac3e382a9050a188a14dc84d05362152313c62713ae1882433c4d5092521962d3847a90c709a43104861816e02e41a9484788ce00ec17248458426266410a411b816e02e43da4119823604644ad483d91de254426b81d1098920d64ae857d115e2142017c02f0bc50fbe41e895107de20d44a748438e6216b430e4841826e20fe0a686f2907702dc3f14283826e05ac379427584ea0a0c31148398cce0dfa156c853055a2132418c7110e11206e1a986290261206643f888106fd20464a381b9007206622dbc9490b6e06aa406c4d509ae1302403c8ad11491cfe16080b90e7d178e12385e28fdb095c12e895a8fd71cac38687028fd309f413b47e7805e02e40b686e68ae715cc4a847e583b607641a947e3848e01ec07147bf8e621bfa3dec72b0e161c123dbc14b0de51ed61f683eb06a51ece0ca899f032d1ec60da81b906f51ebe4a38247026e065a3acc95111de2094260473f806205dc373473d8b9e11ea39dc82b105a0d9a399cd3b1aa51bde69d8d4e8a0334bc68185008d5333646764697995e332233fccaf198519f66448c9e8cf7317c639467998be31e22bdc57b0cf119de5e18bd68cdb2f0c5ee466b8bf62eb2331cb99175919765cc8bb289bb13745c4404b80962d9232bcb4b16c919560258b5e89f32d2c5af449b889e1cfc677444f889e1cf466d444f886e1cec6624437886e1bdc6584437886e1a5c6504437886e19f46454437886e19ec63a4437886e113c24d84f9185110de21b8c60889f1954227867f17dd1956306866d17b11836304866b178918262fd865d175d17ee2fd8657173517ee26e865517151376247860d16e9123e02584dd16c1103e1c580130a2e103a025c497091e2d32015c00f001a0e0402585450055158e39985628adb246c33b44f3924e22f2245c9270ad90f6649286a886ef0f641bb412187b204821fcc48b07f104fe279813e87bf0f7c3ac442787be2b64213860915e1125e1ef84970bf62b6a2c4c5890cc51d063a086628e8b16243a247ad8e821d123d5cd5b1ad91ea66ac8d6c8f3b356c6b547979ab235aa3c9cd371a911e4669b8d468f1f33e4286478d99a2339a3c4cccf19cd1dfe6688ce48efb333c6724779994e32f23b5cc7f19291da66408c968ecf13d4635442d97c610b23b2cbe508591d8e5dd8bce8ec32ee45e7475f97762f423aecb911749002e0058b808eb7002c5bf475995b2125a1efc75907be2ac23accaad158d12266e0848889ef36fc24444b39b82371224acdbf1b8902d605a8b68889302d45b3400b816a002c5b5440988922d3a05ac759092a13dc25980b508122c623acc44916a51d2e2248b508913370c24445699b6a15a2331cda50cc51d166d186628d4b368435247439b3e1a922c4cd7b0b111d066bc85888bdf35dc2f746719aea17ba2efcd710bbd1436685850c8a17342428545839a0e160c3388d148b07160c691473f99ae1cf6660873b995a1bde64e8697990e19f6638867b886e317227acc2f09e9137e61684de894f30ac2534679984e126a21bc4f90cf219ec6128437186919ee33d8c428cf319e4628442d97ea10b2248cbf3092111c65f884708af72fb422744f98cfe13e433e8beb0af62fea33ec67d181119fe5ea866d978219ae5d5865d972e195e5c3865596e218365ae84dd891e2d2224bcaef084d123e304860d09ba125c5888aed091d183659c8b3a8c132b5c2fdcaad15850ede52083b68a2328fc1db44898a22122432e8dce891312246eb45118a2217ec32e8dcc8bf712246ea45898b12363c3368d848b1316246cc45ef8bde36343368d828bdf16246cb45df8bbe362c3368d808bbf16246ca450d8a1a19c468c450d8b06349a285c50b0ce2345a285c5831a49140628086711a2514062c18d2089eb13d428084371879140633d8c4a89eb19e462c44df89be13d421b8c3a89eb19ec62444df8cf2315a253c4a709be10dc61c44df8cf6311a253c67918a9126e24d84a7086e30da253c67b1889126e33c8c52885b10b424d857b1805126e33e8c1089231434248857b1801124633e8c0e88e3142c238857b17fd11c633e8c0c889f1404227857b17f9113e33e8c0a8893112427a80b5162a129a224cb39167d109e21384df09361244589442796722cf21dbc4710caa195c2278427089219fa0bfccff076e33f20bec17d02fe02b42f840938716024c2fd4131871e05d40a5813080eb0e2c03d80748bbb251c456866b0d2d16ee10f81390c12181a2c6c38f0b19165e30689508a6f05142f7452190f621f42ef85dc88f3))) (q (ReplayFast.packedGroup 6 0x27ac35049938b9e1744202494381761c023c9c60b12851e462be895d11f2213a286c50d0f25129e286879088e311c4253444988922dea05ac0b516f91e4e4c987928b07264c6a244f58b063364679449b8a02225c1db85110935137e26f889709ea31b2503c4df18d1265e26f8c668b07160c4cb450b99ee142a243c487129126de1138a4893630834518498d841a281a358c7750d6125de27589b692e3243c48588bd131925164a289508e7b05d44bb45918d6a164439e484182d62102246c94f09d61232207c00d081d0b261648a58866f0fac19b455d9aba357c326855c907f0fa441f493f92e225223a6c281127e1d3232bc74b0cad1abe35789b094d31dbc3b6836694cf242c3504a658572182c1e9880294c7243c2c54a618d6e130252fc25306cd29764a885f70925296e477895094b30f9c48d4a5799ea142a52ac4f10d41294e2918367054a1f2a528c7770b4e14ea527c46d07a5293641288ef0d41292e3ba895094932064333884e948f251c2ac899a948b198432c4a43905e2542503c1ed0ee61d54518480392820bb237ac8030de91ac647a86b1140d26c62c889b082ff0f341d2417b82fe1e42028c051129104fe09f817a80cb019403581fc948302040754a3f99ba28f64cb8cf10b0528ee38c89e8947322146af45cd96da17345b7407380e602340fe406f80de01e40fe46c196da2dbc34f86c08f4f1af435d83668f4b1e943d3884c946f0a741bf48c18042007c00c85ed11810dce669837319a928d6010801f1171255e1408850924734e469f8d570f561eb42b489230afe1d0c4ab8670946723ec36d424b849627a638189e90e0122be66588af0a1528c631e87470e691aa63548500945f1c0c380873113d20852516c7ff0fed28ae4a3819f12ea06724eec6ff13ba1c1a514c669115a2132167c2cf1295289e093837a944b2ec45e3410995820422460c527118117b610f85ec944700ec12380e094430cc426a84ca943f106c0858422805f0ec405c802e943b1994426478592a213ac0e884c28f031e043c2836693631e142d4847a866f0cdc13e82b51235165e48585968abb10c44ad4297852e1572174c2e913620b9a50dc05300ae0382347c6830d1e0dea50ccce11ace33d46aa850b142f264c6a14a1593620d720a7c14f07a9284e4a78477083528464a784770845283e2198883129d28362eb85d506cd20fe0ba883e941704ec4254a098d7e281e48788e880b3252c4a4804708fa0bfc02c856e940b23bc40f89e09407222c001837a94031adc47a88e893c3213c4f0885493ff1afc48688e8832f00ec0cb45f1857217c24f9c135043e17624f3c00306fd276e398826c93b31d5439a49d7808e02523abc7550ead260e10b89830425275609b824703f1274e1e0884693a3272c1bd49cf85021d1c1ac47578eae106a4e6c24f03f1272e19583c1006e0b9a38ec71d0e32038401b49c5806e0dea4e0c25b034d26fe40f890b11d11c5e40f89be84e31c4438b86e484b309641538270937f242c2af88e8937b00ec23582e493730ec419a8870936f254445e87830b1526ce071806f01c918be315862e935f065c05386e4935707e405481fc934f09fc1764107820a041c4ad49a1826a050c379499b928e19a4456869080a301444a54297852e252a084c241092e042456a49258a3a21e2439c2e313720baa3c7c4d506b110262888b5b1292251c5a381bd08122d8c5bb4483890621ca3a0c4830e8105fe0bf878e8a0324940bf85008bbf120c2ef458382fe160a3a5c5110e9515ee44b857a894f225c25344df912e137a3b3c8970ecd1126288844893331444204404b876e144402540b58a2202d221bc3b7112e144421b8cc28cd714441db866a8c1314441db86088cab0edc28886548c1b0edc288860d17ad137628883b709b9123e28883b7091d125e28883b7092d090628883b7048117ee28883b70bf62eca3aec00b0eb91eb624187ac8b13120c2c4474589061d122f7c4830bdd19c624186708f2724943c94791924a1e42285c17f0a1514360bf8cfb0a19265e4928d329327249469a45c98b8e17241b34991829e1bca4c7c3b5007d26364a7898b82a2085a4c3c5af1795261645388ab12b925fe4a083e312b525de23b814d034d25ce091837a8d33251c34c89e10c7525c60d489a1036125b61da803101c525ae187803705d50b0e15e82c306a525a64a886bf121e1b324b3caeb0c662ba24b2c13b0cd208024b1c10f021a182a4b0c6bf0e5a1bfa4afc81f1032214a4acc73b12420d9a4abcd671ad2176c6a68d5092ab1d241bf49539aba222c6af494d876e14445ad84dc928b2094350494385ce2506185830d12b524f62898291060924ee072897d01d124e62b28557064124de0408221040124d601d83c10bc524ce0a881ae92631c0c38385d10acd24be4a5868b192124b63458c8c925715a43a1857f124524a64418435129d2486477875b8e8e2132005c5110eb624a45ac89271242002a494c4490015249e0de8b44924b34a41f78d2a8a232c3409d8b0e8907120c4a543b7876e00f428849239b8e1222490c4090169247e034806501cd247623a841a9117222c444837e82132bac0848ae88dcf0ec41d242ab904a23a2154c62304c21872020c2ab055100b601680410dcd246e14982768c6b18dc31a895c922313ac2654077811e) (q (ReplayFast.packedGroup 6 0x7ec4ca81fc966716c45cf4b318b62198a597c5df165b1a942bf4b2b98ca31da594c66315c12c9e51e8c6319ba31dc6638b25991a2c8e5848cb2925b24b45844b2188da256a50cc1390a25120e50c8482963f331c51f447197b611c2159c37b0a260aca58eca171aaa359c338892a8ddf0adc3774abf84922afa58dc5a916112c664a0897585da25d417548778f2e285c43b8482962f35744458d5e948b091437249ff8ce62912463c81d13fd19be08688c68cb7196c3378658805700c401549ff91de27fa1e3c24d078e2afa58ac1d30dfd2c4e1b385918b4e1642500c82f12162802588c4cf0e7119f633d867c8437086c29585a10b0d2c3e1da82e494c3134c4ad48f592a223d45304b0d8d6e1c02201c09106f50ea6111821d0752100a585c731042d2bde3a9859c8b1f1af42c74905920a2572472c81d100d16a6637894b18b61a2c472458f8b52163a579c5ef12552b7e045837a95771dd455d492d98de252c6328c7712591b4640a86d08433087410c4abd8e922b7a554c13715352a7e45e84eb0d4108ee5de823b177d225e534886790261fda3a1c9510662219a288c39306fd04b61d4895b05da04b41d245018b56245c5434491929e352c6a88abc889f1d0c2bf4335866a2aa45798490876f0cd45548af3153e140444b83b70a22113c676442d866a2bdc216492395ee248a4a6caf315522532241caf7090519f619a867c8ef30cd43bc4585866a1612025caa9009510de19a8aa915e62a7c21b466b95522bcc335460995522bcc304465595521952306caa915e6183226ecaa915e61372247caa9091d090655482408b632bcc2d845fb95e62aa42fd475d95e61d72005caf300162e445d3456995ee15a22bfcaf70afd2c2619a8ca2960f2bcc5c74b0595e62e324d4c3351949100e1768403025217b2401c52b0b2913264a884c91352124a300c5c10c5e1802377c3a910051bb637686ee908f0ed4423492b95ee1d14495488b95960e4c44548438292087c325884304252c0e003895a909f04ec42789f914152b360438acc960322b444e4aff88de1b920cbc46f115a065c4a3477b92a21dec3ac466d8cda11c257ec46f113926d64da82e295f7162c4fd8aa095f304ac513c0c106f520c639686ab1061164e01380550b251bce0458057144d050e05f80ab033d04ce0a181330de52bde57b894f1b5e24646d84af79b5e13c46d8433599320cd464d4553976e154a57ac7310e0908fe4a8882f0dad08ee11f823b06f52bce5c181d31709261e5d48bb5130d2bc601c82e695df01541bd4aed876a1ee2573c039061e0ba2572c0390be12b8e50b8d5495bf21fc42a45bb8b762b7a570c6770af52b7e2f6837b010a0802321c247126d19065758ae90c8619044ae4aab879a02cc1ce47b9879a02cc1d047818b961ee239ac3670f021cd224bc5ed04310426554849702112aa655480bb15552b165cf8bb1158927be4cb8c7a92cf1acc35a8366846f144c11b8940892f259c24b47bb902e16ac2a747b98e321c0a083c107023218822bcc52b0f721eec15445158af227bc28a4add8276213256dc17502ee14b21d5c3c907560e72535c66506590ea61d48a6a864f320c1938c8494ff11c45e38bda893702b41bd4471953e11c2248ca9f093510b654f875f176e10b45e5876717be1dac2488585132e1df463d817b19221e5c6528a7f090515ee54f857a95b32a7c2484765953e1d9256bca9f085923ce26b86a086c30d841ae827f11e5134626684d103752b4e26883d280bf017c031820e95a325443c186cc8e1317043898708959f20a452248cd9796154c34488cc959b135c47881f89597283c494837a959311a41964ac796da1a8c5b74ac58b5e2f1a561c4691095280e4948a02946f099c51b86dc957f134c1e9479f8f461e7c4264abd8bb6358a55dc8ef137d2ae6386871b12b92ade55883d6956b00141bf4a03941e280a559c08101d90296052842491830204460491d923a253a416c82d0b19284e4a7815114252ac6111821d12b52abe00b80110a592ab610f8149130525e64a5830512f20c02553c94b0902013c17d4aa38ce61962068caa3129d033e06880cf05d52a96243843f11412a8e2408540954325443c586cc88df11bc4568946953f2fa41278be6816b02d45ad8b62890f121c4a54879866221e24fbc84b13ee213254ec4d711de0d7231cc6390c7e0dfa54dc1cd07d2264254cc087048e07e44d2c9a503ed2a5e412880c952b16ac15443b9874a0ee41d5895a952703dc07d835e952304ac092835e8a330d4c4308518951f251c388899a8a83253c2758540951b173c2e883669517252c02783cd05f506ee0dd81b712b52a26412856711d1163e2c7847a950f1f044f887c2950b0dec2f68085150701bc0398065015d2a060138055035129fe65b8d67199635546708a57142d29f65a38657128e2ddc5bc81bd16b213e24afc2b712bd29ee39685c10c4529e62e0870894ef1e1c29e4a758d0e3372536c9470ab629b2539c813102e0e72538c08703f129be295837f0ea61f2a536c2630d3129ae1d9895a92bf0eb41d1495591de20644af8a050cca25524c0c1ff1302080252cc35f13020d824d6c72d0dfd23e6456889c8ec723e41e8475f8ec61d7c5de8bbf176a26b45d44a498ede2272168c84d05a22142518c4d711de1e124f5c9510982) (ReplayFast.packedGroup 6 0xb2c5f6813111f7141c07983f317d104c628381d102622faa41ac81914d60a123cdcbfd07ca0fcc079886107de0a045f685f70a5a0b2c28383b5074a253c0eb807b0de216b43b885870f9a1f4410d8bc5102e0e2c2e9847d011e2fec395872f106a1e6c47d87f697f72fd415488190a5627841dd883d0a2613b45ff48fb8cbe29a23cdc7fd0f362fea41ac835116220d447d884c97ff2fc45434bfd8262141c0e88bea97f715f44f04bf9824617b25fbc11500cd2cee43d887d16752fd6028804f0c392fce127871901c52fc614b830097d70d541a5849295b713ac0a8820e931713ac4c54a618e22259c3804a2581ee047c2fa4a1d973a28942384a0988ce0ffa1e3c463078d0f7e32b83df16090f7639683dc940b03dc08f8978900f16b43df88d50f8108c611682310cca28dc425472182ea0d4a098ca090eea0a0409883e5129e28142e987eb0e4104c65f682cb0a0e0a0423e8131067a0cec56d845f08de23bc412884d0276206a098c28111de2094456884d027623bc140882513c228241da82cb0a0e174c3ba847d03a204c43f58961143a174c3f588610002035c068887b10fa201a50ec3a507960f24390894f091a13ac0a8891102be10ac2098a608e4321ec43e8721100f20942e98813170e1dbc40387f7116e14c2504c3b51412141c07984bb07e62fba504c2cb0a0e1dd423e88ef104a28240e888ad0502213409d8a1d14522fb4098852d17d52fbe430887097db013439f4beb83a223bc5c883b50eea0e6443888170176218400080d704f2034423c89bf170e237c2b280030aae17b42ec849f108a16b415486250e621be413485370c76190c1bd4be990c214ba5f3c6b70e222f9638089df0e0d2f8e3898be18b961c025e3cbc715b12f7e0848b7b15812afe2e08abe97bb00ec1da80e4921b01cc1bd423f92a21afc486823e97b732443bc4b5f95c21a242944a2b88de21323b2c1b514550ca615383288967252c637868b16bd0b1e1638764891312cc2444bd986e61aa25ebc38f10c116962d2861c97ab07445104ad399ba142a0bfc0b302fd2aa65038c7a84a309445694571921613b42b8417182e22aa24c6cb410ef226324b7c17b12dd27663a389d8908f0b0442344f789ae23bc2494495892a13da5e8caeb0c722ba25e7c743138e15c25e6c9c709252f1615b817e82ab05544ad4bc3848213e25e0cc91160d2eee65f867e977314b420b4571866215c25d9c03b076a038a5d7c4d5010e07f2588c4e116211c263558708975b142c2864bab9a721bda5aacb95173a19745aa4915922a1b42294cb950c1216bc57041db83b614a25d3c4d50f092de63e987c8865309543d3432389c2133c261423795620ca41914235846e08d44a045c780420244051452984b614a22c7c5c70b1d2b5e6ae8a031abd0aae48782aa8a370cdc28d83529067160c49147658676246a1b0c3c106c1196e41986b30cb5137e3b284de93532b5c26f47678eca1d9a2b4cad70ecd12ce2b484b2892b15a424a477993521de25a0c9a919712c1e4d48cb68893112458340b5816a2c1a56ccbe115b12c165bc8b0495f7074c38045ff849e17fa4dbc1cd168126c657d8950904708b44db46ad83da26c21fbc3ef07ed0fd61f783f48767208c35640b188da0eca015c0b100552bd605d8af48a2b14544a74aa588de2a92078c0510e6203c4310473d8e7a2522339c6bb104619cc2c6413d827604f2221c05108852be60468af88cd70a742a6457b8cd615ea5d2c4d515312dae5758ae916d622e25cdc331076221c25ccc72d0e09024e6708cbf199501fe03f8092972f251c0b587ae900b20145194b9382da05ac1a9460d8c1a15ea5c8c2b7076a2bb44e18aaa971f083c0358216971b1b1c5344b2386622c8a5b8cb7115890c8e19185ec971733745c4ccbf198d1b8629588190dc20dfa5c3c56715752e1609d81f8800b0dfc00285ec88770cc421d4b838f9e14ea5c0ccb5197e331a5bfccbf19952c761d8851d10e126363be8ccb02f633844b7ca5710ef352c4a78d390bb621da14ac295150d19de2d8865c843708b410d466b8cd616bc33b48979a96253c2ed87971a722c723ffc33112bd1d4e3ff85c3112d1d3e6a88d671ac615fe338857e8e431db44c645638ac61d3a370c7530e921c820cec19d12de1b82204c409160929f653e8b0496fb1c1c4ef87009613323c5844b7b8b821cb455f4b778baa29a25b8cb71178d2c8e1d683a08b5316a45914b3d8a2625d2352caeb15d22cf445c457f8b12177c2b486a5096615fc2444b758d562dce54689ac96e31a245d449ff93fe15ea5b5c0050c712da60cf813b109920e641c832c80bb017407145358e5a14d2522c1b714892d9e2c18d5493ff2cc433b46ad8d5a27fa5b2cc5b129631bc345867c96c30adc4a54b39968e251c4a48b5b037a2ce25afcc77167d2d763968b5781761bfa5aac5af178d2d4e25c84a303f100d601a819e8827095c2094b5197be2b625a7cd5d1596357a55fc6ab0e261c121d9c4fd07662afa5a6c7b50f092c3e01d8b0e90872ab44214b4b8c7a22825a4cb7716092d0e44f89f91135269e18489a6968304dc4c84b3f991a2c2259ec3bb0c712cee21c881886470c8c5584b3989f216c259bc1d503ae0d4a4eec6bf13b92cd63c68ce102f6295c43b448399221df44d4817b196e1e5c6658482932b)))) (q (q (ReplayFast.packedGroup 6 0x23bc3638a8909da287c3df8134819f11f4283838b129e0b1c390845f08c22fb41a9883f029a0ed44b583c71622033c2a084eb00121e144d0841303d2258c1768845079201b44bf41358bda25c2067c20d03e61af45b940c7915a066c06387710ba6086c0678abb12aa1b14534881f13b224e45c340cf8a0e07443a140c78336031c23e850703a22e4445680f7108e0ed440e84a5038a08644778bfd12162aec4638abd0d8a033c0ba87b708be04ec09a8ac912b221ec43e81ef102a203c55c81de8433141c0e8874283df237446f8a370aae159437c88630d29033e1da896b17da141c2968c3b184a0e6414a827705e216b41468873019e17b406a849f03f9077e3488a37007a0e4c2898872838b141c05d8b9a818f11f428381d1172222b407b8847078e2fb41da833f0eea0e6c27b839907b6124c40b83c9079613b4267881d05da001c0ef8243018e207405d89f10e5a16ac1ee8b5d0a020aa43818623065215dc38d88e504ea18dc45a88b710b60f42063cab104ae031c1c7817502961edc291845f043204ec2d68ac9150e216c45281af04a6071434a40c78a0e0e6427b83b50736211c430829504ee1684178857710e6033c01e80c712ca09b43518694833711f41da80f712d62fb44a782c7166e107c34285d31026066c47788070d7e0aaa0cdc68501ee253c20f8bed058e2cdc23e8507076a25ac588869d071e05d441f875308be15040048785033626840f783910dbd201e4a7854109d60a5c14885ed1316201c42246df92c6290236cc29106120c1a34ec50717da0b1c59b852d03351a1607b894f17da0b1c59b847d0a0e22b41da896b108e2e4461d838f02ea20fc22f813b0d0a23bc41289590ba230fa342c0f7108e2e444a78bed058e2cdc61d883f027611f4283817508be05341c7841f115a0ed44b583c7162230f43428a31129d1a1661f8827113218f444a89390a82123427580090f0a0a5c4d0888b03d20e4c4b18ac30e920dfc620872d122a2dcc38186d90dbe1b8c38d870d0d0a1a742ce4c4188262114176894100da17c261fc94f107e04ec0a68175071e2b24426874706ce123444585570aca1a5413486a3035e1cc43134c3d929e2fb407b82c7166e30ec41f813b071e1744546863d0e8e28c4426441f97da0b1c59b8507083d127e24f88449877141c4308c24850b0aa41424c398b421f0a61bc14506f530d6148841c8c0b023c422404195d62f443028603008116fe4a881d30c52162c37f81770e6216fa509c94f12a2284c23c8a9f0b161b1c39d43198bda0c645584c338f6206ca618c6bd0dfd30be430839a910b222c4428ab904cd2bde34f8ac706fd27b638886690db912963328881065908e60e883ef15ee15dc40c84a513da23fc1968bc5000b00141eb4235847208d2616c2970be930ae12d86b8985320844ec49a5849e2692613c5ed00c22112545c29715152bde40c8577065a20f433284ed0a562bdc1bf4c2585962fb429749a19342308e148837a8aef20644298abd0aed0bb64a0860b05d90a561cc852f102e0a5443040f7859603da610ca6911c909ce310827316751e6e2f6879b06f5187e31289df0c3d172638c85c894f31c6453c4a6392a21afc5314c1f8b5a1f2260ec5ed022a2ac260cc72106a601342a145c98b921c02606c1c306f517c61e483e282631cc460140f78262165c07b41e38bda078c4c7434b808e0bfa07bc94f06960fbc098895111de03cc1f4886117da0d4c1da87750c5225a43508a9f00f6253c1f7828113c2054423e8455088a304c07b8971108a25943988061049e0e6c2e9870281ef088410f85f1006e03dc2f6434b826225443ba834b0d6e1d621a5c13112a223bc5f6828108fa0d2c05b8c0d103604ec609c8ad104a2132606c9510eea035c23c8a4c869704c44a7815105020d2c2e988130fd630344a8877509e22932606cc1107a90d2e60683b507420d2a608c95111de1dd43ac8a4d104a1b1436389031212278454188850a61086612b8218981b0f2c1e4881708fa04c44a8877517da23bc60883b50502303427f8c19052e23dc4128c12983311f409889510eea11e45264c179aba357c326843109dd303640b813112a223bc23e8c0d129e05443ba8281115a305c4a888ef0eea035c23c8944982f305c14b82f111ee30641ea84131836117c17388250e4200dc609884d00f617b412689649837118c230860b08562ac40af83d7109530664a8877509e2293260bc47d026225443ba847914993056087811506f5304e4a7815113c22a7c1ea8413085710c4215895a982325440e986290b16035c23c40f7959603dc20e49cd838206fc4ad49a5934a2732607c8610741165e4a887750b2d303609280f7180d302e06b8720949b29344a844ef92b62ac412181fc801313bc12e8008981302ac0fb4c07929e05442104c05852e1672601c7190b821c0a600c8a911492ffe43083b507492ff635b8aba97f7205c29d46af8baa1aba1e8c3d112b92c4e2918b128e4305dc39042d982a6069a16ac7110e0d08f616a82d9127508e611e823906f51a7634e842896230f94588484183aa21025f5c927169128e651c8d5c97d3075c03a4bc58cca22044284a8394d21fda535c3cb073920d648b86730b561cb4543853d052e2a3454585ab0552245c46e8834823f03dc08f83008f37020454141318f36) (q (ReplayFast.packedGroup 6 0x11c61b4029835e00a40d3488b8e06279437f449f893e227a07bc0f7110b267c0d4487d87621ee2403c80712a121ce0e986b70c0d219e456803b128d218e05d85cb126920fe430896d06a520d64128b00902b25443c1880794c627ec4b447fd852e0bea3e2c94f0f6a1ede14880d08e77144c09a808513291bbe666878d02f61e5c3d68489089e19c46b38d55142e295c36fcb8919c51af626b84d50dad1a7626b88f109910296052841a8d0b1f1c61687c48cdb1f6c3ef895c829f253c275814e886f252c502830908fd0ede21b86a9076e18de3438caa81cb00dc08180e484ef09dc238460d99be28f2195c01900da028a192caad008908de10f8221046e0c94195837a8c0b0dec289829112f10236042808d132917ee233801900362b92189c313156117c61238a7080e301c404645bf836a05140d745b1877616e22bfc8f10f0626fa2bcc94902de11f41554557848e17b43cd81390bb112466a58d411aa212446b4857e83df07bc4a844fb929211f40278c2a893f27f444e435b942a0d6a046c08d142a127a27bcb9d130e2edc466449f811a01c41ad4479849e074c380439f902e204c1cf427782121d2c5b18b49173e17ec5b8827687d30fa41f3886088d329144a344639ace109e338892a883f34e44c64407876205fa1e8c8ad11390f1e2d687c6877b18a42f6860487532ea4306419d833a251a194c6ab0dfd0c1e5b68b6f1292109c60642ef8d7e1b32176c9510f06191216cc95112162b42155c1b9008e16da14ac33115410a365ca8ba90b5e2ca2142c7fd146509de084874b16c62d2427c85b116aa2e5430485af0cd909d600c801b003a117211cc0bb0e0508d62f78bab1ac90186165806084330b2c03041ef89d6151a0f4c13b134907165708b650cfd05963b8886681f30bfc07c82fa82bf1c645f040f78e620b62063c813050902ae4a884c10d42074c4b84075809a0d4a030c0750262031c4a888ef01560fbc0af89eb0b2e253c1f383e917da0d4c43083b50982074c35088bd02a2104c00480f712e214dc107822104460184289847f0882182c1e483a482bf031c3ba895081b71cb435f8a78815702ac0b280c70b2e253c00483b500ea03dc23e821d0442088c10f85ed0a260a44603812b08fe21cc30580db0be102ae0638951104a031c4a888ef02be01d42e08597129e02ac350813112e105961da80f712d5057e063877512a104b62b384c0815711f40f78011009a16fa03ac0ab08aa01d2083c247176502ae23e80c712a21dd42cb894f02a2041c0638597129e02ac148895111de1dd453183b501ee25ac2f68847038a11f45f681ef00ea13fc0048151080e104c096844700e904b617286ef17ce00f40af842f07ae1e6c12788ad0d21041e21184f1149902ae23e80c712a21dd423c8a4c80eb086440981e9018e2544477877514c6165c4a7815101ee11f41da8bed001209d41f783e907ce23d43508a9f0c520d4c4308413038a25ac08383b512d601ec4a7800902a211f41e683c9070601d403b85ad046a0ed44b581c5159608e423f83a90a2602ac21785d9040205940964235883a0a5c148854f0bda0dec4b883bb0e6215e2083c23500c2211410782210446087c2f687310a260a4423f8307083a118c305805115f2041a13ac0c712a223bc3ba8597129e2fb41da821903d211f40f787eb1026031c4a888ef0eea298c2cb894f02a203dc23e8759149a1b1436384f108f225ac5418a11143e0a5c60885ed0f32307c4224107820e0f8a11cc4630c162b24558815f07ad08d61648bfe8433031c4a888ef0eea298c2cb894f02a203dc1da8bed001208641f783e907ce2a7c11a862910c20d4c20983ab00c221141108223043e182c289847e84330ed4063895111de1dd45318597129e00245f6815101ee11f44568a0903de09d4063895111de1dd453181e901ee0f2411c83c9115a11f44a888ef0eea165c4a78bed03de00241da8151149a209427884790826284450f8293043201ec05b898f184e0e6a13ac39d016e293441284f11206242423c841314220a4c10c881b077a04ec196896b110908e623e895111de1dd42cb894f17da07bc004824f049a1c0c39889510eea29344b881c5156108d61648bee84331c8440d845f0276118c215832c83df25440e986290b160a4c23c41e9818e2544477877514c6165c4a7815101ee11f405d85d10ba6173c1d5873b076a2fb400488f509822a7c1ce839b03a6159c20980010e8e27840f783e906a6018442282210446087c305851305de00dc0f4837a83df254439d84c103a6253c54f815108fa22b45098a1118360bc423f41e9959630d20f2c8ad103a12920efc5850ef90716230830d08fd06fe27d83c6833707442718223042905d61da852d02fd04d6184830f0469033e3968c30818f031c1f2894f07e20fcc61d877117da14b42fb886117d216b42c387cd0a0e2ffc1e583c90436204c2e983b502fe01ec59b83ef01ee25ac42383c7019e11f44568834819f01dc09a846908c208e455882a90e561cbc067866912ca0f5c12184cf05d904d61e58507076a05fc1e3847f061a0bdc11b85130776051429582a90e6224fc10b81bf09c604b2067c4691592099c38d857c818f141c06381d1041a079407b80cf170e1d0a067c5cf07160ed44b58bed08fa253c1638353029a033c3bb820d03ca) (ReplayFast.packedGroup 6 0x13ac0c6470f929211dc49944f189e224644a7470985020b92116c22f045a2f42327c715050911262248b6d016a26645a38b4513462dba21ec3c110110d4601e843c869f0d441a7418d831a25421dec89512910ca600a83bc83cf1cb41944175856e05d20f1c1e703c5178660c894889bb1dc43a9427789ba09da118c231128d16fe05d8b988657008419542ab855625222dac5bf12910f1615c8a0884a30f1412845a7979e25422c8c72d0e110c8e19189508b1f2e9c4a845818eea2802276c487117513261f681d9132112fe4a88581097d13064a886d713ea1302257c8e712a1127616787fc859b0b3444842c787d60b1a23dc7770b1d0df63bb8590860721d466942ef94ce2542157c1ed0422254448585b48517007400c83068513008c00f830684e71adc3898be484df00ec3d7420f8e621cb4107426b928e2e5c41d8352843300f4071420789ae23c404389d480670c1401982fa83ff1ecc4a341858a16337466f8687195619fa07ac8b111da1c92051c81f14cd026e177895081131fcc3b7876d0112026c1c8838906fa0b3c05d80a301ea2094456894b017202dc53088a10ace1bfc13587590bc2252404387310c520a2a07ac2cf0fe61dbc3b6894b0112026c0518825115a0e441c4837d0176298445085670dfe1c044a481d10e62093c10c80b7010e0a2a051c39712a207443a1409b81120e441cb809b0992254426a409b8eda1dbc2b380bb1126121c044876d0ede0e443f9839706fa25243df894b0172250c530824f013620340e8824f1222132c4a78b8713ca27ac5d782071501026e096875909ae021c1ac89a504fa18a443089d713c902263b6876f01120e443f9837d01760fbc04d856714c21bfc3808731115a028c25e84af030a193c432858d14d1028e2b383ef025a1d6426b808706b22694079809910c102761dd86ca813725441f7894b0eda1dbc3f7838906fa0b3c05d894914c2074404e895101761dbc3b68a61146207444a483ef12960e241be82cf0e6222b404d85ad15b6253c05c80b70bee16842d388a114d2197c1c782af10c221fc40c885d01ea000c2c683030df20c2451b85ed0146091c29f849d0f35026e39889510ede1db451889490fde0e443f98397059e026c1cb839107de1cc44a881ff12a213b42b941ff88f61f041f983ed1142216c4a7409b813613b42b9409b8ede1db44a48951017628c453081d112960b3c1c487f30fde1f0414b8303061e0c242f6837d03fe0c3c18485ed03a2026404d8217093a17620ffc2af07ae135204ec6ff0e06093c38d80b9016e046c2fb894f115a228424388b7013a046c4a780b3071e0a2443082af01ea0bec0288272813b29a41378bf505f60bfc07a830f06120c3418588610bda027404c809b03fe069c26784d30fd9166e24388a088f707441f7894b07121f0414b8303061e0c242f6898b129e216c45083f110c10abe1f7886101e60cb404388cc830b02ec3b6876f14c20fbc4a5808907221fcc1be82cf08f61c04534824f071e02e405b811b10c217dc4a780f3114225ac32f858d10ba0cb44f84089929202240e9818507221fcc167894b039a0744430826b8c8a253c48d418d917a25dc4fd86cc811306141cb8743017602243888b0c811306141358a110176063437f873101120e443f9838906fa0b3c380824f016e0a2e54b835913ca09f4390805884d702ec0c686ff0e6206141c887f3072e0e241be82cf0ede1db43808a3114c2093c3a1828b06fa1dec4a58089170e253c3db848102a2262c13585ec8517209454b89eb13ca22b402b80271142121c17f426b95021c720c6c185072e1dbc3b685670e8506160c6818504d61acc534418d830a1c4405d8700830b0fbc04483910fe60e5c1be8a15030a074c3b7876d03a221844a8812d0d9a03cc26b88bd107a0d620c2ca15030a02241c482cf01761dbc3b6894b031a0abc0c6876f0eda252c09d80890fde0e443f9839706fa166c456870f07de018441e87a3065a0a2c450470f86b203cc430459b87de02241c8839706fa22b4429884d05020d64030879f11420a2c2628b87129e046a157c9510ace1c0412789ab03fa218411080f50a260c0a145c9c709da253c42d87ca831b1dbc3b683ef0fe6135c09684d4830b1fbc1c887f3072e0e2405d876f0eda06141f784d7025a13520c2c76d0ede252c1f78089059e07e40fd824f0e021c0c13585670b361cc4110821f14d2254426285130516271c276820706060a5c13d87cb0e461c3c1578487111a28dc0c2818d035d28c63d38b5c825b04b44a84a158132027c1c783ef01121fcc05d8a6904d61c0412781f91019126e0d7802909350c0e4a5830312f60c1248dc27d123515de45685769427242c3e547258e4a1b6a1a7c281069e2e144264a1192960e5c1678a0900c2251a4fec951166e1d0a4f8c4d503a227924f5c0870e22093c1e0871d13cb021c1ac835d1356048c3cd49d99ac6366c579499d929e10944ce8420935b021c1ac89a1904a1af2351c6a30c75267e1408358931b0a0456e487599aa0dcc43a49638a0a0f2c1d149558c5e0dfc2d08624927f049c52c492b84fa0d6248ac6bf017626b20d5c04703550f4e27f83d291eb0ec403e835891cb0dec3d881c907c1237623382e8919b13541988358918f074420948998e26259c5f247b78f6e253a44ac5b7035e))) (q (ReplayFast.packedGroup 6 0x31bc3458c5b02121d2c05a800b07be2e8c3af89870ece1dac5d48b9115aa2bac4a68ac515b2265c63d8c910ef20ed467486d1105e075419888710956128c4228bd317ce0a342388b95125a2d945a08b7f196a1e346638ce314ae143425b8bd315d620bc34986870fa21f343608cdd157228f4383858311a212445ad83b6892320bc6b78d411aae1eac2488747115a188442f8854896f021c1ae89cf115a0db43ee8bc513cd04d61a98bfd009a00c40e882b7076a20bc25b84ab094613f44228ab1026a11cc17382eb08de0a0408f8bc50bda000c46f85b9010e0d725fec3310735279e4f385ec97f70e8425b839c896b12d425d839a970f0e3c10885d30ba2170445480bb05860ed45fd8211170d2fee43c8bfd17ce021c5fd4bfd926a251a454c8a90176174c5cd894a915317045fe894717ce141c5fe8947106a2ff425b80bb17d216b403d8013001a242c16787f511520ec4340881714ee2fee25b80bb13be24c4127803f13e122a64a384b701762fa42d687750fea0b3c25b80bb076a22a41d087d117f522a63ba87f5059e141c4178693096e242c05d83b50742205c29e87c70f9a277c3688ab912611a4e454869297fb02ec03d810694eb021c4ea4a6b8d2e29d24e0c7310dfd22164a4848102a2270412d804f1109167e3b9859e8a0b0b2c2828a6a976b00f401d86908eb723fc3ad4a0f976a2542444c5ab10261f023d1ccab0d2e1e8a2bac94b059615d2288cd5d1abe22245078511128e2fbe0de89488f171e2c4a84b0989aa141c1f284ca8cf72c24637867a82ff0ed40bf4be197562cda5efc3c1125527064a4804f090227025e7c94f05260342393c87b0e4d1f0e2d587c2979b23c43a943d386d60d940dd43af89b609241d783d297971e9c29a445f8582141c22f4a3b8b9628ea303c2470c0d17f604385fc977713c448584be9773251c45683e0976f22140d34bb587ca2b92231cc6f12961a2c3b54195942e118a0bec17d0329194609c865097570f044004315862a0c4a5d3c3b5056e2aaa57cc94b079a2be2559c10115652e6601d8467076a0b043414b8589ee2d42510c4eb1441272626289c90a8d105e3f28416847f135c26a823e96e300640108a848b1316244a44b6d80660dea39ac7550e69027604e83028a83251c2ac8698821725244a7848d0a82042c0144a099412334a420c3ed10812d561d88c2e8ed31da46378c7a89f3042427c480582a2201259ec4fd0a06256a4e0c94902a22702241c9970ed631ec2c28482945b1dc451645a596c62d2216eca8d0b4a0d9a16dc3b5185d0ac616e82b105b625724d8c775153d23ce04381fd175e23ca16cc81f05b11bc603e86f0896313c43c584b113612636237898c9043081410181b28eb720843ad4b2d8e5a1c12594cbb517952c0e31e83d094230b3c5734a0b8bee0f12288cac70a211b5e35f86d6936b135c0438358925f22b44504621915a228223fc46f032e11fc04c80f306a5083e31086250b5a083a45dc13b141627ec42845df890e11f44504589828a06d40d8406b90ce11bc4da402982a200a44c58adb00d622ea24acc6f140e31ec3b4892f0b0a2c1c665878d02f61e5c6708a57142e35546b386710b12125459685df1ac6354469f8a3d19ba2844663466d909e278442a846f03fd0da66698cd506d22c0c3364af992960a4c553480595f2252238fc71f1009031e39685ab018d2c4609d81370d212be624081a6936b26d45224af38a3a24aa577c15112912b964a884eb097d293e26d8a4e95a32ee44a84ac984fa25d2561c2b7075a147413e87e912be0bc44ba428382960a0a550c3ef088a2bf253dc94b0a2612041a5886494f3144c148830094e3121c014440d89d212142064a6782722cf2530c95d101e2552057c073010a01c4057448b8916110a408c46f115a20424bbc30912ed2916237886705c9200604384d512551b6e455871f100223b436d4a3792a21b1416c4a3392a21b1c176441f92961a2c6488ce91b3a12cc20f4a319136121c0d349e390aa278c428441f997e107a508cc6314211a6e334869a942b21441338818922709fc4ba46d192261cbc45b86d0912b22544a84a11896632ca504c66d19a9029e184830f1509028605380a1036106ae4a481b90355280618785ec93d7254441782ee93af205c2d58a7a934732fc3438cc719c2337452b8a3d0a1a20ca4c8c297014925ee5ef8b3892f3073c0e6897906a620940e881d3075a14743c184c1101a23bc495808692f325e44a4804d129525e64a4873e88c735543ce846292ef09fc175426f84de251a4b7c0210046252c15c8513052211d44bc493d903a28a205fc0bf15dd032e06580c506b106c64a481af12f606c2499c49f0ba61db43b78a608ca307442ec42d58d560b520aac057025219440aa491b8b56204c39685d30c45144634f8511060d246615b8a6a82b70e7440b850082ab056c0aa48e783a61adc20b4895904a225245ec6cb00060c0a45dc49b028e0dea44ac8f10981224e233803b0d0522466a5885f1a991a7619885070d3921d633488ad0559084e2d685ab0425219649e837a907b01841e28946901325c43e047fd9a7233343c686df12dd1ece03488448f3f074c3cf47af947a1e8e5dd8cde8f3f12f43664777810e07e456684d50d411d4e4a88bcd09891c96214866d06b51c8e1278702831b) (q (ReplayFast.packedGroup 6 0x27bc5ed86fd0df624c444e82a10f0e174c0778ce90b5e2ea40e98947168a04245ce8bb114fe2c6c4cb832705de16c419389930dfa1bec498878705de253c54f88a1090e252c44e82a100820a442a6841d08662152020c6bf01761bf42e983b50df624c43c38993113a0b3c152894b064e0bbc4a78a9f01de1adc2f684710d162f4c5ca8ac10e9602d44968b5118b631bc4f785af17522d140848b9d176229fc58d89970eba273c26f88bf17b61a1c3bf82a10ba21b1c36281d31ade12ac65a8b6515c22564118885507ae01041a6866315da2b522d8ccab196632fc2d88087076a35bc13f88cd1b362c222d8c5ed1ade304c58483d709aa366a2a6c1511291097612e806d0fda0f244bf44ab999a33a46cd89a288e3074c5fd88d5102e1f042d6884512910bbe25582ee864f264c4a5868b17a61afc35b8b9515821d2c05a892d16a2316c63789ef0b5e2ea45a28109173a2ec453f8b1b132e1d744e784df117e2f6c37e86fb1262227415082cf1142174c1da80ef19d2074c6b784d711a2366c23888c911a2135c4c9894b0d162f4c35f86b7172a2b043a580b5125a2d4462d8c6f13de16bc5d48b4502122e745d88a7f1636265c3ae89cf09be22fc5ed88a10dfa1bec498889d05420a9416787870ba2174c1da80ef01761b1c36281d31ade0c9c5da82e107ae17b42ce836d11de021c1ab43279b36135c2d78b9515822d140848b9d176229fc58d894b076a24ec19382d7061217b41eb826712b20ed404383570b3a16c4379432789ae0ed467482eb1a7223bc655827f196632fc2f68b090bb2176c19388ba88e323bc65589a7196617b42ec83d704ce34e445d8b17064f224437740ef8ba633a45e986fb0dfa02ec35f86b7172a1d744e785af175235bc00c801b003a0a2c0778b59089224b45a884df0b822b0445c874b16c62d245ce8bb114fe1da462d8327006e0ed4631893b129a009c081805717b62b5449889930caa1e1c3468b31129631bc58d896b05ce2b844cb828108de2a9469c8b65113a0bfc65a82a5102e32fc6668cc70f1a338c0bd8a570bc62d1423842fd860226ec17e40ef8b8200dc37e86fb0d7e02ec2e9894b12621e1c4c986b7172a2b043a580b5125a1d744e78bd316a2137c231801d003622e402380ef18de0a2c67485af175235bc62d830f076a0adc4f7893b12d60b9c5ed8d3902060a042378aa515aa227417f804b054a32fc40b8b49173a2ec453f8b1b132e332c3c6817b010e041c5a2866315c219f465a8cc719c6295c238c54d11a223bc6cd84708a9b006c001823110aa22f42a68cdd11aa28f46cd8832841b19a447e88b113ed07ce0f9820d0d8e17222f1c3b10bc5230e4a58017002a230c57c41f58e621c0a084c109160a2d6c27c41f183e207d40714b71856e252a5afc7b117ee0dea584cd3919961e340bd8d4d198e1b7c3778a571aba357c470883312522c225a0cbb712912a4e15b894a95232a44549841c834f25240d385b704ba0f4c3d84b3980b62b6a594c507125d2c3627184e912812c2651e88bd19b9157e2af82ee960f2d24493824095b32cc44938662923b121c23e88a087cf0f9c149891c93db16845bc431d90262fd218cc9ed128d0c4e189831d0bd90c4e1898318958b1f0c4c3447191ee02d469c8cab1752090432b8663130e2ec42388b511552318c5e08c7719962cfc3c68cb302f61b7c52b8a17124628f43d1867d0b5e2b8255fc4eb03a22c22558cba90b5e29f65d88bc680c70bcc173405d80c60172120c241160a2d6c5e14a778cae2ccc5f78b4493cf1d744f3475f80161f0c3af898714ed012e47b804a940f324c58349d799262d023bccc930ef1265e6488b408ed3281c3b4494d940e31f245fc9970ed121964cb8c7c88e32f24238444988922e8205ac0b517411f0e05a8ba2801702d4005465d929a1972331c94d0cc5195e4a68b9e8213042432b474b82121d2a120c2410cad00a601489488ceb21944a54417882e25422b6c8170f850ca600c832885330b1414c84ed0cea15b445f417f856e05fa051c0a312a1275600f8b7085b30b644a849b591de26d2310c3cd13ad02f6412862080ff02f403f49c993922542141c1cd05051e7e1f7879e8e4702ec39147cf8ee630a23a8c7cf0ea216524bdcc5b05a916463d885b68ad310245ad844913aa15a42c88b3891bf2d6c224840911be2f4c4d48b5113aa25ec2b449e78ebe279a53bcb511351279e5c289a893ab2e8c4c349cf975216bc3b048f784821d2a2c8c1090b222b022b4cba3173e154a16acbd30ad2273c00588df11ee1d7c5d08b950e5a2afc560810905aa29f24e7cb5b089124b65d485af165123de5d4800b0b5e1d8246fc00b17461d7a454c52701d90f3e1e7839c914b1cb455f487988922e540058ba10ebd1eae53488a48ecf093c5f2460980be00941a9427b8c1209ea301c711161901fe199807e81ef2524398815301ed12de15b8b22826b02ec09a85071296174c5cd44ab929604d415c81350a0e02ec2e98878892320041a943df810e135414643a9810e081c5ef8352851b07544ea427b96be0ea209ac94b1292174c1da85d1170e157c2e783670b822b044ef88a9121602ec15b84b5026a0004166835303aa0a0a09ac947168a2fec40b8a770c061d541da82b717f6205c47b8a770b5a09ec1e483cb0b46000465f81350b5e) (ReplayFast.packedGroup 6 0x3dc0a6817f1a962f4c674881d007606f42ed83c1195625ec62d8ac1129631bc3458b9117360adc1668ad5017602dc65f8d3912ee282c6b782d7103a1b2c44083fe85af06b45a482d717ce2d1c48a8b5b0ad213e420a42d79a7232ac6a58bd318b62b043a58d9d0906367469c8bd3066200ec1e08cab18b62b043a5800b0d121aac596824f0e222d1c08487c3085a195c400878f0daa1b4c4fe86a504d62e4c16b847f055910565a88543092906b6560874b16b62d8a0bfc331103a0f04028845f08ee054457288e7026a178c3df89ff04aa105421d8aa30fd22f5a07bcb5b029a03dc2268b471ade06f45e983d91b3a06b40bf86ab0a6905fe65f8cab12961a2c62d8c6f15821d2c5b18b49158a2d444f78bc119962ea427c8543163632cc6638457066205fc56a44578dbe25ec637894b0d161dac2c2878d1a9620742ed83c1158234e40ca84a716ca21dc15b857b0a1608b466e881907fd1136456893281ef174c0a681ad00a203dc4a541b582de115c22688930b2103de233816f103a00ec1e0847d057216dc4e981b50d1e0a041c9881913c6223c28a80f71115102e198817e835b05341ec85d302a20144572840b16821cc4445414d897e097c547894f00a2252c2408337029a01442e9894f129629ac398888a829b1ffc5cd8331160a0f241e5811b029a05ac0d689108cb30cc41e08841010e20044308106897f12fc4a545e38f7e185c44d447787d60fb42bb445f88ee0f9422f44bf929e178c4a780510ba612fc456894714d61cc444545e39736046c510894e8ac7174c0f344bf929e196425f8a49104a169a25fc94f0cb201444a783310bc612fc2b1894f0ba629ac398888a8ac7251c3888669160228a443a86910eda1d342b18350897f13ac25f465987ca0f144a38be7141d054e47886b7103a1c5c330865902a61efc48e8b408b7f1aac2df46b18d560ecc55146a78e161ca437587368d371c4434d44bf87de209425f4619904a1ac2203c2cb080d06b626881ac88bf05bc22f461780a2121c5a0457f971e30ca2bbca93185d0bbe4a38b450d3e0bba114c22904d915ae5b18b068a872ea43ae453d8cae249c59941c391ee2b140e181bd168a195c5584483958a1d7c5a8848282ef17040bb444389a206ec27184c482ef05dc4454419903a15da1ffc09d0d962b9c187866708de255c4ba43d98d6e15fa0e1cb33156105de028873115f2074c35b80ad03861cf42a1817705bf25441f2850715a10a8e16f89048387252c57c894f0e620144056847d0d720ae435b895103a6141c19883ad0386119c20c83ff134e1ec41f8873f10c201dc2fb41c3875a2be435b8951015a141c40e894b0572074c389894714da291c4cd8669115a259c221803d177215ac4bb829f07b2185c30981c305020a8c172853d088a2eea0e1c1c310f6278a18ccbb109cd02b6028873115f2074c35b86ab063225444c584eb02a22e3c389894b075a05442408a6b056e06a44a3899b015a22b4334803d12ee239218cc94f103a2be45e9861911ee2d6c5b18b070d560c640de8ba90d6a1acc3538b4717862ccc5d88a07163628c434384dd19d2252c34588f716b62d8c58386ab158a2d443af846318de316c4f78bdb132e1dfc4a785db1a9635bc35b8d9d1a7205ec3cb84271ace355450b8a5719c232fc6654a31929e176c6378af917a6186447b8b5b16c62c1c3558ac516a2316c4f7894b0d16265c3af846317b60adc6a58d6f0d6e36744a886b50d66074c398805119560cc41d68cb3146234e43778ce914d2127c44d846f090e00ec1668a4516820ba413e814506a6218403b85129463352c6b7816b029634e451886ef14d233a2353caf9129e0f4412a896705421b3c49e4319929e20744a3894f15f21a4c4a582b70e260eb45368a4713360f44456844312ce00f415083190ad625dc14f83d90387070c3348bc513c61a9c40c839311c9070e1dd81c30d4d0ffe16583fe969b32ac5e04b09967e275a4cfc9e309ae267a582c86117351fa615e87e895f31c4c5f245258a4a07444c5460987da1822576c2c509d925fe554897e8463318c118475d96661d72564cb330ced29f65ce8a7c8c33186456a4aa391e21c5a54acac906a529ae0a88481168108c64a68230940f2f4c273456f8e5a2e3a245c48b0ac110660b7856e882b105420c8b4093ff0adc4a549cf969a25424e3c5ed12e1171e00c85c6937732fc3438cc719c233745d649a3975216bc4ff497f8d162f024acc5af14391d765d884e78b5e29fa270c4e709c2256a0cac6970eba338c28584a703291e3e043878e92631c444d247b38042007c00c824f0e221e6a03cc0790f65249651a8306916306e4033c04700cd219663188649067254459b85a68fdb2a8c1b3478781760e6a37ec8d517c90b0616083b50df91d7653587a28843253c20e89c708411bf62838c2e8df7204c2e9872d15291b6603082cd128d18c60608c088bc7135c5e645c98902013c1e686d88807100c24b45b18b8218c22a6cd5d110e357a22fc46708bd12d6345894a895703bc3bc4471816e24921a6c11b09690c9e25184a9073103f607e82fa8083170402042ef97862cc2020c0bb008224d445689468463281c077cc6f18ed010605d80410076178a020c99312961a2c35f86b7172a2b043a580b5125a1d744e78bd316a2137c62d88bf18de))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c4a784810556140c27e8151059a0cc41d88337096e1f941e483a509421ed403b88f5034e0a0417c89e3159610821d2c94f090203443db82f9010616da1cfc233114a253c32c817684a700ec0b587670a3507c604184d103e109461408acb13c505de0748177128e2a3c4568711093e094c5be896705421b3c49e41db90be278a0bbc0e904660cc44a78947151e1c445be86b70d6a05dc31e8253087505de456866907a2094c4b382a10d9e2132074c0e90a0e08ca0a9c7310c4503a607481db129601844a386d90596211c1da8467007603cc11982e707e617dc3f2852d10c201dc1d282f702a503a6119894b08fa0b2c22b83b103b605dc07b83f107e60cc45828861073e0e9422683d907920f2c074816f059a09442fb87e5088601dc20785ad0c3a1cc444983bc81d305dc0ed83f107e621841d88331073e115c07b894b128e19a438883ef17da17dc3f2807d081e16b430f88ad085a21fc440862f0c7203a401e869088af076c4a783e5046511362e98786880f0b3422641db83b620f44a541db83b60f144a541db8466251c334869d066222b41da81db13ee0a043c741db86622afc4a7417784660cc4203894a8217042c07bc17701ed0766409861702162e3c513821680bf174c39686fe80bb013c12d894f00ba05440ed405d8f8a253c226815109d612040b581d90afd01364a784eb14d60134226805f00ba2ce4071444d929e1ed45e78352887708cc4a38b0103a20fbc26a81ee88732014014804d0fc910d61e0833712ee1f94014442d933e214a047c08f092d107e1e085170921042e2e983dc80b713ac0a887e515b6042c01487b500b62a4220ac3ad122508ae0238a6b0e62222a113c4eb02a21704113822b0c5a16c410787310fca0134535436f86fa0dbc26e43ff8aba043456b419f9472153421c819e863335746af88e1086a2daa128c46504a107563a58b6303aa195429e831887a723fc55e8819107107b6140893c83871a7c56381c281df03bc4eb416983d607b45ba4143928e091c5758ae9022e28d445c85ed0f6204e40a1816886df1acc5f143619a96065216ec2ab090e2a94508889a850b144c458837a84cb0a044ba42638e5a0b72130caff16d1097e1da827d0a31069e2db81a706c108965df8225177908ce4a886b7112907c61e9836083ab2fac08441c3956a0c1a0d6c1d50a2e2f82041c1bb09a21ec4041836f06b903de0e880f6833f35746af8a3912a6221c31a417f88da09420a6c71511560a1207bc14d087603dc0bf81f115aa33a44bd8c5b158206f44a58c6f0d160b3415b876b197e1a1c2c0819f17522f4c0d682270456098c12f8bd1082a2d6c5a3840909f209dc2bd81c318c62c6c33c8b6513de12ac4eb8b7f170232d43be8ce119ba26ec52b8a3d0b0608cc6b78261107908ce6ce8922835b05fc0cf8bd301ee10ec4a585810d0e25ec637868b0ed606f40f88ad511fe316c560874b046609941f683f3035a35bc5838ac516a227bc3ff841f102e318c2a183ff168e079420c893d0a5616843ca853a84cb08cc0bf819f17a603dc21d894b056e1604343897b18de1a2c3b582cd037a20740f88ad5076a23fc62d8ac10e9610b420581ad07e203cc5838d6f148a25d45628abd06122d4435289ef083e318c2a18b5b0ca905364a387110cd222b4133814c84c323ec423423382fe252c14182cd08162b0a0cfc43b02fe252c15b86d1076a03dc1d98917033e098413282630aca1a9c119419f82fe03dc21d894b056e1604166803b076a113422b816b01320cc443883a30b7e0f2c1e4824f0e2207fc0cf846d0885115e48b85ab0e5a0ecc355881d076a23fc296840b074600041f880f3102e2c4c522850104aa2af445186ed10d61ba2226c283129605fc166840b158508ce1198b130eaa167c0ad84290e2a16fa21dc43b129e05fc4a582cd089a253c0bf894b056e0b341da834d179e2104205444d908210b221dc9470e2219a44568267029910b61da852d08ee2b42205c3b50a5a15da0f8cb91129506d63f181f1139d05fe0bf826504c606d411980f70ba61dc4368888b0e56184c2c387cd0fa210a44c2864e846722d44538726836b05fc131825f129610544a385d300a2253c5358731111505fe0a680f702fe174c445872b0c261b4440e88130ee20df42e988ff0a76086c3e687d10a5620644c286670cb6215c3cc8a8282ff253c2e98051129612040a88b410e62222a0a9c1b5107905361198a8e81ef2b043a580f704be098c20a8b4702121f0c5b7842d1666154c4a3840b19d2098457584b5029a176c655897b18b601444a58c6f17222e6c166876b15aa02ec5e980b7197e34e450585850aca1b445a88d6f16b627bc13b8bc1163632cc0bf8d4b0ffa12546ce8cd319aa1adc0a987df0fb61ef44c2440b829a0f646ce8cab01ee12d462d8c6f15821d2c12f8263082a2d1c08487c316de10b45998553128e252c5e98b5113de2f044bd876b0b0a34e41308aeb0bb601442e98b5b087635bc2058a6b0e62222a205cd4b081631bc25a8c5b15aa1bec13b8ba9163615ec659867d199a1e340ca443b928e252c01d83c102de119c1e282b9036a094423488dd0106158c5868079144510b65608b5b09f11056456869a85af0a245b540f781ee251c388866905ad0ffe5ad8bc285af251c4568691046708cc245835081ef) (q (ReplayFast.packedGroup 6 0x35bc4f78bc118ee2cfc65986ef0cb2352a0a1cccd0dbe295c69c8a170f1a14344918b8b147903de0bb8934818b2bac574822d018a2cec21640bf81d203dc4a580bf168603a40bb804d00760ed40a688ff00b6207445b85d302ca1fe444e888b00d61cac1408531085215f43c882a30ec619b4364876681ef05dc4a582cd009a03a405f85810d0e08cc5e98ac10e9620742ed81bd1ade2c045ad8409168e237c27c87c31666154c5a880f7016e262405d8b43113a222c243846f10ce01ac3968c6f08c6316c2a189ef056e1a2c6318b1b17b60b9c077814309fa270c1c28731160209f40a787e5181e11a42da814b161a020c289414399d234e46ce8b7f166a352c09940f781d205dc5e98ac10e96013440e8b0108121f0c0de8b4716b613e4599855316a2237c674894b059a02fc2c08d9d0d0e176c6b78c5b076a00ec15b88bf00fa150c631894d095612cc077877f197e332c6708a570a1a34e450b879d084e359c6aa81b51a9502fe074823302ee2f4c560874b009a20742ed81bd1ade32ac1d8894b059a02fc1ec88130ba636745808b5b168e102446f84f90f862ccc2a98b5118b600ec15b868b117e34e44bb8585028602cc05b839715aa053c07b813307ba352c5d485430462318c0608679167e32cc666878d16ca06520a1c177126903065a38ac10af622e40a28142817f05dc4a582cd01d208cc19883b1009a207401d82b7018202dc58080bf09fa140c1c2814f02a611bc03582e708d209f4586830b12821f9460781f1099a052c138819d0362026457a86b70a8d02fe4a5868b1956316c074823302ee2f4c560874b009a207458084090f8606f45ad8b4709f22ccc2a98b5118de27bc5e0897b117e161406080bb056e00ec05f8ce9059a0cc41d88d6f01ee05fc3ff83a7102e0f2c0f883dd0a862c6c65980d10d6e22745f2876708de01ac12f816b04e1054e40e889c829f2e4c44e827d00d503466ce81330ff9001e6698cd514120dc4003836912820342099c331066e046c20b40c182ee24d205fc331056e21f203ec3b5009a0ecc119807d13860e840b4881716261d54280407d8e5a03dc0ad83cf0eaa2a3202ec6af14d1016e40e88a7116a228a026c1770466016c47f804d0e2604cc27e89c30a0617041b780c1059e252c16683a5017e1f941da803b0742205c1e4805d104e1d1c3b982a513da1c0c01d894f09020544275873101062d0417c807d048a069a060c23302ee013402d813306de170428189c309fa253c0a884eb11fe252c1668481074a02fc11587e5076a00ec15b83a10792017441387470ee61ab414b875708421ed403b8acb00fa0914336405d8b8222941be894f00ba07ac0604133809a016c1b78233129e05dc4a582cd074a2104205405d8b321c4c47f823312ce0d9c38286610e621492026c94f129605dc074823300760adc05f805d110a174c11582cd074a1f940a884eb076a1204445873114d604cc1198177129600ec05f805d0ba6222c396873100b60df44a78151076a1db43b78a6912ce0e3c3b3804c82672d0c09983ef0f6e07642464133929e12045a1889d08de1a0c17381d905e6107205fc177059a08cc1d287e5129e054427580b70176046c43087c5172608ac099837b1116020e398856e80bb05dc1da803b129e252c166805d0d6e06d203ec94f02a213ac240841d0856215423782e70a2610bc4a0405d80b605dc4a583b500760adc11982cd074a1f9403e805d13860e844a7808302a603043a388ff0ece2f945ee89b30e22079c009816b07da053c3e280bf04c1079e3f18406834f253c0a884eb083a280c3364153846605dc4a5803b076a0e3c3f1840681a311ac17340c18106253c0a8823309d61204546888b04561cc45358b8f05ee0be41738975083a11bc1284083929e08cc1f788271052034454682f911161cc4535405d80b608cc0bb803b056e0b341d287e5129e054427583b5090223fc1d5839d0a5e017448c816b029e132406887b702760be4178857f04ae0b9c4ba846f08da0a04215884a80fb252c02d81770076253c1da82cd0c3206d2031c05716e20b9a02ec3eb07da102a02dc23302ee253c041894b00b62294166805d07620cc40f385cb04560e943f288130076054427583b11082091c04385ed10c203b44c582130c66054a02dc94f129612040bb82cd01d2020c11983310762174c0d381d30d661ad43558a6900ba13ac0a8822b03ce030411983b10662252c0bb82cd034e1aac04185d3129e0e94240805b034e1aac074808302ee252c2e9894f046608ac1d2815109d60b3402e86b30d6a29a40e9848106620ec44458b93113a2d0c398807d08de219c5358a9103b20adc031842080b7016c398888a81830fbc4fc848d1116030444f41e7929e054427584810f8a01f454841a78106174c4a7894b090205dc166823306620ec40d380830ba6079a0d3c3a5034e0b340b5886104a5069e3df805a81831cc40ec4083810620941f7858f129d020e4a781770466252c1d2808310c2046c0b589b6810708cc198894b076205dc01d82b712ee12dc166839f074a1f944a7815109d612040418b93034e01dc2e0822b11160dec3988a6b042e0be40608420834f253c0bb86590465020e5cd8503076200ec15b8977066213f425b83c90106253c24081a70b6e11bc17b82e6874b253c1f58bce834f) (ReplayFast.packedGroup 6 0xec345897b18b603a41198bd317222b5447b81bd00ba2d6c5b18b490f8622944c38b51117e01340038c6f13de2f6c2c08d3900b6170436882cd19d23674343881d096e32fc3be817b015a22b44468b4711162f0c39580bf0a86332c58d8996815b205c5ad85c10b02367440e82331ade0304056888a81832b5447b81bd16c62d243e1898716a2316c63789ef1a721a1c2ed80c111fe2af42e084a500fa156c4aa40c1968e2f0c2a18c63163603bc6658ce114ae285c3ce84271ace35546a5833702a21f942e084eb044e083c31583d280fb23fc55e85990e2619a425287a50c01016e00380e90466252c5c8805d0b82013436882b702ee00ec1da88ff103a016c3e7889d1132222c23788ab00d61cac05682e705020c8418885550bca208c370822f0b42131c530400780ba01f4003876d0ede259c5f14007995603a4119833100fa0b3c4a5887d15aa23dc02e8b7b17a605dc0de8b5b16c62d243af87c3130e2d4462d88bf0b0a1a2c1d88007016e01341398d9d0b8233a41668713103a35bc4a1888b0e6231bc4f78bc1018205ac20f40c185ba162418180d111ee2d8c5a4854317862d1c060878e81a32c6c659814281831b3c0f64007929605dc69c8ce90d1632ac03e82cf01d208cc1988bd310fa2b5447b81bd00ba2d6c5b18b490f862dec4c38b5118b6013440e8c6f13de2f043af88bf0b0a0ec41d08cbf19961e340bd803b12ee0f245cd84fd0a0607c41398d9d0b821b4416687130bb635bc3818afb0e621cac05f8487018234e434588f7037a2d6c5b18b490f86261c5a88c5b18de27bc5e0875f117e16143c6817b1b3a0b3c45a888d000e29ac0ed82f704c9001e6a587970dde109c6598d67163635542a18a171786295c5a38ce1030e001c1728281041903062db83bd03620bdc03b814b152902fe3988d6f114211bc45588a705ce282417b8ce114d6295c44b407d81d2013440e8b0102ee252c11983310762017415b80bf016e02ec06c814f01820e5c1c4817f0076222c44e873108de103403e40c181d2013402e80bf016609cc655894b17a620745808b47133210243e187130b7e261c5a8897b02ee06f45ad8ad51786150c3b48585076208cc19880b7029e036415b803b059a35bc6748c5b04622c6c65980d109fa140c0a9846f00fb0b9c03e86e4817f252c074823302ee013440e8b01056e0ec401d8331113a11bc173824709aa021c0ff835d01da04e4379407d861607c202ec177017e252c16680c1076a00ec1be807d00d601743b6876f14d2259c1c7876704bd0176074804d017e252c060897b18b608cc0bb8bd315821d2c03e88ad168e04243e1805d130e2d4445f82cf0d16160434381bd1ade03dc5ad84f90a86318c4a68bdb18de06f45e9810916b613e42a1874b0f86261c5a88c5b18c6253469c8ce90d1636742ed8c77167e03bc3bf817b018a352c3cb84271ace355450b8a5716fe338207bcc6f01d205dc03e88ad1296013406085811a7232fc674897b18b62f4c560874b168e04243e1805d130e2d4445f803b076a1a2c34382cd0bb606f46b789ef17b61df40bd8b5b15821d2c08487c3130e2d444f78d391b3a13e42a18c6318ee2cfc0778ccb19c2295c50b879d084e359c6aa81b51a9501f6060837d01d2013405f881d00fa1db43b78a6912ce2d2c3308acf10ba0cb203ec0c111fe03a4026881d046605dc05f894b059e31bc03e8abd1a722e4456a8ce90d1625ec62d8bd315821d2c0de8b5b16c62d243e1805d130e2d4445f89ef17b62ea401d83b50b0236742ed8d6f12ee1a9432a854318c62c6c07780c51a961bbc65a867d0af62d1c334892f127a0cb43d0879510b2216c2ce40c5816e0ed41668481023613ac19b8133029a1f9427e850304ae130c2668355163101f60bb893480bb013405f894b01820b3c35583b316ba017403e404b80962d22060c0c102ee22b4237886712960b341d8806b04fa09aa060cc6f01d208cc0bb8bd312960b34026881d16b603dc05b80b315aa0ec405f82cf007625dc0858ba9018a0304560874b037a2d8c5a487c3130e2d4462d8cab168e13e42a1823118c625ec45f85851a721a2c05d85db1ade31dc59f8cb3199a1b7c3c684a70cfa1e8c2858a170f3a056c6ce86b707b233a451e87bf123a34fc0a68d571a961d3a0adcc5b12961a2c074823302ee2f4c166804d16b603dc05b80b315aa0ec405f82cf007625dc0858ba9018a030433e8ac10e9606f45b18b490f86261c5a88cab168e13e42a1823112f622fc2c28c6318ee2cfc6598ccd0f1a34e42ed8d6f06c205dc32c8232818300ec0de80c102d6107a062ccab12f6316c074823302ee2f4c560874b037a013440e8b5b16c62d243e1810b130e2d4445f85851752252c1d880bf059e00ec4bb8d390d1603dc0598ad5017602dc3688331059a176c6b7866917ce24cc445891d1b3a33a4637873113de2f040a68d4b0dde32cc58d81d5018a1a9447e8874829b00ec19b8b930869042e4a583b1017e05dc4bd8c5b01ee02cc56a80bb15821d2c0de80e9009a20745ad8b6316921f0c3688233066232ac5e985db02d21ac42df88311b3a1c545a384f91666154c5a888bf0b0a042c5ad8b4717a609dc36980c48217318c0a687ef072e042a0a6cc6f19d22f4c560874b037a2d6c5b18b490f8613e4599855316a234e43458c5b1956))) (q (ReplayFast.packedGroup 6 0x10744a78007010e051c240872d0d7e06cc21188250d7a120c318409f89060bc41ea83ef0d7a0a544d584bd0f3e027c324886106ba26e413280e70282007c00d83bb121e0adc3dc8c0f07ea0f2c1b383fb07f218fc090850f023a069428442f1934218c20d9c2cb0762243c14b894f010e051c24086bf07de10041f483e50d7a25a414a8505074219244dc835d07920bc417c87bb09fe114c2208371139a12640d9825712b51076003894f028e1204052841d07de021c35f890f0d7a18c41278be4892b11bc248c8ad10ce05f2245cc5b0d160b543b54483849e1c1a106c24114f9056e5b387a902b60834244447f8042007469c8b4f085d08961128a7e88f7251c123846f10ce07fa0ddc0b315650406040810101cd06664a3895b037611ac0cc417d928e0b9c2898139135e05f4100447787621e3a0e3c087049a136c0fe41c1838e0702162c2c512b911c6003894888cb2cac232446998de0172232c68b1611117e003894888af2cac3458b24836f0a2c14481b6818f174c063442d90de10b2226c8130b8628b2106c14f089a083221ac82b12410bde17b895085df2f0417743399612084419c84348293052461140e586f2039210dc7710435113e65f8303163d10a65e1843a85df08445928169086904a60948b6c817f2b545a28bc305de02fa1b3c5b90ad90b5e2148366817f2b5459882d7017d07c65a28999128e22cc19c8cd319aa0dcc47187e1038607c20e0c1c106f5012602482e88887352c221444d9a72234a221cb671a72176c1184085810a02344958b3688772b2427341d5903a28cc51b81d4887332fc0c24339916605a43438338830b0ecc0b48cc703090efe1db867f05162b1c04e86a8832b06540a684891a720efa0a1cb0918b62d941dc814280172ea42d7800a886b05ec52b842e884f2c240b281b502f632ac3cb8687084d050e0b48a5702ca331c0bd8313028508a669c85db02fe05dc11443bf82ee0efa1dec687077910be571817f045110b653f8b268453056c2078228828705fc0bb8142836b2c24592821102d206d219cccab16490bce0e884eb0ae60ce4179442b8bda08dc57843d98faa1f22108ccbf07b106d60bd8a57036907ae23d84dd03d608445e544279166053452b8427091106d6571817f0287050c20781b488531f5c2e6442795c60efe207813286df0c6c1a1836e84930efc1248a4e80df0034037441f929223dc2b5420d9ad208320a1cd670285103e6b3820c881b34fc399440b98ca2532204cd6f165d05366b7814c82b735bc0ad43e79ade1d020b2cbdb02c90f663bc816487a716140b243cf97b61df21dec7790efd0ee633d8cb487672cfc65a43af849e1c02113c595044d042e085894887570ed42bb42f385e62542074c7a701d1076e1f281da817f2b644a4405b804202fa025c04b16b6195453b89490cee249c02d43a988d6256a1cfc95111d6240c350439d928e156c351437d883a04ac1ab436f8a661fec3fb43699282152a1b3c5cd0fb22bda164c27d0591012e0258948862b254418a86cc86c3254441286cc81a30144068432992a2242c40f88ef0eea12ba03fc94904b601fc27d85e0862b27ec2c542c9865e0b22189ca3f0c6e0b7217ec82911390bde26684e313910bce3da8ae485bb1a5c3d74169971205a215ac99506ba2fe41ac42a395ba07e211ac5c10469089e2a782270b3907b65ca8ba90b5e07b457042778d8a1c02139c30f05f909c600c801b14f5023e047837a84d7252c14982b50601099639689dc84c3252c53c837a84a718144a54251916a3002122cb95168a016c2d78a7e80730c3c01c88b0846b1c644f4423383a616f20a9cd4102a508be6b3822e82a735343d48d511ad2054c2448235029d061e6a081868463359c69f8d51045f05fc4ec419d8c1a34fc6a88d6902a612240a785ef1ac606745ec8b4e845720941e84229829e1222113c4f11201085e49d8a41138908366b7867083e3169450e41dd83ba0f241dc41ed9662249456c41e78c7e02720edc3ef07a1072e0e5849883b3253c0a884eb091a287c51341d594d223e20dbc303115d06d6099848880970904493804a836316e461c41779a7e05da0d3ccdd09e9067637b8d64832b160c3ce41878b06355a0bfca170f3905de50b8d5682d33334671416599961e22005c00b0ec1056e6cd87ac82a7366c3a2414f9b36113a0a6cd9d0f59050e6ce874482673674227410b890210e207bc4d711de0ea2077c73506cd03a62d987ec815f157c4a8406f802611c2032c06500de02ba069c805129103465358948818b0c5418940c1856e172205fc00d065102b61f3894e80b7016c32e407d88ca0eba02ec97f1295016e0848656809b06dc1228257021a08a2003c05d000e0dbc4a5868b12f6316c074823302ee2f4c5c88ad511ee06f402e8b5b16c62d243e188a5130e2d4445f804d000e31bc4f78bdb0b02170436882b700760ed467488ff103a35bc198805b01a603640628d4b00fa11bc45688ab114e01ac17381ff11160a041aa83110276213c39587250f22148440786f480fb2f4c56a88f7037a2d6c5b18b490f8622944c38b5118b631bc4f78d390b02367434385db015a170440e86690b7a01f43ad86b30ab22c4a056cb471786150c6318b1b01de1dfc0bd8797084e359c6aa8a1714ae338465f8cca80b7252c1da82b702ee) (q (ReplayFast.packedGroup 6 0x2b5447b80b5125a2d4463785af1752091c5a2824110de29fc554800b1352118c5ad88d903a61bf415b868b19d222b4332859b18b632fc4718687079e2c244598a570a1a0354039894b17ce093c5f28949049a074c15b83b501ba036406f8bfb07920f2c09d84d512ee176455b82370442019c2f640d5958202fc5708b650772331c51f8d3909aa176410f822116d6144c0bf8ad703860edc06a40718b36233426a833104fe17641ad80710bda087c2898003008e16e4602830083372f9446886c70d8a061e0198c13115a20d41508a5f0d2105fe2d087d30d0905264a78acb07aa0524212415f850228aa046ccbf0d0e2c7a039c073030e251c2388033010e135409d865f106a1dbc3b68b77134a159c3804073878200cc0c38947115a01cc477877508e213544128c13086a0cb41408835017a252c167876f0b3607444b58a890ace21640af894f011a05fc4ea8a8515960a445778420830f11c4039882511de2e941e081d1048e13544ea817f010e061c3cd894b03360a0456e82b70455066e1e082b712d5061e2388ba503a2091c26a89d504fe252c1e082b714cd05fe238808709aa07444d54135810e0de2091c9ab121902360198947106a1dbc3b68567017a22b4412824f075e120c09a8a0d05ea163432f828704ce1b741a88aed09e61582039c0731295018e04384d5048e26ac14680c917be023401d837b10c2018c076407383a211c40198073106a251c1238331010e1354412889d08de219c1e0808d056e05f2039c5d302460cc42388033010e135441282cf0ede1db42b3894907820d6c1d781610f1e032403981f903fa0a041bd822b0a2604ec42688bb05a200dc02382e7119e232c0bf8047104a02f438086ff0bbe0afc17a82ff06022ae440b82970fb61f2a0bfc94711622d7c0c0846d0186066424282aa824711c4019808709aa074430389ab128e093c1d788350b8a2e32022c2530032007402240d582fe061c206840f1ac60f9c204848881930c441ae40c5854a1f02019c949006603144a38061129500ce4a4850700660f144a5403380660fc41f984bb058103160198507018a251c4a5845f06620f7c23b827d160903164a480870a0e00cc19883b107ca253c40f813503a2135423b835d12960b2c5cd847d074e258c1d188ad018a234406487bf05f2035c35c8b048193252c1988007010e0ec41f2894f026a23441d7870102de1c640238a1b0ae903160918281000e0d3c426824d0192035409d83d7156e191c2f680c500cf07040334059801e00441698b5480670ed4019805b128e252c03089488067252c40983e5129e04d44b08471010e1354198835d05961e0c48581d1103e141c0cd8949010e1354198835d00b6251c1f2894f103e04d4456844300b6251c4a582cb016e22b41c48471010e1354198835d08ee048c14081d107ca253c09a87310396252c23e8033181601620e5c9f10bda0ebc1eb88d113ed066e37383c907962524220824f049a090c1d7870311a21cc40e5819b06e20f1a0e5c4ef08fa0cc423b82810596016c4a387931282182c01e89e10d32220c0e5444189aa07440df8440888711c4198847703a21bfc39188d1069d09ce4d58272888323cc2fe821d0f26299401b827f0bd90f9627583e50a0e2f52072c2b908ea25bc12980e500890b6602d894685531bec58582a8831b2abc40040ad83a225443c181d305b2253c0c68151039e07342e989c11296253c05685e084c70144131441987ae099a1fac56712a103ae12180ea80b7016c4a44379848e04e4439880d15310b7e2f682470ca21e6a0d0c1d30d7e2ab20b8c0ed0c66038a0b7c3b113e1028e1fa8a8a80b7016c0e889510f06074c16c8315129e13c40a8894b059a02b4314405b800e091c4a582cd0146253c0b882df0f0605bc00c801f00421e6c26b805b1296253c0a88171059a0d4c0568825153d05be051894f173205bc4a581a106f217ea0d0c94b00360b2c53d416f86f604e420c405b816e01dc296882514c62a7c02d40a38146001c123841d129600ec2338247173205bc3d881a1027215e41bd40a389ae028c26a4423816e01dc19940a38146254220ec019003e00843cd441980762e6422f824708ce05bc0d087b1126e07444bc8950880b254441281b28803110c4a74229915a11ea0adc15b045235321fec89110a1014e029805701d90fe628b8baa87eb11f44a543e9953a048c4da436789aa021c3c7835d024601cc183416189b207f40b0835c8623048c3c742f191d62542157c3b506a60b0c0188682852b1e0c4a840a38f06028a112c007172a2b5420f886f044909ce1ae803f00e625ca137c81d1602127c237826e847f0dfc11f874905ce2154235832d09ae2ada11fc6e10622252a115c46f0921010e4a58d5d169e0ff4200804304e5083626b841884170ed45b08a72840b12d459241e9840a2a02002c819094a001419641b392a2243c04d411d823a25420d2c951040e028a090c5af17522e5447b80b5125a083208ec90f0dad027e04f894881d317542eb8405121e026c3f8822a813f1afc04f80070e5a1bfc11f882f010e1afc09a85d10b9e0abc5f281e901d1027e39686bf09061afc487809f104a1af204fc09f000e021c10589aa813f243c20e8297013e1e0c444409f921e107414b894f0526001c04381470e5a1afc1d8809f121e) (ReplayFast.packedGroup 6 0x282418f8641014732fc4a5868b18de316c2d78bd3172a016c5a28ad5048221bc53f88e3164a331c5ad8d4d158202fc69c8ae115c62d9433f81a711a6054c1178511066902561da80b30342040407240718bfa204c398829507620ccc05b865303ba241c07385ad09b62514311819b07860462017c0ef052a0bb44f581d309ae01c41238597010e081c1d8802e80e311c45218295036616bc0778ac10e96002c04a8ba913d628cc06a8a69172a14e4637894b128e2d1415b807104a20424655886f178e137c2318d3901e607546108b5b116e2f4c53f8aa908d2316c34588e3164a08440b484a710261fac3fb82b1141206944a48539052a028c2ce41a5817e2b845b284390d2e32fc3e5867f10da069c20040ef92960a5423882ed13d6074c0778a3301aa29a417681d308e2290c4a58019075a069414a8a3301aa29a41778a43073e0b6c6108251116e1fac4ae41a5856e251c02d8087048e125444e40ef81de0ec426b8597052a021c0d28949056a0b3428e40ef852a28cc06a8a6905de290c1cf89eb05b6251c38c88ad1842094445b895d01de0a7c3c040ef8dba150442480ee84d300f45f940cb929e09fc148837c805f00ec49a802f1446097c1c880ca8373174c381405f8f4e017a01ac247037200d202cc50700de141c19884d500b209a20f0c0b717d107761398358834707840d181dc85df0c7c1a0836e8023004400b83f881cb03944a54033867200cc21341b585de00cc0da417d88be05f2160c78f058107b600381ec87ab15c429c43c7810e0fa44a843c589d626c44a843b789d629521d5c4d5152e254204fc09f12a10e9e455871e81370d3404d40d581aa28da1d2c46512950e8e22b894a86f3180c4a8415f85d2057c175437193ce118a0a6c24f176904ce3cb814d081e04cc244435196b625240038878829f2d6c4a48007172a1122099c14f006604ca038c07112a104d609a8950834306844a840e981d225421a6c90f12a10bde01982f6829b00cc0a642f380660bca0a1c03302850656019819484ef09dc4a84227844e2542132c26512a10cfe41a8950867b00cc41943278066273a020c04112a107ce0f9895081ef03dc4a843238066105a188c8bb12a10be6258895081b7036c4a842df936a254205ec0bd12a10b6e36d895085a720244a842d180661d4a07ac0f512a1081e1038950858326b44a842bf90e62542157ca1312a107be01981ee855b00cc2d342ab80660c8a152c0330b1d0a860198742853b2b344a8428d8d862542143c82d12a10a0e4c9895084d300cc52e425380661e12115c97112a107a64b0895083b300cc2b941cb80660f6a0e1c033098907062d18950833715444a8418d80661ce20c3c9f512a105fe484895082bb23244a841498d8e25420a0c82512a103ce476895081bf00cc24940dd8066151a06ac83712a102a63628950812b1d2c4968949016a01ce0038b9480e300cc1944067810201e40764033810e01c446a88d90d6e236c0e980670eee01c4039803312962e4415b804111aa236446888db076a04ec04a803d0076219c4a3819b0d2a213442982ad106a1be414e82810542166c466856704aa035405482210a2605fc1bf82690c4d035635b81d300ce2eba04ac07112960adc35b81d300ce0ed404a830f061217b45d7409591b22344173898d05d501c622f894b006601c4477807306620ed404388cd04fe06344128067129207444f88acd006e011c5f2809509ae07440fe821d1292011c01b89ab014e27542fe82b706620a3416688b116be0b6c1a98861167a194c483847303d102564a388ad17e6166c05d88610f7e0252038c071010d022e141840680e32dc403889470162037c06a808b03a2019c1da80dd00e6022c1da834d137e253a06ec0dd0946140c0fe823712e90376039894712920a0c1d589bf074a252a038c08b00e600cc1da8835059e01c41a689bf129d01c60198073129620d41678825115a166c06f80d500e2022c47481d100ce0ed406e813b12ca24dc0fc8b5304460874269832710e20f2c1e48b5712b62aec398894f129212340ec804702a205740d440dd80e600cc37e8835059e252c41288ad0b3602f40e884f110a625ac42c814900421ecc06e84a30735037e06a8071011600cc41288e903a213c403383b5097612a40fc81fd0276088455d80df03a2019c0fe822103f20ed45b88a671295037e4a388ad106a166c429894b059e25ac0a440d5904a074403383b50502035455784a9067a07e409d8c13109a251c2378867051a2dc41738861055e03b402b82de81ab022c41288e909e2035426a40dd83a22d5c39889c71291035614081d1104a019c03983b503f207f409d8c13109a251c237886701620a345b886830856140c26580f305b501c6045882503a2019c1da880d0662021c1ae847700e20d3c4a3846f00c5022e04582b71295022e3ba808700e60cfc1da84d506ba019c46788d708ee01c44a3803b031a0f7c43080ed0116050413f839b097226540b0834f1356030c59e846f13a101c645681d1069d019e01983b500ce1dd446d88cf048e25f446683af128e0a0441a8c130cbe0962033c067048e251a033c24f17ca234436386c5048e061c019824f12962f9446c8be7129225f40e986fd056e0ed409d88ad0cca01c409d807317a600cc4a58b9117ce093c5f286bf172a)))) (q (q (ReplayFast.packedGroup 6 0x135c54c40d3810e13540d689aa815b09fc49f8414807305ac0b6845f0a3a091c1e0827d057a2964587897503021bcc4a580390b75021628e845f048e021c1e0803b09aa00440d68049010a17c4430837b030203b402b8b6105d102861f782a5028102560b6816b08be218c00484d50a2e06b42f881810306117c043824710c600241e084d5007601944a582b702f901c642285ad077605141bf8983055101ae004806b09a901b64568b0103262b74167870880d700f401780090ee2204c10d84f1129611c42f681d10aae0f5c035800908e207440178557128e17b41eb803d04361ecc40e88ad04ce0012035c37b103a251c36883bb14de252403088ad0d2624bc133832d0e361c3442d88c4807b252c017800908e217b40e884d5010e2ebc2ab85d907ae093c12589470e0625243988813007a0fbc03684f1095a01c41f7894707260ec4035878e80e30dec1dd80a10a7e11642d688ad1602099c1ad85b90fe61f1a01ec00903a213540388009005e252c23881d10bda2ebc26a824f0aae0f5c4a388ad0d2200f4133881d0486071c04a80090661025606f809509e222b440e8813010e13541678b0d07820d6c17382eb088e0a044978851178a216c0d88818812b141c1e84071831a270c06e406d87de11c40e885ed09aa021c5d7824f0e061cc42ab894704960f5c517853706f60ec41c9806d06ae01ae14088ad1429016e398872d1315012604384d506620ec4064402f8012135404383b1005e04ac092833106c500be024800912960ec4238805b128e00bc0308948805f0024238894b00460ec4024802f061209fc02d894700420adc4bb89a7006211bc035807100120ec426a808704fe03ec198836280e30acc2fa830506da01c41f788a1012a0fbc004846f0ee207445288a69070e0f543e5865f10b60cb204ac94f070e0bca038c34709aa07441c380de80d711bc550849f129e0a444ce405b84fe0c2404384d507be00ec4ba82e3059e0aec2358aa10a2e016c1b1402f92960ec401780490012252c1d88471010e13541678977134e0b840ab8aa507de016c1988362805f121c0178b4280b7021c26a81d106ca0dac1a380df01ba059c0b184ee809300241d8808709aa0cc4064402f887e11444d3400980b600240a0845f076a01240568295129600bc02d800908be012401d83b5056e05044a7808700e201ac4b58ae7061e09f4237846b08da22743b7876d025a0fd426b8095153204dc43080ed004e30741e5854a80d7252c004805b056e0ed422f804900e2050414a8135102a00ec2f6837b012a074c06988f30b7601ac278813704fa2184033894881a702a40a48a69113902b64a3833f115a0224524876d0fe604b41fa84d714b6021c051829d03fa16f40f140a3839a08cc4b6807e812b021c1da880d03ee265409b807f059a252203fcaf30c5101c622f81410ef6296c0e980a9029229a4038855706aa01ac44e407188be021c00c896b092a0a041aa82a280b7252c0a0805b128e01c400482b7076a00ec341846f113901c616783090829016e0a0802100460074004802f129e252c19f88ad056e1dbc3b687f30b3604b41da867507060f1a024c009049e0ebc12382770292251c534833e801325244a5805b128e01841bc802f129e11d41658295015a00244a4802f1296016c4a38061015a0a541bc894f08ea0b2c054828d04ee0ebc1d587b303350026004814903e60ebc1d589d50335002602d8947129200bc4a5894f06f201843f58d3918de122c65f8cab0d16316c5e98b4513322e5405a8815125a2d444f78bc107a616bc5d48b5b03e2129c056881302820a541cf88ad01aa1eac541804909ca0edc26b80f300121c643c085f305ea0b1431d400998de316c02d894706f216bc4a48bd3172a2d144a5894f059201fc56a824110de29fc4718cbf001232ac5ad868b08ea0b2c560843d017e202c57084f316ca01c40c2815280e3021c4a4894f1296066c127824d04861c0c17a84ed15da0f0c2ee895b03f60f2410f82710ce901264a4802f1296016c4a38061015a0a544a7815102820b241bc8087076a11d40d289491a72252c0178c6f0916016c4a38379197e0184655868b18b62f4c5a28999172a02d440a892d16a227bc5e083d30b5e2ea45ad81f1094e02b44a7881302a235340248051008e013c421820f060617ac56080bf044a2b84471820516ca331c0c2867f15c6028c0d383190461012602d8947129200bc3f58d39129631bc2458379197e0184655868b18b62f4c5a28999172a02d440a892d16a227bc5e083d30b5e2ea45ad81f1094e02b44a780090592021c06a847505961cfc038894902a2252c23a87310106192c06981a904c2144c225804880e31e043818ac1049e1c6c04a80bf044a2b844718b65030a03bc04385370bf201c41a940ef82a603ba0d2c3af062a13042de83ab0f7e08ac14e80cb13aa126c04b886103c5066e04383b5129626ac0778a7b008e0e0c4f2415386e628d405140ef84c229ec1c4898e81cb093c38c896d107e247c314865281ab0a544a5802f129e016c4a3894900c20b24655834106360c5c1a1868b18de122c62d8b4513320de45ca80b5080a2ea449685af17a632fc5a88a0903be27bc5e088b301aa07cc1468a6905dd035656081091a7221bc2538a7f11c62c946638ad300fe0c5c1a083430636) (q (ReplayFast.packedGroup 6 0xa1c32f817f0a720a6436e82690d2900a65b282dd02b500964a58053069500460138947115a00a401280110ede1db45e54029893e22744a783ef054900461e08027128e252400380111296074401284d5010e12dc1988817007208d42d58b0103ba093c1258be50ba21aec37187a704b20312012c027128e2524003801118de252c2d781d1029e24b45d484d5172a0d445ad88ad168a32ac5e98b511352118c1d8833100722c042cd82b7004a2e6c43e83a109fa140c65f8ad5079209045e1886f14fe2aa402e80070b5e2f4c5ca8ba9004e2d144a3894b09aa07441988039056e2c04456859b004a21f456a824110de29fc674892f08ee0a040248c6f19561a2c69c802d09d605441528057118e17042ae8ac1005207b42f68b2b07ae0ff40da4057800e34e4024833117a607442758151054a231c2ae802902de17b4127805b0e0500b665583d302f631bc5ca894f1a96176c0da813316562b8c0db89a28053252c3458c6f000e2e54655828b008e0c3c4d1830116561044016402583a21fd43f787f300520ab4012838704e100a619884770502021c26a83b106ba074401c894b004e251c456894f178a00f40018047061e16e417f8bf10f960e1c1ea4025805e001c0e885ed175e016c12781b88023252c0138947115a00a44a780110112127a008cbd3029e25240038b95004e2d140598ad504820744014894f103a176c6a58947125e31bc1b8802500222182012c14f1292001c5ca8027168a02cc56a824109ee2d445ad8bc3010e135419883b106ba012467480bb128e00945ca824b06ce10ec69c8c5b1552015a012c063029627cc56080d90e3207e40918703004a1cc45384063829e25240038b95004e2d1456a824109ee2d445ad8bc3009232ac5d481ed044a102c59583a3074a08440b48a570a1a04cc69c8ae2805307441d883311292120405d84d5010e0324031824f04961c0c39881ef09d6054401483eb0c11018e4a48007010e13541ae80c90176009c4d581f9024600944a480470902021c01389470022018c39887030e3a01542db40638216164c38e89e8804b025c012813d027e05e202bccab11c612d40da403987de20740f7894e805b35340da4027929600b401d845f010e0f04123802701da02e45118063012a0adc0508065028202b407b803907920f2c06e821d130204dc1a9800104fa0b94522818913b6030a01cc02d00ca050405080570076021c1e08247004e03b405c82b7015a03dc08e8399019a00b401d845f010e0f04123802701da02e401c806300ca028415b897702820e340b3819101ee01dc09d813702be0d4c289827d06560d7a03bc0770b7503360508065005a00ec04383c1048e009c07680b9056e02b407b8a2300c6025401c8141019a04ec09b815f06a6144c185800104fa088406e82e5148a06241368731018503361e0803b12ee117c1238087032e17c410085bb09b6087411b896b01ba0d3c1f140c3817613041fa889d04aa08e42f48626815b0f0401d897708be091c069851c804f00ec22f8063005a015c1e082b712ee02840328c150cde02b406f802d00c6019415b80ad078200ec4bb80a108be0504123808701720e141c680cd01ee009c09d813702be097c06a40278be2009c26d80c281bf03741e58027074204dc1978353059a252206ec3c1007625dc22f82470bfa021457382e90bda071c4a040d58de60d7a013c173048e190c2dd8513004e0bfa056c057078200ec4bb845f048e092405680b9019a030c1e5895f01a61472056c45f04920f0401d89770cde305402b8247123202b417485fd0109034e53a8137069225ac2dd40c3878200ec4bb866f182a117c12380ad05d225d4042825f09b229d2056c94109b21cea050c02d00ca018c02b80150026117c1238087078200ec15b8333016e25dc3788161181e03b4034812f0796144c1bd82e9022602162358b2080cb073c0e9802d010a04dc0328353059a252204ac08707820adc059897711510216016814108be021426b8a98810b074c2604065810e0f0413e832f17be0b040c383aa80c700b422f8247010e04e40a08a99057e135c260402d88be091c4a4802d01a6252c166402d8662117c03181ad03ae25241ef801109aa00e41238087078200ec1ae80c910c20b0c076802d15bd018e22f84d50be204ec4a483df002200e41238087078200ec198878f06ba03240b0806505020dec001881100c6037c16883ef07ee253c42883fb11020ddc2dc894b050a04541ba406388be021c123801107be00ec1e084d506620324032837b129205842f88baf007202c4430850301da045406181990326018a03bc949090a06440d540398072252202bc863001100e60b6845f048e021c01c813901a6050415f80d5098100e60b5816d08be025428e8247010e0f0401d8085015a05ac0b6851d078200ec050803904fe2964093841505c60b3c57e403982d605b404a80a1010a037426b84d909b613040e980390a3a091c04383c100760d4c43080ed00ee0dec08a8057022603bc15b894a81df2d5460782e9031e0ea206ec16b02da117c28e8247010e0f0401d8bdf153201fc43081810aae03b402b868d05d102b64a789ff0a7202b406e816b02da14741e0827d0072074c16040dd8c520d4c4308b55181e058421180ed031e0dec02b812f02260ba40b183a881ab) (ReplayFast.packedGroup 6 0xdea00ac0790021002e008802100f233a469c8011002a0084637814100662d144cc845f172a02d44968bd316a2296c049894f12960f1402d8c5b13de1a2c00584df08c600640e9801f00460094471807702f62c241da82211a9a0dcc65f8a4b1166295c2178d5d1abe193421881c700ce252203cc00900821dea033c0ab00f2211412b825c80b70504260402189aa00544a38021129e117c45683930032074411087b308320012010c06719d22f4c04589c309fa140c1da8d39002a2d144cc8947146a0e4c010801108be2e5404080b500b602ec2e785c10ba22c0c56082cf02120e8427b894b18de0dc440b83c916a21a2c5c88ad5091e0914554802702f625245ad808308be08840e8824f175d020e5f28083011a09ec0f686c10d761b8c529408d997e31bc1b983a5165622cc52b8011032a02345b283b2810715741ff80ea80b7117c0e8822100b61c0c1278bae80cf022c27e8503076a00544a38395070e0e5c0e882210106204c04a894b0442074404084eb049e1c643d985ff0202247c2678111021a019c1b4409580b61c0a002c81d0022117c456820d0009022e275833103b1020e00a89470bae17543fa8b0280b7016c4a44069802215241a681e905061922032c0bb0b82041a019c0110282296c08e402d955200b200ac097129e027c22f8095048e02041da803b044201940e884cf09d6190c09b8b71006617040348065012e253c1f580151292022c4a5406990c203b40b8806900da020c43088171026082c4e18c0e8107019c3f3894880db14b40f0835280cf014407883dd042900ce22f81d10c8604dc5b8894f09d602c412380810076007c41d80e301c220fc08d810d021e0cec0e580330a0626f423580d705ce05540ac899c80cb025c4a78d4d013e135c22f809515aa091c0408b9500220ed401d8c5b149601945318ce91a7205043ac83c503a6252c63786430d16122c09b806d168e090409089ef004e05ec050801114961d6402081d3149a05fc26b8141078a34e40328ce914c632fc1b98019074e019c5e9802511c62c244598a57085e2c5c0cf85650c4e25240a8808280cf0044525875903a6135c53183f50002218403389488143038403c8948813f117c123841d0022074c0e88a4b0eb1026e15b8011076a00ec5d9817103d618841d0409788be091c04980970126135204bc1d10839025601d8247076a06ea049c32900210226343809280ff230c4208352804f32fc013407796120ef2032c5d30011015e26a85f080672cf401940538206045c48d404f928e04e43b2403389c2072a016c8e3006500a66638312804f0f3c0b28687169900965d4895880472524120815115aa096c0608402802331bc4a58949000e021c5ca814f16b600440a08027168a251c6558c5b09160f043458bd3067e0b3c0168ce900461e2c3dc8d3915aa09045e184f716a227bc5e0802509ae04745d485af10de29fc4718211164a05ec0b48a5702b60b745b289a305160a241818a3f197e331a012ccab12961a2c62d8c6f17a6053c4a48007172a009c5a2894700220cfc1678087078200b4011878b0f722b5412084f716a227bc5e08d3919d2122c01283c11292001c043801100461e2c1ac827f16b6009c5a28947067e0b3c016894b0f722b545e1824117a62e5421d828b051208ec45c8a7f048a21bc56080db175100964718211164a05a401483c11292001c043801100461e2c1ac827f17be2d6c0138b45128e0cfc167802d12961ee456a8bc3054e33a45e98b951956009416e809f04ca15245b288b915822dcc5ae8be50a520e3c07283068053295c0bd815a8047009c0088949000e021c1e0802d19d22f4c4a5868b18de122c62d8b95029e2d6c0a08b451956026c5d4892d0b5e2d444f78bc1004602cc56a8241178621bc53f88e304222c940b48a570a1a056c012ccab05ba2d944d1828b0512113a011ccab12961a2c62d8c6f17a62524003814f0022050404d892d16a227bc5e085af1752009c04383c1005a33a42458b9516b62d144cc8cbf03e20f4c52b850d0046135c4f58d3902b635342178d5d1abe23842888929117a1694216402380a6252c3458cab18b631bc5e98949000e053c0088141013624b45a889ef1782009c5d48b9516b616bc04383c1005a32fc0f8848b07a633a452b850d128e0cfc16788ad0bbe02f402b80251292001c0088027010e0f0401681410136014c02b894b0d1632ac62d8c6f17a6053c4968b5113de2f045d48b9516b616bc65f81f109160f4c6748a570a1a251c19f88ad0bbe2d14127870300461cc4167894b079a013c30a861b093a0bfc07c8a0105a5008e56a8241178621bc53f88e3164a331c014801d00460c0c51f815a8053019414589a30051019601380111292001c04383c1005a33a44a388ad0bda0f5c133809d147e056a012c9ab014e009413f835708fe03ec1b68d4b1a9a17d403240259296001c04389ab014e07e409d81fd128e177c1e0879b03c6000c4b58037008e00942de83e102be0a04180881702ba0c4414b866a80cb21b4157406392960c3c1a54057804e251c1e0808708f2028a029c94b1292001c0088141004e021c1e08947115a177c0208315101a1914278894f02a2032c2e089df17ca120c4d2896d03c607f4024c1cd00fd00b64a380bd067e22b400480bb0fe203a40208b7706c2))) (q (q (ReplayFast.packedGroup 6 0x269a03ac063153622b45884073801233a2038c2cf050225aa02fca5700bd0176637805c80db28d43318cbf038900262e9800880d3149c1da827508ba17b404880810a3e17fc0fa4001800201a2019c001006501ae000809280cf000405e400980020022032c0010341018e000840080bf0004217405b8002191202cc0010651015e000822680a70004117405180020672020c0010081013e00080ae8097000417c404380020b7a01fc00101e900f6000880680730004260403580022932018c0010f1500be0008758805300040e0402780020fd2011c0010a9100860008a4a803f0004178401d8002050200bc00114b5005600080a8802722fc4328026801f252c15c8436800b19f41dc80288003003c00a800112960adc00b8b23102e001419b845f010e13545c883b500262cdc03685ad003a251c01d824700ca26540b886250406034200ec94b000a0cdc0098b37115a0074010800f00da082400a8011000a00044a582b7002e2c8c40b833708be003c009806d0b5a007c26a8331166e00e459480231a9a34e45e98b9517222b5447b80b5003a00ec5a2824109ee2d441b8800b006e2d3c65f8c6f0d1633a40128c5b0059008622f84d5175e0f5c0a6401d9296001419b845f001e004c03685ad166e005400082b7002e2c8c40b808709aa2e441da801d048e01944ca805702e2060c0c58625129201442408820803b005c00a894b000a0cdc22f800f002601b42d68b3700020adc59183c9102e32fc00f84fd0a0631bc04384d506622e4456a88f7172a02d43458ce900222f4c5a2824109ee0dc45a8802f17a6117c5ca80150002252c5c88ad511ee02d45a2824109ee2d441b88005066e007c00b85e716fa0adc59183c9102e32fc27e850318de1a2c1da8ce90016004400e86bb046a27a46a68ac10042174454685230ea2316c4bb86a5048a34e4016402f804a00e469c8b2918b6008c6a68c170059008e4368869150d004e018894b002a000415b80171646205c65f845f000a31bc5c88ad511ee2e5405a868b076a33a40058bd30026010c69c8023168a090427b837116a22d6c5e18c5b12ee00bc4f783071a9a10ec00e88e31346050a017cbd308be2e5400a800112962e4456a88f7016a13dc5a88371197e31bc34582b7076a33a40058c5b12ee00b4183843a80470b344a44013800a1354129400f800a1354009800f064d005e00284d5017202dc193400598de00544a78c5b17a6117c5ca800112962e4456a88f7016a2d6c20f84f716a2122c6a5868b19d232fc0028d390bb600b2002c0150002252c5c88ad516b6107c22f8b9517a6009400b8235158216bc53f804b15d62ba411681d10c7e045c002401796b6107c4a38b47002d00866ae8d5f169e157421989290486044c10b401d9292207400580110a0221b44978947003a228200fc94b002a000419e800f1609006e0398b588033109405281290609005e4a48b5b037a10a200ac9490a0e252c198800703a20bdc16582a107e60fc443081a300b2174c0ec84e9157e253c00a808709aa06fc2778461139600f200ac5070542252c1f983f100c20b64582400d81fe03f2000c94900020064006894f00361754067400d804600044568021001a006400a8017007e2c0417e8827141a1cb458a81db1296002c00887710b56204c226831d0556017c1c0893906a600d401782c704d6246c1e58389003e08f418684d3023100fe00c876d0ede017a00bc019002e1db43b7805e802f00541f68017001e0e3c01180010042252c00c800b00222c044138a0d0ee21cb42d58813063a017c49c802f07060e1c191402f805e0bea01ac94b079a2a9c017ca7b052e0eec4014023856e252a000c947007600541238021129600640058001071e21040b58b97026e253c027846f006a2074137851306f62924167876d00460ed44ba4001928e0084006894b0032002c2a2802f001a252c00a89470076091c010801900220eec09c804f045207fc5c9816d00021dbc24f8aa1129e051c149841b0ee213c403f80c68003251c0068247009e2e4c0008bcb003100be289802f007e0ed44ba403f929609e403a811e805f00ec4a5828500a60dea011ca05023e28941314021890e252c00583b5056e2524240894f103a24bc4a388a1003b00ec237822914320b9a006c01d128e005403d80b7048e0034009894b0a5a026c00c401d816e252c15b83b5002a11c403d81d70716004c00680190016004400d8a3b0ba6092c4a780e7043200fc00e80190eda1dbc5e5401d9606076c5a183210556121c0288261077626ac3b884d3003a1bec06388130a5613c44c88594803b252c15b83cd02ea041417f85031281006e456867314d2127a00cc94b0042006c00a81d10ba600bc00c85ed12920514008877100d6086c4098213170601c200dc81d056e0ed400a847103a200440018037061e25ac173828108de086c3b8881310320cb442a813b09ae176410e822300360f2c1e48383070e02140e1894709e20794537401b903a0adc18783b5006e0b9c2378011000620641968949008e007400d81d10016018c1388487090a24bc28a8947051e02c45af845f103208fa010c021003600544a782b703a2002c4a48a7b070e0ab2010c0150ba600644a784eb03a2192c10f87310ba611c40e88703049e2eba00fc383070e0b4200cc00b005e) (ReplayFast.packedGroup 5 0x22b469c8bd3000e2e545a28999016a003456a824109ee2d444f38061195611f41658cbf0006074c011802500ba004c2d4817b02d2331c52b800502621c646018b5b0e5e2f0c0088009128e1c6409888ad000e021c1d88cd3013a0c0c1ce8267043e05140d7896507ae116c06c83450735004651f806302ee0544164800b0e1e0e7458b805311a610346a686a90cfe2d944d182890022005400e85590be6013c013803f003e0b5c014401180ea21841a98b1d00ee023a005c00908b601bc390400580e6001c5ca85af001e2d1465f800117a6251c0308cab001a2b5423e8bed0006008c5d48d390d16266405a824109ee2d444f38c5b004a004c0bd85a9198e01740b48a571582002c2ed801100e600040038b950b5e003c5a28cbf17a6251c0308cab001a2b5423e8bed0006008c5d48d390d16266405a824109ee2d444f38c5b004a004c0bd85a9198e01740b48a570016176c63788e319a6335404e836d0fba2b1c352848f00362d94002817700a610345ad83be802328fc0bb8053081a1aa433f8b6515c22d6c05f400b80e634e46a68ae30f52014433f806d16ca2d3c57080530cc6234c5758ae903ce28fa001c01d000e021c1d8803917ca135c1278931009227943d989ab00621474025837b00b6052c04c8a1e800301cc15b868b002200840078b45000e2e5462d82d500062f4c0598ad500d6002c0008241129e35340908025090222fc43280131a7200ac0bd804704e20c3c6378301102e238c14b8b0913da022456b805e8007316c16a82b70d160ed40088021001e2d144a38007172a00640a8848117a600340008ad50242090445f8025005600744568017160200bc0018047006e09c4187807103a601041808817010e0a6c14b8bf30a561c0c3988056805701cc0358d4d001632fc69c8b4f18de00b200cc06b129d003e1d882cd001e18a413e81cd0a3a010c0e9801d0071003e00380870c0e003c289800b0012001c12385fd00fa0ec416582cd0a260c2c186804d0c86256c09b851d12c5003e00380870c0e0adc007803b056e2372007c06b0016253c53d83c9079601ac4a781510022005c00e8033078a104c06e400d8032003400740198022002416583b11556116c05983cd005613ec340400f80d6253c010802f003a005c1db8065001e01ac4a7800b079a019c15b84870089003e4428946801b0b2c01083cd00b200bc01a803d129e074c278847500f201ec00782970019003e2238021006a13c401781d300b2253c01e8aad004202cc007832500d22304308860f07b1003600685c7003101ee00483b5155501e60048455174d006e4d1801b0af501de1d882cb088e)) (q (ReplayFast.packedGroup 1 0x11f416588ad17da000c023896b006e0c3c13e82e70016111c222806f103604ec2db89470392015438e86dc800701cc004800117da1a2c62d800f128e) (ReplayFast.packedGroup 0 0x252c4a480090002003c4a380870762))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820008050000800440080000000000000100860200004a0000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820008050000800440080000000000000100860200004a0000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820008050000800440080000000000000100860200004a0000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 55, 58, 77, 85, 86, 91, 100, 159, 170, 174, 187, 204, 206, 215, 229, 235, 250] 0x4000820008050000800440080000000000000100860200004a0000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
