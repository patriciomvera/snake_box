import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b1360)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x1be2844f89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021fc3d83f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xce595242)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae35469893)) (.fork (leaf 0xde19c31827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c718c7)) (.fork (leaf 0x1021e42c839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b452825) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e638c59873)) (.fork (leaf 0x1a224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12781e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb6565234)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x6704e)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc357f23c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e23c4580f) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdf5b724c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x105603262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x2022043c861) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb255d2b8)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a16f) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba56d236)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768bd)) (.fork (leaf 0x17627c4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf15db256)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x108175) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc2d853)) (.fork (leaf 0x14e29451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433829) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2022043f879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x122894)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0xf61d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc8589310)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x148689288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe35bf24e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215422815) (leaf 0x124898)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12b826)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1181d1)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc4d82302)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x103145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10a169) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x101153) (leaf 0x123896)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb4561234)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12a824)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1341680d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121812)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c436869) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1171a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23bc758af)) (.fork (leaf 0x19626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d439835) (leaf 0x125e44486))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbd5732e4)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762744d88b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12c8a8)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea394628a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1c22844e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21c434867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1541a815)) (.fork (leaf 0x1be2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3785f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcf597242)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee19c31847) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744a88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de39c638a7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc758730c)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe2dbe24e)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d61b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd65a5348)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11b806)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee5d53a8)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10d1cb)) (.fork (leaf 0xd219c31847) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc3d802fe)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdfdb824c)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102169) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1422741081d)) (.fork (leaf 0x1be27c4781f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd2d9e33a)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb355f2bc)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcb58f240)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021c43786d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x128820)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d61ec35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3945686d)) (.fork (leaf 0x19623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbc5712e0)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf25dd256)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61cc33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11e88c)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1da1b42682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xee1cc33863)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433849) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d239464869)) (.fork (leaf 0x2022043e879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd159b244)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023846e8d9)) (.fork (leaf 0xea1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb155b2b4)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1298a2)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120890)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11562326a))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc024e)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd85a9248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2844e88d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021e43b839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11f88e)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be36c6985b)) (.fork (leaf 0xde1ac2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe0dba24c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf61b435863) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd4da2246)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb5563234)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xecdd2254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcd593242)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c434831) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622a453889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43584d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba16c2684b)) (.fork (leaf 0x1822844e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023f470881)) (.fork (leaf 0x1762744d81b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf45e1258)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da394628a5)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e891) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2844f897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c72869)) (.fork (leaf 0x1021fc3b86f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xced96242)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac728e3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe75c7250)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2844e81d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc758723e)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e634c59873)) (.fork (leaf 0x16228448889) (leaf 0x144858))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd5da4346)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6d66234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee5d5254)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xde1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc357f2fc)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc2782f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdf5b736c)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3b47586b)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd259d338)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x202384688a1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb2d5e2ba)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea5cd252)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xcad8e240)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10c16f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe45c1380)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61ac3182b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x125643274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbbd702de)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10915f) (leaf 0xf1ddc256)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11e80c)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b42682d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20238440861)) (.fork (leaf 0x16629451883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235462895)) (.fork (leaf 0x1d21e434867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23a472869)) (.fork (leaf 0x2022043f861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd0d9a244)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb0d5a2b2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x129822)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744681d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x120810)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12e25449883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe35bf37c)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c69897)) (.fork (leaf 0xf61bc3582b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd7da8248)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12b8a6)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1a433847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2844e895) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b875) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11f80e)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3686b) (leaf 0x107607262))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d638c6586b)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd45a1246)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4d62234)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12a8a4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3d877) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121892)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c434851) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x15229c52889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe65c5250)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc738af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf3de0258)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c64859)) (.fork (leaf 0x1da1b43584d) (leaf 0x134838))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21a433849) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce18c23827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe2dbe37a)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1d61b43582b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb7d68236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xeedd63aa)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xd219c31827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc4581300)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104169) (leaf 0x106605262))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x20220430841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x123816)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11a804)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeb5cf252)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43a83d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021c437851) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1288a0)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xba15426845)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21d439855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbcd722e2)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023fc778df)) (.fork (leaf 0x1762744d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12c828)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xc2d7e23c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1c62cc51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023c4688b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x143856))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdedb624c)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x1318b2))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d239454869)) (.fork (leaf 0x2022043e861) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb1d5c2b6)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe95cb252)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc9d8c240)) (leaf 0x1171b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x108a0f) (leaf 0x115623444))) (.fork (.fork (leaf 0x104147) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe3dc037e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4e821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd8daa248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb9d6c236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f4768dd)) (.fork (leaf 0x13e2744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf0dda256)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744681d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e43a869) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e638c69873)) (.fork (leaf 0x16224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c69897)) (.fork (leaf 0xda1ac3182b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd55a3246)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5d64234)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xed5d3254)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4d88f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcdd94242)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844e899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4d893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10218428821) (leaf 0xf4de2258)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x120e1e883b708ff0d441a982b888cf119c42a847991020afa23bc63b14190b4616882b888eb144c050822488e7046c08e82bc88e329c43a7446b903a208415d4469845e298411544679426214414b8854868b0d241a282b8811328341ee808901dd11961a7834d0571118e19083270579117e7568ebc87330e64675445d873233a222cc39919cd114e1cc8ce4887f0e6467143338666300a218c333180110be1998bfe885b0ccc5fe442b86662fea1acc35917e910a61ac8bf288470d645f8441f86b22fba20ec35917d90d6e1ad8bd688370d6c5ea441786b62f4a1ffc35b17a10ff61ad8bce87f7002c5e343f986e22dc21fbc37116dd0fd61b88b6c87e70dc45b543f186ae2d3a1aec35d167d0fae1ae8b3c86c30d84598437986c22cba19ecb2106f20cf458943db86f22c3a1eaca0b0ff10f2e50586b6852b281414a40a39412028a02dca0900b50f0e1e483b68757125c50a439b8e161a6c372439999be0004670439191ea23dc15d4387941e1b9454c86e286cb2d1c5a480998b8a0264509435b97960b145e6435997d22fac0b1c16314290d0e5ec8a5b17b50cce5fb82e717f10c465db8bb5171629545c6430b81fa2e82005c00b17622e84186800b06d60dc45d8830b16c22dc45c1800b06e20d5c5d8830b17662e645cd8b8b171a2dfc5b7838716bd0c365ba8a5316ed0c2e5d08b5714922d62005c39106220dc45b9836b16ca0d945aa835d168a0d6c186833306860d64185800b1d763ae456a400b80162b8a185c30b15e10d661ac8afa86870d0c584433386662c62186c30d16510d6e1ad8b3686230dc41b5835706ba0d845c38b8916ee2dc45b08b6316b22d4459f8b3107320cf41888b1116262c3458081b715fd0e66590864916390e461b8836b06ae2e745cf8b8b171a0dec5c18b7116c60e1e5a78b4714862d221bdcb8d17162dd45278b7686f30de457e82c115fd0de61888b0086e32d9c1728b6886d70d5c1b28b5286af0dac1b88357067a0c445918b25163a2c445898b0d160206c457f437186c22cca1b5c35d16810d961b2836106b62cd21b2c35d16850d86595800316590d7659c82c316750d6e1868357164d0c36199830d162d0cce1a18333160d0d0e1ac834315f10d661ac835b1d723adc569435b80162b821acc30b15dd0d5e186833d16290c36199830d16090cce1a1833315ed0d0e1a183571d6e3ad4568435780162b7a1a1c30b15d90cf6186831116050c36199830d15e90cce199833d1d6a3acc567433d80162b72199c30b15d50c461868af306220ccc7588eaf15950cce0058ad886230c2c573430d861a0c447598eb115990c460058ada861b2ba4185ca0915c9002e5028ad68013002454b800a8607002454a800a85e70024549800a85db0024548800a85d30024545800a800f002453a800a800b0014519800685cf0014518800685cb00145178006800700145168006800300045158002858b00045148002858700045138002858300045128002857f282c5038a1e857b28245028a1c8577281c5058a1a857328145048a18856f27dc00542b593e6002a159c98700150ac6468800a855f233c00542ad9196002a155c8c900150a9e40580068537201c0034297900a001a144c803000d0a1e4008006850b1ff400342838fc2000a140c7df000509fe3ee800284fb1f6c001427b8fb2000a13cc7d3001509de3e8800a84eb1b2400342658d8a001a12cc6c1000d093635f800684831af4003423b8d76001a111c68b0005087e2f48006842f179400341fb8bc6001a0fbc5df000d07d62ee800683e716c400141d78b5e000a0eac5ad000507462d18006839f167c00341cb8b3a001a0e3c599000d07062cb8006837f165400341bb8aee000a0dcc575000506de2b98002836315c400141af800e15bc00241ad800e15b400241ab800e15ac00241a5800e15a4002419b800e159c0024197800e159400241798006158c00041778006158400041758006157c00041738006157400041718006156c000416f80061564000416d8012155c005416b8012154400541698012153400541678012152400541658a7a00220abc53b0011055629a8008829f1484004414d8a3e002209fc4bd001104f625d8008827712e40044139896e002208cc4b5001104461ff8008821b0ff4004410b85860012084c2c10009041e15e8004820b0aec00240fb85720012075c2b70009039615a800481c30acc00240df8562001206ec2890001036e142800081b30a0c00040d385020002068c27d001102ee13d8008817309dc00440b782ee001205ac175000902ce0b98004816305c400240af82de0012056c16d000902ae0b58004815305a400240a782ce0012047c165000901fe09f800080fb04e4000407b8176001203cc0b9000901de05b800480eb02d4002407181660012037c0b1000901b6057800480d702b4002406981560012033c0a90009019603f800080c701ec000406180ee000202fc0710009012e0378004806701b4002403180d60012017c067000900b6032800480570184002402980be0012013c02f000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe6c50744778e3207645db8bb50cea19bc30681291419068e24d800907ce14b42a340a3941a18d454e847680c7018c2ed80a28343283c0d08a59034517062e082e50ef222442f5468389e22a2427640bd85ca02f2219c43314291a063738a0e86e70dcc509467f80021f8a179c2f313d514e6002880c86070c0c29c40f381e6283233ec2e50bd519e642b8a128ce7214c509428b80020a2a338c855142516a600185a888030b140a0437586ea284a1bbc37714250ba617484008cdb0b9c365466b85860202076c0ed141903de07b8a0c81df03bc50640f181e2283207ac0f51419195e1608034886b10d450a443d887a285221dc43b142910e621c8a14834f069c50746558342283a039c00300e506760ce8a0e8ca70b143484315862a2842328c6e3141d193e3728a0e8c831b7c5074447860627d218ec31d14210c4e1898a10888300244fc4417858616da1fac0090a8d0d8622084471441031620b80c5177e2f045db8bb506220d840628bbf176a19bc5db4361941a048c5d08ba517220d84186cb7501962dda062c64107ea2e8418683f51742193c32080c506c22e4c5bc83f30b620d941f583790bbe0f6c5858a371619193e1fa8ba10c8228345c68b91018a0d82186cb8b17220c341b040c596ea03145bb453b9b4614ec6d2419f833e283a326c2db05c60ae2325c0cf019a0ae2323cc370e2630e2322c04b0579177e2ef8b1e87eb0fd45d445c58b8a3a02321c5c51cfd19061fa8baa86cb0d945a545b18b622d6a02fc04300be0bea31ec2c9142118ee72d8e5d094e285231cca11055212942af46379aa20ca46a945ad85860d242d64633990e1dbc64446319b46220c6d2461d85f203ec17d4345868a0f341de46178f7a1634383460d8e42077415f8005057917b666287c3198517a664a8c97190e322463d8a7318e5179e1da8a4d077d17963de87808bc7181c3c0449f893e28422f0c161087515ee1808a3505f910de1dd8a7d07690fee50882c907d216721fbc87f10f6288a1f8c81f1046124a1c2ca0d01ee28d4079437b846208b21b8c49d02fe11ea1b5c5d90cb10d6e0a5854486b30e144418a1286af164c18cc31914210d0e21b8a14866f0b042bd414b82961a8450743339052209415d430b9aa20cdc6a9400b86861784199835906ba2f9c1ad83f707e2002c1ab836b06e22f1c5da8bc916ea0dec1858b7716ea2edc5da8b47169203543068a0c86172d3c5b1830b16ee2edc31e8b5886172dc45af8b6f170a2e641858bac87e30fc45bf83fb06222e521fbc3fb06220fdc5cc8baf00162f222f0cc05181d0d0e6118c210bc230441a18c128bc30d745f184290862106e6028c0c86bb106c2f083f5175e0d741fb8b9a8bc32f141fa8ba917422f0c5db8a5717690fd61ae8b97172a0dec1b0c33d16f50d7619e83f117010cf61fa85e10bc60d741b085df0679178e1b28b4c8bc316c45ae45df963a164c58d45dd99a2001c66945d39a1a001468745cd9422346c1708d1c8b9337744638dde8b8f171c72889751ca5171e5078e51091a394a2e2ce7d0a0239ea2dace9d06063a7a1fccea500123a9a1fbc3f1170a0fe42d8836b16c10fc61fb85b506ca0fc22dac5b116bd0d965a38365141a02545a445b39422340467f82a91429094e6438253191116c65ab85db16b116be5da8bb70d0e1a0415f45ad811602022d5c5850dcd169e09282bc8b4b38c42228e328b47243455b890e84831bf412087008aab05642aa43cb8dfa1c040b1824107951686303859f8f7a19622ceca1108c60af4027831a8b37238447182ba8b331b84507459780aa0c4a2cac005129a11422c1c65d03ee15f633482be8af307840f182b88aef1e8412f8a0e8aeb11f42408a208ae728841348231045515c61e883d30c7228322b7ca45042115b61198149042515ae07980f90f3a15a60228a0e8acf11cc15e804101f115960af82248ac7078c04042b5846607840a28212855f0abc13b82b514451586208840f0571157e50888c7063915765098855156e215a0fbc65d03ee19622adca15015202dc21c455988c60bea2abc8511425146e43c851b10dd1556119822c8aa7089411580a90aa308d415e454f8f3a1e8450683dd0a9b024c077454b911e224c15f454994260afc2dc847910ad15161068a3f0421150e21e8a5f086d090e6438243191115063a387828a6f1e7429b453f8eea1dc4511453d8e0a2a6c381453b9116221c15f45378be21ef43c24317862e284229acc3d18a508e664382391911149e43c8a9f10e5148642c8a1283ab075411182ba8a3f21e455088768a3b1a5c34842ed9cca0bb4733451b83f60a9a284cd751b15141e6f582e91bd9139674384e48a0b100c27444fb950e13c227bca11093a0c5a25cc4b91d21139625c8e8e89b713cc53684e889af197c54d866089ab283c37082590dbd130e5088497063112fe27f81e509dd12f627f84ee89771c343888a2289733a2c1798e8c896f2a241de44b58e921d1c15d44b38cb22a8c32d44b18f7a17c432c40a58f3a1ef42f887848033006405244af843e0afa153c2a7057d08fe643823f1911119e2338a12895b1ef43c2431b94220b5c53c831685af0c6c50842cd859a0b1c15c4097812e171c50942d185ae0b42143c86f050e21d2255c1610865128e20184938a2613a2247c8bd1182288a23cc87d08f1) (ReplayFast.packedGroup 6 0x1d123e5c1cb037e196a3e0c3cd076d073e32081cf0c9d1efe70a87b79c5238ea1acc35905791ed638686bd09721b0420d84e508610eee1dd8a81076d1ece6338c7a895f176443a8287095e197a132c90904ca24423d7c663153e19723d6c6670b9e197a3d5c4ff09d51e862ea84168f371e743c64779818e032415c42938fda0a4c5094777890a011417c4775845229741154773818e03243914133866e0aea098c133026228823b8c9b90a02079427746d583020ae2367c6cf0daa24223b7c0390a9910362068a148edb1f0c2ed86588ed7051c3b4c15d08011d9e50680c70e591d8e0a3817b08010a6e487829b12111d3e15c85790281072604c8a0c8343283c0e4804303411c6e16980c90e351536506825b0a991d2e147828a8e8b00e4064817d0cad1cbe27f81ed09dd02263cd8797141a031c044472d941a096c04380ee8e4b1f0c3c047238816102415c471f833a298c0cf41c5838a072415e45438a86285238eca0f04b6051c0cf471b8076061c32b47178bfe105a38ac8e511ce0aea0f5c1eb028e082a363c8b307be284a35cc8b311622834242804505f5108e3ca878881ef283407b8a4101e10fce34886d719261a841cc8ca507e6173436e8c7f084634cc35286e3192a17746ae86ab0a1232a46b88d8507fe10b469a8d491abe35cc6c386ed1b3a1bcc6d886f51b8a1be422c870d1c0a12e470a84291c520fe471d84e50d7a1b022d8ce350b611ade7068e268d6b383471044539bfe374c22946b39b5236f2358cd7f1b311abe6bf8d928d57355c6b646a987d63502352cd2d1a8117766968d468847177421145cd8bba1732350cc8d19411a6e6468ca68d2b16d463b469198c631da347cc6318f910ae2158c52859b0b34617468d982e30ba345c2cd18511a2660b8c288b93172435b8e228b93172434486b51c0117262e48e0e8d131a1c22986b31ba91a1e34386b11b7d1a1e2d986af1b5516ce21f86ab1b2910fe21f86a91b0110fe20f86a51add107e20f86a11ab1107e1f5869b1a850fae2d983eb083e10fc67a45b38b6634ba1f5c60d07d61a5465c460d8b8e1a4465145c78b8a1a3c64745c58b6a1a3463c45b58b6a1a2c63245b588561a2462a457394da13f427c857288570ff43438c3e87fb0b342158c2a859b10741fe8c18806b003c00682c100aa0b3401a45338e32076430645318f7a180c3c042738f961ae20c5c2730315115e2998456826f14cc09b44558a62115219ec33d0d8d0de619e8ba506f2171c5de441d867a10742da8ba685db0bb42e246bf8d7e1712361c2ed0d851c3635f86c28e1338bc72047039c5a390237fce2f1c7d1be67168e3e8def381c70d46f59c0e3862379cdc908b91bbe6cf8db68ddb36846da46eb9b3e36d2373cd751b191b966bb8d8a8dc735346b146e19a9e358a36fcd4f1ac91b762178d38873332b41cc46db995e0e6236ccc8519311b5e6418c988da3321464d46cb98b631ba005c00b18951b260058c488d8f2e9420e433d8d8e0cf45be46c796f22e4a1fcce9507f110c674983f888533a5474c441b9d263a62062c0c518650f6e0628c30801703140058c3486bb0f6c60d40c58d8e106c2188429018a0d745f246c787b6307a362c3db18390fe674b83f889733a2425c45c59cf21712361ce770b89190e73a86428d8339cc32142ed9c9e0bb235fce4d05d9177e72585de8d7b39242ef45b19c8e16c235dce450b611ade70585c98d6a37f222ecddb08b911666ec84588a0f375c28385c91bc9141e2838df28d6b1acc35a8dd10b92378235ac5071bdd1ace6dd86b19b4e1abe6c886ab9afa1aa66b586a59aaa1a8669f869b8b6634aa217ccfd085d10b667d842c884733e421145d399ee108a2e6ccf3083d16ce21f85cd0ba633c42d98d028ba7174c68845cd8b9a347a1ccccc107310ffe65f83fe87e732f41f945ed99760fca2eeccb707d510fe34a843f0bba32d42f68cc68bbb177466a4695993e1a46645868f98ea1a36630868b98a21a2661d8687984e10ae1fe8c14883b2eec1bc43fd8b8e1a1c215841d17ba2ee41fe4687980a301a2e3cba30b6b2de45c74365961a0d9222fcb0b06c90fe622f83f90b6a3a8a1fcc3f91d55117e22f85c70b6a3a822e3c3f91d510bb61768e630b8e3962176c2ed1cd9177e2ef8e610b8e395a2efc2ed1cd516c62d88e5f0b8e39522d8c2ed1cd1117622e85c91bd111762838df688b311642e48de688b3141c6fa445388a617246f144538a0e37c2217c42f08a616cc68544538ba63462217c5cd1a4d10b6216842f0b663422217c5d31a2d10b62e68d248847108c21685b31a0d10b62e98d1488471734691441f883e108c2d98d048847174c689441f8b9a34821ccc399083e17b4667441f8bba33721ffc45d07fe17b466643ff8bba336a1f9c45907e617b466543f38bba33621f5c45307d617b466443eb8bba335a1edc3db085e03145f0842287b73014605437986f210b420f83ff17bd0de66028c0886cb0fcc2d8836507d60de41ed85de8b0f161c0238a0c8b73373c1e98dcc831f063c0c880b30ab1158e16180a10ac50506162818502b605022dbc2c30b7216da040c2c3010e0202342c7bd0bc518d64b184a7142116ae507870f0b5502fe16180bf014202022b7c233029215bc2b6451d858a14722f5c2c30ac5002600489f88a8f28544ee84aa8737))) (q (ReplayFast.packedGroup 6 0x1e744bf497d88b2234c70a883f11aa141c4be8dc0931f261c3c0498d8046006c2a8809f0ee9251e4a38e3280eb01d403d820e80df01bc03b820e867b1c3c19e498b8f3a261c3c6498980aa0b5a4c3c7410e7e0aea4c2c275057d26060118021003615443ee438b9b460e2c6d2485f804600843ea85f5141920fe7048e111c561c2438684b9107e1394360885f0d79111e4e184468aef15dc4bfc78515661e0a4becdad1b1e365a359c6b308a525ee3dc878892ef22c445449758f022a943c449718d3e25bc48442e185c228424b5c20b00e2084240acc7b19211f265068b8d10291efe46987be80131f2400447dd88e61f722a8c2330aa1259e506804504b603b24b2c34709fe13d24acc43301d610ea3b7ca0d079a2834064876e92ab1a7448449518e161a9c382494f92f2260c1fb49438a260794341482f905e20cc15d434d9066175c20b42c7869a0a3c16388009283047c090836108e524fe2258a20927b098c25642a98552285249dc2fd14ee0bea018c031009603b249cc3d9144124de30e805f057924d64698e14926729dc1bb493190322854497c15f0fed24b62df82be9257285424c84329253285424c843a924f113450a49258c16182415d4769830a1da2491c14b120d24863a189db1361247e2dd87e9057507263ce8147141d025604a81c8923b283c242819e9237206400182bc92331cec4df89b0922f242c5548910833f01140cf45598596156248ac14504661512489c04110a524360588342920b08b4523822891fb051c12d820a91f70f743bb48f591ea0af23fac7f5086523e640888f7901e12d247ac34107ba010417d48f380820af2478c7b908451e86022848905f1180630087a091df03bc03780f083bb30dc61c81d903ba0af22bec6670af902b60cf80ad0ca923b610580af041d23ae148830091d3047c0908a2082a705140a9840091bb283c34f896f0c810aa61548a10902b0c4420e88151741236e3e187b90459236627f8372895b181c256478b818628342fe878a900b284c40286728f6b17ec3c1436586ca38ac384885f0f691afe2f8878a8b930d943da45b986ca1afa2c3c5b90b0e01243e7845f0b911bce2dc86f288a7161c2dc84528b630d942d846bb86ca1aea283c5b90a0d1b1622f86c48b9b1f3c2e643eb88be1f3c02483eb1a8d174e3e785d28b8f117c02485c7194d10b63e7842c8dbb1f3c36e43db88be0f6a1aec45f06b90b36024845f0599031622f80c4887f01243e7845f087e364a354c04908be1f3c354469588be012434a45c588be01242e245b380921f3c22f85b2883f012422f87cf083e35b2345c04908be1a2a306c45f0092183246bc04908be171c650442b88be012421543fd88be01241fe441d88be012420e431188be012418843f38b0e1f3c1b285b907e516d622f80490b6a31f2365c00b0d951c361b2870c85db0d9417646c386ca1b0a2efc3650bbd1af61b286bc8def161c37b46f58b0e1bd222cc5b908b111762dc8dcb08b923562c38e0291a7161c70244958bee17e415d43ed8a2e12541f6826f0a5a0fd2468c15f080114c629887bd057617fc3c048cf941a0f4401748cd942a232e0b0822c8bdf17bc19b48c98472325245dc96912da288a456c1a50b1a160a2d5ca0f0b56161438788ac916b215c1748a209167041415e4681941e1a04456caa90b31224650683d1007603ba447c7c30f7207942344251990e0944644488d855221e2445c32700820bfa443c63514290b3e16782d5057117462e888728beb2edc3378bb4861b2dd45bb830d0bea2832436c14b0d3e084a435c127024a15d2434c7430f761e02433c7bd0e0d218615f87ef0a3520f638a883d0575217e71e8e1f1c49217671888191c65216e024845f07fa191c29a485984b603ba42bc323064a28823f6c46305460c7204cc7ed06de02642ab4855812602542ab4853941a03c451f80f490a316242bf8336909f023411a8212909b283402283dd0a99212e3c287890c0612d2424ca110c6e357a423c6371ab521161df83bb05b21de2421c44f142918e631c8a14907b26e4364c7e91211002e22f86c91086309431d883d0015210e1ed800a8c77073460845879bf210346fd445f97b2052c5ed43658c762842024c04906ca161c22f4049941e117c024836490830f7c506483f9d360fe241ec35d018920b6034806701e520ae24b847a9053191c6094827892e10ca01bc04d006e195a412c297050a21da40cc94f129a0afa40bc2bb0c0b18142c78336902b2edc0918bb490270f341e0480d80aa2022405c8df1361202601c8656836f071c0e8865a836306dc0d88658900f197c0e08658900b2a742904803893211ea400c2a505150f7e1ef88bb142512ce2ec84b286f31c2c3538706865f0cbc15e409d8a2613d2041c09d01050cf638582be842f085c0fa865a86230cf418883788fff356c3fecd311a891ca661b872918711fe6718894f1c6500be079802f01dd073661b81cd18711fde50a834314f210ea3f9c8810b9e21d23f8ce111c491f9e61b872118711f8e63d87e198be319a2a5cda30a9636923efc2df05b20ae23eec09f01791f6e61b871918711f6628c8a148faf000415c41fb90f207ec4374097812e170c07747d5976e2ed4097c129025e0af23e9c65305751f466cd8db08107020c33547cf99da0a4c67747cd80ae) (q (ReplayFast.packedGroup 6 0x171a373c34b0dcd14261a58508859b28ec166443f869628ec53884a7087d1aa651d8a710d511a5651d8a710d29171651d8a710b8916ce1a58a711476129c2d9468b94761a2a306ca3b14e2183246bca3b14e2235a215ca3b14e210aa1feca3b07f90c4651d831087e7208c1a583f28a6b29c429a45b594e228ec2da46cb94e21b2a005ca710016316c63844b9904612e2272c82309c92a761a58d70953729c462c4a9994e2315a537c34b1ae513ce2798a6f09d52a5e3de858f0df926be3e789ae80a700f402943b58c960ed23bbc3d10eed107e538834b147634f420f4a9594360b9440c476d82b208cc2aa876d04512a4e0038a209523052c4858ac312452a2e4b7895e8cab123432a419f891a25bc0cf8a0e950f26e40498a12950b286c21a4a838492288234dc69b07fd29fe0b186fc94fb011c0764a7b891a257a53bca7b05ed050e0a184009047285474185191d090d2e6b3834b1ace208c6b4434b94260d2c6b44a75990217a2539ca13103622c43384a71989a079c62748c998e631fc4644a6d80860bea4f1c8c70bcd00ce01982bc8f9338946d689e2883b28ec1868a690f922e2c20e4a6987a22922532c3090601298e3de884a94bf010c193893a94bb1f0c3c245598086156252dc9351c511b560c186d494af1a9452ac6a10b99294e51d8647141e077442f89a494a3317c11c8c671029293e12d884e94970fa406183b894930fa406183bc948b0aec417867e94870d541da4a4194762e842fa83fc845f15441174a3f947610743e44a3b96ea032c5bb4a1798d231ec50b4a378a0e352251ac7370e720aea123c463048e215a20ec5f50839219604a80930ce5218e23c886310ca201a48fca13100a247c2ae4a3382962422518c185030e11fa1e3c3e3078e0ee2517c183030211fa516c40312851f3e1e287ce81ef012c07b4a2b8f2e1e0a514c3ff192232924f1c9951c21174e01e82b887ff129c2e94049894e01221ccc4a70da232041cc8c950dba32a437183ff0a12141c3758d491356357c37c8d7313c617222e6c4a70b99289e25383fe8db7129c36d4a25894e0e62354c4a70d51107e253841e87e7129c1f947bf8f7a1c02067c3dd1425014e06780530cad03de506803f01ed1b966988d4b143e1b7c6b986e51b0e1bac6cd89ab1b621be44de87bf0b91287e6a588488f1b17c43cb878c943b238c4d947e1992a17a431987e09437249c42182bc9433121c2d1472b986e1cac61c4a1784723242505ce091c21261624389069237210c48d4611839e261432741f5910207d443b432f8c22183c340430389fa0c0a185cd511aa60c2c197449f8e0e1c142c9849f062528263c8879f144524b64968a12940f0cf434f83869237249c48d4a05811a03e2501ca15104e125c055c0ab087924b64968466930302344c048cd942621f44664827904e2852500c237046228824ffc017002211fa486ca1502b224324fec23302b22412443c497110d27ee508831d14760c623c7c78f0f621e224fcca11094a016418949f7941a046c1c249f587c224e24f8c9f1142927ce131845b12c527c625284aa891b12344b78a0e894f32cc12f8cb0818b129c06288d1185903160628c4491a330dc61c8a6918491f061a387c08ceb19d433d82be880f078420388d08413024c12d820b14d608224f7c5d9100d1cf63dc878085430a8414545058e761cf428983470a5e14124f6ca0f0f2a2372255ca150a2612aa4f5c1830e2d27a62ff86030575279e46f84b51361105e2dd841690e321bc55d887093cb004c0078a150e46144c0af8342817b0af42a8809100cf01bc03a80670179278e6c38e3b1b3638a46d889bd12690736609868d141e310462181cd184a1a224efc3d30ce11bde16486f693bb1eec2f8865e939326543188dac936f283c385869d0c9d26d6259893f9186231c1dc48d5842225ac059846291a7024c10548cd8fd620122c8c591062d1f3e1e78a208def0f241df46d98f761e02368c6d90da2321c6448c7f14e631ca37ac81112bd1bce28089b912851a1e2ff860307210c365d0830d0621117e379845e88bb117422f45ed88ba1bd22e9c5ed0ba50f6e1ed8c44894f0314623445f91a61bda229c8d31c2d10be2538da91b85012622987cf0092117c343442d885a1f3c2178d3a8f5310b469b4507885a34d2253c50711a911666e3845884c728542538a1084bf097c50782630f522832456c59b136d20ce00a89b48fbb008c3ee40099306002235fc7bd0d7d1f664ed87d9119920360cd88ac8e2f030440645bd8e7216f438b476b82f61daa2f0ca150a26178216dc2db13910b1e20482c68c0320cc30047699c6238cc2d2893e8e6b101c3b4429585260a52346c6c50d190d3639a834c93b3204440782ba93af26e414d49d383720aea4e7c28b057127362b084ea9397100c50a49c9880a20024decdc508b126ee02b8656936f0aec3568733136503d6506803b01e926d6391880093671a6432945ef8b1e17ba4d7c857060107060e881c10e0d0d362de834c8bfb0fa41e040cb819617f450649ad8b36257a4d5c6f30de926a62a88904934f1ee4408898e934b0ff42158535039a30921c5c38b0c62284a4bece091b0a36746d88dc512f9019e033806b041d0e16506808d0709266e6d6899591aa370428349938046006c3c287830f862acc04f85529323) (ReplayFast.packedGroup 6 0x1e4c0a8820f07ee02542ae492d8356065c49641998332213a59aca110922079428989fd120a0fec210809f0ae6250a2fbc5f70e622b422fbca0f142a2bb4544852504c6059450884a509220b243dc81e512ea1cfc3a085f10aee1e143c987a3071a2c7425b83bd078a28043ad875702a22a5c2cd863512d20fdc2ae891f012a140410744178bee105a541cc7b1c1239c450882c90c6e124469e8db9193a2a242928d290c62059458e83bd1af20f144f982530dda32444d58acd1a6235142e58d831b3a36c44de8935107e26546d68d8f1b2d0e361648309071a28e2129cc871912094c5414aed84c62be45614acb88c60c6a4bece7112f914ce2998c368f931f2471b4aad9c62246c719480b93b6202a38ccc370e3230e254dcd8315d92a66229883e90b70f4c42d8aa094df1634380485b861228e2400ce7110b62cd470846db86a2200225bc8b1096d10b636d842c944b289421646dd8db61b7225cca250db910a625c8428883712e420d46e794de1b9a513ca6f1b1127ce5378d8687b70f6c54d40c5818a2a6a4d3ccab144d20ce6218a9887e71b2c1f9481793b2205a2b5c25f0ad51f765568a0c8e67203c4d345d7802220ca245c0210fb90f3e24583ce81831ccc2eb4035818200d234ac48d13e504062c987c3020219721eac2a907a9173634a85cc908b26543588dac861f36c46d68aca841313fc104428b818e032452687790fbe11fc145830f108902fe04380be84872edc5da82430fa92cee1a383cd0775158e6d88d8f1b350b566bc8398853f0a7c145405385aa014a045c08b0ac5026e06680858136021259acb351329111e45c844691af235c2e64aed9b62365c5764b3985920f44534857d9512292a0bec1490339014e0be80528147283451d857d0ef6028a124cc871912094c124830280d70894035822c896f0f4c25b8aa0966f324434d4b1d868e2c7258fcb1f142d0ce619c8550966b36b4599cd8f1b2d20361648b328fcb052c1054679834a20321e1c3470785171e3f2867887ff171c1ff4b33868e0f244114b319b1e366a597c56f09fe02f2596c63d15e62ae233ec5cf0cf928ee2be8a3b0b051a8629a868e8d2b1a5411c86a08def0d1c37b4b2b8b1e1bf2505c8b10be6282a594c5db0cbd07360e68a98964f1e245538782953b357454e4b258be21eec3c34b238f861e22590c5f1155d2c7e58b8c90963b0f241de4b0b9b5a2c2a321c463147111de29a847718710c165db8bb5060a1f52272c2ed0d7612e4321842909ca0fe2456c811101e22b258dc04507c2122c17b4b198f2e12543c146d993d21b6258bc63318e511de6098477141d2bc657885cc8487001433a41a7834e052c484423f847e090c49c4b15971628346098a0f174217d44d245e38f76178a589c4531c512c462e68ad315e32b8435046e59716304c5788535000a1b92587cd29142234f431b8aba961b38a4585c45912692c261648a10960f1eec582c0cb0f012c0e11c8c908e2f1384265820a861b0c3451f8717171511de29a89a508ee30da133c26706f52c066548a2695ff38c450d8e328f0f1cc43cb8786879f14941e7825c95fb1c8c4a14afb8f72261c4ba4ab9808a2ae257cc80f15f11db64fe876c95f3229c4d34af78b36258a57acc4115310bde17b82f895872584561895c95e7123446f896295e32e2c5068c13141e14d44d287db0b5d2bbe19088ea95db26f46d68935132a20fa299c5331871172e6ad8a9c860b0b9c33a42f7860a0bda2dbc5cb0b6d2bae01882bc86730ce45004ae98d1214d2535c1e903da0ae249cc857127228e2113ca6b044d29663a18974841b083452c820e95cf14d46344ae58f9e28e2571cba10bea16d2570c5350d212b7e35d8a578c861392355ca570d552b7645d896295b734cc6a24a7f94fe08a256cc69114a92b5e6ad8a9d1b05211e4238a9c95ab122c5104ad3986e30e40ee82e50e312b463dc8974959f365c4cd4acd994a0ffa335c53518d231ea042c0850cd50bf6021832705f926be5c58a0d174217d434a405b8b26016a181c2c9135d097612e83028fff1ffc54e4a39860228e417f460d8c1a1732565c5ed08b21ede37c89350f6e161a564ce31152a38ca563ca15092e284201ac03b0069195e01d865684c309841f08302958b2aec3574ac183ce1e022eac9e9155d16f62ea85bc955f1ef42f28aaf0f091aa635486370d552afe2868abd89f213c255dc6a50d552ae61e882f8956f13f451045b38b6618c43594ab5813e0af2558c4e50b62190a556c5850cd2028a555ca0f12de26da554c8c71186179a2e8c8810ba1105e3a0841694e3283c38785850b3128766128a708fff34f45088d290c6e1ffa2ebc6ad1439105e2eb841694e31a2c5384aa388f216fc2ae4aa187be22c41dc4a718a6a20a44d248479a7a28446998d45108d05464628440828705440a14a65919a24b2529c7e90aad1c6638c8721057d101e0a38406901b15f4406858d14772a7c3314a0b93b2230c4544401828e10023d5c3470f55208e53283be8d831b0427246e594e2294a1a5c34b10461b921b2c82308a6282c1b249a594e228ec4d2497d904625f2024c34b147629c402443998696208c1cc483f904620fa42dc82306c917265388a3b10b5161e41185c8894f29c451d834b094e161a355c34b0d550fae5388a3b094e0faa2e3ca3b14e2)))) (q (q (ReplayFast.packedGroup 6 0x2bb45668db9101a35e46c7834a807b31cc50b89a70a0e1b842fb8c5f0d221a6c6988a1f0dce34f450783cf0942124412484a5184a18dc2098e311c12387c7388d290d221a6c6988d450b96289c3768587007a327417b8a5507922c3c6bc8d85061d05b6508863100c228546c78a0d094a07943d58d791a52304c1ae80c500162e2c51f868d05aa29044198c6d0da22c546348c810bd21b7431b8c25141e1284248846d03b62b8c1e7816d04a632444d385070dc214243758e0904c62b0c3de85f5174239c47218d3d1a92357c4f98d9b1b6217b41e1863100c228546c78a0d094a07943d58d791a52304c1ae80c500162e2c51f868d05aa29044198c6d0da22c546348c810bd21b7431b8c25141e1284248846d03b62b8c1e7816d04a632444d385070dc214243758e091a92357c4f98d9b1b6217b43de85f5174239c47218aed1b7226f449a883f132a36b46cb8d830b963514698869b0b8a0ce462f43c398e626bc34d8d311a8a172c6c18d971b5a116449a883f100210bc6dc86af101e2044587860d0786317a2fbca0d0be22aba187cd9d0d620c3a2c3ca0f079e0924704840b151a39c4609872308fe1cbc2778d7909f2360c1818d9d03b636c430685ed161e1be435885871b5a2c3471d43c3946a1e3219cc7310f190bf669485dd0b96360c6cb8dad08b20d942178b0f0d5d0b5616a8b2114190b5650885f7081a18f434a81e5141e018450a8c1306ba031462f8c6b079e104c7188e091c3e102c2108409151a39c45c58a3f0d1a098c25084a5092218dc17e8249184a1a244198c6706722b0c64e864b1a5218c47218c1306ba03140058af91b720f0c69e8d8f05a90ce64828339046e08c457245f7942234a46098b8b147e1a345068a1500c20d74062800b141e12946128689106631b43688c9d09722c8464e8637092212847388d290c62390c62f81e508da319c6c787ab190217a46bc8e091602141c37085090dd611dc6dc89ab03b614d41f98acd1a62287c4f98d9b1b6226f449a883f132a36b46cb8d830b9634f46a2447789420794248846d02da0f3c1648aed092628041c98477166911b616483cf048e215c572406188da01822e9ca570d7638e4272ce090d6911de1908a3880e71ac44e4404f809e01ca1f9cc5f18ce1a3c58143959b3a36c21c6c9e102a1076e61b81db18710d3671b84e48507317c2e2823914a907c60f8838c82cb13fc4a1406182ca283c0308a0d14220f44022826305ee123434a89610506238c2ea433f95860304456880f124a0d320b2ca0f142a01845c68a0d0c62098c7218ac305c20cfc639851303ca059464e8a8907660e543b98ab91b722bcc70f8e7109da13fc6bc8a11141e38240618ba103ca08e4609835d018a317c635825b147e1a3469484a50c6e175c4458c251a7a1de43448147106611dc4278c6715fe0fca0b2c33f03ca28542898263141e2b0c1708061141a096c02281650a4a0f4455c8a3911de1e844298af30d2a04442068247144202e42aa846314210cfe1318a0f142a2b0c1708061141a0cfc55c8b070d2a1d04559859b142206ec25287570df90cfe1318a0f142a2b0c1708061141a01140b2852507a22ae43d0885315e61a54206828311c60cfc12381e70db10fce34783f2883b220443b433f91d204c43dd85d913d21b6433181bb130d091e28584f90d0507660ce81d908c5018659080608333280419f833880c317dc11c81e5142a31cc507826315860b840cc8395147204e41d98a890a4a317c0658e4302ca304c50884a50bae10741938c250d1a1a2419c883318ce1ef43c2825f048e132c579820f04220bdc03081470ba51b96325815f120917de5078199019615dc20b8263142a2b0c1708395147204e4544852502ca284425285d7064e0c840f287b915a21e143c987a306722cbc3ad87570dfa1c140dd81c70b362bec31a86950fd225a417b803d0dca0c841938b2f0a26102c0f586f3012a19cc4408479126217da372c2b900c2054410783f70a0220122fbc2591215091e69e8d29193a304c1ae80c50016317c63586d10972284431b86e3190217a458085071a92357c3738e711c120ecc6dc8a890a4a283c3188c7b19222b346988d450b96289c37689ab0bee28441908c5f0816051c123863109da25f428084ff161e233458845f78ef2192c58a869114aa2cc45878db11b0a26f449a883f132a36b46c78d9683d7051c0f5821309f20912123c4c10a160844122c247048a215a2a9c02308eb027c2a9438d84d611d20cccb211a5232742fb823918e6304c1ae80c518be31ac63f8c951602141c00586d7097207945078a15151214941318e4302ca284469e84a5092218dc164838d1a9230943718d5f096e30b43738a8304c62b0c7218811101e066425a8684833338240b28a11141e0b241cb8a39064e1494248833906420c8c69e8d29193a31cc609835d018a002c11c86d7097218dc3718c5f18d631fc64a8b010a0e35246af86e7094a309461681e50c6239c459a8ba1095a0c4412f8689165e20cc6bc8a5113e62b343768d311a8a172c6c18d9d1b6217b459f8a0f0a6a1b9461b81dd03322ae259fc69114aa2c3c3588dad08b224d441f842f1b1e1aba541c41d163a0ef434483c5106628046338a830996237c31a896d12d22cf2541ca11071a2a0a59ec7bd0be217943c2899d04be) (q (ReplayFast.packedGroup 6 0x220440c41b78f9606dc328436d930e1b62033ca15080614bc0a0851309b5018e0468066803313dc16e805700c61ef400c40638a5e036c20887c6803313dc59c805707a214bc0f282dd02820a4c24e8abf06da25bc401835306a228c423f874f08f60b140a582f5142a27c42898a2d0de6037c100820503fa242414a88150eea238414c826d13d21e1400c879d10b6018a401c52f028207942518a1489ef13dc2018a1489ef14bc16e8a1512c21eec3038ac111861764456814112ca28c41cf880305d613da4b2c52f0945258602b83d103ca14bc16e8607028228544f889430946034c1a98a31075a1d3c40181fd040a0bd440a886914b9075648481d50aad232e0498d78915b164c02c865890d3097c3ce80ee90b721ac076436d86da0d8c275483f8a26058411248158a26232a07dc0df01f6157a240cc67102a2b321b8c48506e10986240826090471a343238af4901b1eec1b5471b81be03ec4fd43b58bb61c944ce886e828305042018a14835f0fa41da414d835606bc34e8611120d050629782dd093a05041a3835514621c6c23d41418282283429785f10f3a0a4c3ee89b912de237c4aa814c8e3712340a08a0d0f3a0a4c2f887dd1372237c402895508f111160c282b8829b0794149881f08f220141b6809d142905060a084031429050602b82dd0a5e0a4c24e814106a60d44518847b091a26e446f890902961d3a0a0c2931372237c4b78909029626e414988df122e1c6c1e882dd0a5e181c24e81e5028221a40a6877901a627c20a6c3c107ce0f8c50a85e10a26058404e814d088a099c55b471b87a2203429780db09c6104438d480d8a5e26e446f81e512de0a4c484814b00ae050423f880c8e371de41dd405780ae1c6a406c3d107761de406989f09003237c49047c78ef2120a3dac73b0f2a1e62238c9c70d3226cc2e1879702c611c411647998f062a9c3c4478d8f2e17ec3c147879922269a3bbc66f01f11cbe2f8878681e301141e880f08dcb01d415e46e19abe1b9a319ca550c660a0a36ec59306351b6e24a87868d7f38244f98d9b0dde26ac54d46bb8bb221d2220c8c113c21f1c22042d985b21b6a214c7990f110fe621483f88cf338a46cb8b0a8c6b07944b243ff8d362c5c1ff460d833619e22fbcdad08b117a606185fc8ba71ef459545878f52352225ecdaf08b111de0f284110ac211fc05f42d589fa0b52236c64b0bf9101e0c08406807b2b1c01e443183de128a20dc0ad05790f0e16987768733106c21843658b2620221a5c73b0f2e1ed219fc275120d0ce65db867517690c3e3d58a8d03b50c2654684ea86070b242fe41118222288217bc7970d7d0a2e188868884a7357c4f9423f88fe273a11bcd8f0d5d07ae23f849283b70d1c25e416d9c26389471e86bd05da106c2e9843080c301141e880ee807b00f4507804507a2018411b8a1080c3284401e83d102da2e3450780450c62098c50a8e4300c20b2417b8a39091a0c244b18ac3081a238c0ed803d07a2283c1648a390612098c03081eb067e1cc458383b883d7304c1ae80c502da2e3451f868d142a12946128689106631b4507803d008a0f4417b8e1f04c612344b1840d059228e469e8ac31c120c24191888b0c6e12442508b1b1ce234a43188e4300c2002c62f825b04a6319c6c78af91b720ee437b828b160e07946bc81eb193a023457f839883b7076c11f85bd13b108fe1dc80cb155d076e1e88a0f059228e469e86371a52304c1ae80c5001628fc34684a5184a1a244198c6d0da2232436e86e309422c6c248823f18e6382419083231ce2317c5288943140207940b289a71b1e13e459a846d1af2141c1248ba103b614246a4860d07fe1bac6af8b0f0d4a34cc2ee89f30d5e2a746cd8d831b62365c2f68dad08b210bc1b242fd89fe024c10742d589f223a2124cbb702622ed20b6ca0f007a0114131824914220f440b642499422283c1e7803d07a239c40228d290c622854721806118260d74062800b09421294248863705920bdc6128a39091a079461683230c6a38241298d3d081a238447187ab08da12546bc8d8f03b62bd463686d1193a12e437185090dd6092402283d105ee123431a840d08ee2ce2124cba1155e0c4462f868918ce14d464085e907e62c0456685071a62287c6a289f30b96366c6c18db11b2e17b46d682fd08b229541b28691132a31cc5768db8846f098c0b6caf305ed054623f83c08147142c55e403d807a237c1318a151422258c4b4896d141e2bcc5618491094228341648061079e07940b680a309c6133c2f885f70bca1d1c3a489d9101a208c1e98b3c8147285450884a5141a079401e88df04c6258c4b4896d141e2bcc56189b90a2601844b288cd0be21ef405184a50f7a17c40f289b911be2484289896505921b6c2508491079e05b413189050dca17943c2816310b61d1c4ce8793152e247c0a883f6814717943c2899d0f2605441fb88050fd2279c0dc81bb0482028a0b6c23704620c0a01ec2d502da284450a840d141e0f3c6948c1306ba03140058b8b147e1a345068a41106631b43688b1518d232042f486dd0bea2e843188e4300c21284248863703ca1a54124803d081a1a543de8a0d082638c47048e1f1a52304c1ae80c500162e2c51f868d148220cc63686d1162a31a464085e90dba39c43188e4306720fcc4d38507193a) (ReplayFast.packedGroup 6 0xd661ac8da29047208c0e64a83803e006c0ee4a61804a00840ee471d808a1c7252ec04701dd00b618e802d062511d64fe852308ea0fea38fc71f141d29060f38501133213aa51ec4591b5a36bc3188d7b0d5d28ae3ce89b6936726cc509451583ce14544ce84e8943f0b9c29d4a1d8d3a0e1a4e1c9c11386288a3f2c26312c51a8e3518a128867287421947d394220b5c51e831c86cf0a4c1b387e512111a8e27f81e51426024c1b9837711da041403146938d461a4c3e94a178f7a12d44ba49e78e7628aa4f0ca15087a298421c49cf8a5e144c31a49c9852628ca1accda507160d62296c52d07ce0efa2cfc58f0c06167a4d9c28f06e5237650787a511b90b6e14782da935f164c189464b942613fc1a38372810b192c042498583ca2804108492f925e28523a7c3e90e9d25f606585fb077925ce1e68a4892cb25bc0228a0e92b71964091866491231de444882b892ab237c54545ab941e1e742d542a792aa0a9c4884933942a1c8c497c2a313e124ae23180570123024410649238be228aa219cc25141e30443238ae8815702ac219488990ea25944394885910a222451148d7942a144c49748d38a2a276c274471b94221c6c190857a916b284424b82a5062521ae3188d7a811f154415e8545011e2412150c28d0541108e39d84228b631ad42d848598b6a2b32420cdaf13290d061b488b4867722c404c4199846608d40cc833b06820af240cc2bd08c60a8c4fd407b812201ec1064559890a006c00e855886570cac500480b84b6234a038c07100f51f8623186b88fb319344be47158e760aec38a86990fa51d462fd80cb10b228321bac40d0d9d01ee509807b12660dd239acc67119232043f0437580f601c41ba45b5947e1b146168af518d216d458f83f28e4b0f342f446cf92de257a1ffc5c507fd1aee63988d687af0f5c420466d91861aea0eec1dd0c8e283a2bcc2b90af2057c116443f98be31cc11c843e8aff317c639823915b10fce51f86c5185a2bd4344853507e6317c2e282390d35148e00d801d003e0fea28bc8c707d21eb227bc0cb0f0913962728e38893b1b54242847a80330b7400c447d8a2613b2223ca55161e1aba1dac2a906250e3623f81ae84c31fa43674245918612ba100ca0d04b601820fec5090dd5061e4b9844680331ef400c8a0d0f3a17c43c2418588fa0c942bd415d8a460982036c3d108fe17a202bc321064e091200cc0190806285200cc019030a07942ff82c307a2222c02b849d142a0b6415c815d00da20840bb816f13721d244f3851512b21c941c6406d893a14bc1618a1505b2061c23d847d00ae0ae439a815d07a2222c13080a3040212ac28985171286248c13381fd10d615d43ba83e300da22d21c6c5510fb108060bb81750e821b620c2c49d07a200644458057142a0b6453589af071a181c461818513720ed43a1880a830b0e3400c8a15135e015c16c8a6b093a14bc1e8888b014613dc16281850e6a282c23d84ab0a2e250c251892304020eb42bf43b5942a12ac28982a90546154440a83b50ee915fe435838489ef14bc02b82d914d611fc251438d8032285402b82d914d61274297896f07a2222c1e1892b030a11ec1c689b911be15fa1c6c0190786285402b82d914d624ac39a814b093a14bc0c2847b02ba0b144d7896f07a2222c13080a313660e343798a14871b15fc470895b0b36255c42884ab0bc2144c28b89430552248c54a81fd05ca21ac4c287eb057e20643dd838d0db21e143a887570eb61e7c3c8866d09ee149a40cc2670eea15d442b806d103115fe50a873502960b1450c89090fd20aec2f08a950afe1c3c32849b3942a015c00c82d914d624ac39a814b058a180c4f4859b0fd21bcc48449af80ae0b64535852f07e124ae2978779125512be40384ae866315441988a00838707140e1497d93d60ae2395c779076d1ca6394872b057d092e3ca869f0c9d0916125824492cb0aa42af49618a220fbc1fa49478ff22a8c42e492b85ba015c24149298fd225c2491c1530f9f0a8c15e457590ae15d418040638aa2018c15e46618f9e22d2110c2190442084232dc661154e196a42dc79d10b504b62a8812d1401216e24a878290330f8c17447c7820e1f1a028c051062d200e4b788df12111f2e7188e330b4a112c31c47c781be10d23a7c64b077916b62ed85ad05711c9e3bc83bc8c7328845008257041d145e28b826d034511163ce85f10f09061e0c38444849f1e543c4424b849e092c15e44f78e4e0fda051c40301450bae135883e828307a43b5412182420ba207dc9471c6103660f68080803303ec1b1835501b2006450685f10f3a1f740a08a3105d6100c50a42eb83ca14bc24e82dd08f62afc1498a150bc21bcc083813b100a0a54440847905322064173845708a106de4ec88a881f703ec2018a1481f728540a0852f0a26136a033c3e70771006627b82dd0a5e0504149849d00321eec2ec8a15080625bc033834706aa28c423d81b7118e03ec1e8805716720dc417582f5077211fc31c831b019607a439a81530b26014433182bd025202343a782e50296100c43e8a2d0de6080449180ed0f3a18423a7c5270a2a13c42808201100a03b20dbca15080613dc29782dd00ce0d544b780190bb21eec0a0829300ae2ce41b8847f03d2057439a814b036e144c278892b1252140415489230a3e))) (q (ReplayFast.packedGroup 6 0x5943918a1108c60b52021ca1103ca076c28685110f560b241f4825f0f2e07942b784ff068e077c18681c90422082c11883cf07922c1c1818043147203f42448340861b0f2423642d580aa0c6a0efc1e50ade13fc06d83c9160e28e20c8c5130ac9063e0c7819c807f0f4431780c30f2e097c01f8a1103220b240f28629061a0d4c16a84c503be27f450a42d5942a284416483e903ca144c4fe852305a90c36508862f01861e5c12f803f07d2064416481e50c5202fc50a851313fa148c0ef82d485bf05242d342d59286018c39182a3064226220efc81b0a0213fc539855711060a4c4c086428323284459c403f94260f341a3803e82070f74588409981321e7460940ff865a0caa04cc79714220d744118a3f17161e743178a0f0c5202641aa834714261574440887d0e322bd46168c2503c611fc0a08a148133208c1888ba106ba28fc5c5879d141e0d1429580990186036404380ff0ad9026604c803903c60b7c1868c25185a2bd461b818d032230dc61c81df14c207941888ba1147e2e2c061825f07a20b54046893681330b2412f8823147e2e2c31786190c561e745078629068a17940818017058a1494295831117422ce430283970132140426084f909fe284c199855705261fa43d089391472261c02b8a1504d215e204cc099142a1c8c4a142d584160b5407c456d87a215aa081c82306222e8451f8b8b16720ae43ef8a0f10460c445d08a3f1716030c1cb803f1036285439185d7058e1bcc081403f94261a8c049811d007e03e21a2c82306222e8451f8b8b0c461864315862901860b242b885fc8133026440f8a13107220dc41d8b49104628fc5c5862b0c320c445d085e50e8e11c450882e112e502665a4882301321e745078311174228fc5c5862f0c520e4450880c307d20b741718345080e28521c8ca1313722b02081c2930aad02664118311174228fc5c5879d14220fa450787970f461e4c5a680c30c5e18a412f839105c20f4402288df0206024c5438a130aba02644a78b2c820715ac2b68b4b0236040c2318a7b0c390e464118a3f171618ac3ce87bd12ea1d243a38a11141e1e5c5a6861906222e841ae85ef08e20e444af895d091a2854131871b12ba098c50883e900b20b2418982a90cfe0a4c55c471b984a30b457a82c914c22a0c2468a1107d2030c38d83d10fda02345a54b4d83ce2d325a7c3d10592292a5a6c7bd12e929de50883e914ed2d2e12f856b0ada11ca5a4c8311186208c51f8b8b0c56181430c862f1152203c50b4a0582362812302c8110c092b065608556968f011424283d105a618725a2c4b50d092d0e612864716612d0639a8b00967f06e43284a8f903620d450984ff09df13bc54784ec817b006c01180bc886710cc3484b3d805a0af250fca1f06b1160650785810d01050620581408dbf1b7c69e8d48966b28fc34446db8a4a14ac51040c18f72030436d4977903625da574cc2515d12cc66168af4952f0fa45084a7f87a21caa3aac7550eae1bf2349c17102ea05e43a38692939314841e98a9691d712344e44043927623ac0218b2e8e271dd453f41df83be1c4c50748179426206c29041b182e61f1440b88c3036116a638785a8929331fc64a4945928a25245114b1f8b361b3a1b5c7c506d51d2e50882d7062a098c58f42d19162284c168874a965725bc4b14b1f85c20b2c5614a9385260bfa3b1c965091a1d8a53dc695062d2216200814704410e066d18da507022a4c4424a7794220a944fc42458f761764122476394ee2c5227dc51309f5056e0ad8762945728ac5074461881a118453d40519422118c25280510fd919f623182a3063112a62df867c87eb12a41fa4b1b8292190a58bca0f12de16043204ae386422b8a58ac48d12ca0be2588ca13012613fc4d94b0d8f7a1832585c29114712c1e190832701792c0e05381a88cfb199c440867c95f714644ed84f093bb231c2ec89dc95e7204419b4aed88062ada4a0c941088611244744ae5855202aa2b4ca0d04be1e542b480ee95c70a4417f4ad983ce1a124c7c7b9131d1c7638e8a0e958f008c0128a110596118c151849713f52b0614983c2806702d401945a783ca1512127c731049d044602581090b4e044209ec5d911861eec303865e80cf0b240334111827a044255ec53b00060d6255bc485059620aa559c2d309392a9e208847e95371214022861c952f19cc402809501dd299e2ed85d904511fb63f682bc86e300641b88a0e854f02540498a8710ca273c1534a0b80d21dd24f5c0c310a5089e1138224934b265411b8dae836317640d847258a5e0b74392453f8126082c27f4309861213ba179c53f05e51c961a38724886728fc21945c98b92269450745198a3228524efc9df05260be24e7ca13032e06ac23c881f0ce5251e0d681ab067115d62f988c309ad11c615d858f02650f6e1ed8c37018a0d746098c1114ce30e21ffc73708e10da6165857486cf0da41b343f387fe0fca036c2c900d924b640d8a0a9123100c4e74085802a02122dac891141910ae21585b490b328540ac8905016e1fda410c42b10b11f364a38a12829b0534507418585960612078c0f114190dc6165837080c3018450647a7835a24b227dc4fb09d10ed646383b483c70b7c3e641878f4e061a05fc1e3017d0b8e17189ea85b3102416c44179042105a2dec8210b79) (q (ReplayFast.packedGroup 6 0x118c14c82e70aaa27f409b8675017204d2324c96f141d157e509884d12de283a213c6e71a7a35120fdc77f0efa212c343814d0c0e257c4b182e104fe07ec50680450196098c50883d1142a109c19082a305fe041c4f08510884f2854506804501960f4412d88ef0efe1df4425883703ce154415e81590a26299c29a899d118e21ba0fdc6870e761dfc3be884b12be09f4506814d03ce283c4cc864913321a1c3bf877d109620dc50a8513141e258c1318a1112be09f413f82e103f60a8c00283210632157c2c9841d084e10d4226891083f71d0c065877f0c0e28341e8877d109620dc343895f05c209fc5078a150a2605342a881fa8c93284c3248a1301260f44148864a8c931544401835b09fd109e0b18161084d07ee0f38535133a231c437887903f6176c3248a6710fa1dd40b18427867a1c1a0a6c77d0efe032c00185f1141a01041e888530056012c4258687106e18f4508888b05f60a4c246869512be0c5c13f88c7029a28343ef820114262a1c432826508f10c5618c8a81062905364cc8003029a244428d899c884b0a8c2138425135105d60ba81770e92216a3efca0d079a1532346ca11002e00543ef8a768b2f042c2cb42078d1a2bd441988d11669080e101820701dd22861648a1090930b24508483b8e6223c241cc52f1655209e35082391451208e4ca8abd1b591fbe5d085f50d151fb657a863b06211ea6570863b0d21101620282a5104d1e9e50a849713c110762e7841c866b284c4e386728663230c456424b8496283a195c32b066a1542195c32b0661193634d88c88b2f0d84084812084d328443268597057108f6134823d013e08aa397c85713f50dae28981e506d51c8663982390e3731ec3c3431186222bd441988d105151c261278c2d10662d0c609828a8de71a4c5738647182517be36585ee8c571a3c34d86d1119218aa166c24f05991b9e6b089f28dbf358451346c59ac21b9a35fc7a90dbd1aee3d48d4a8a0f141c36f43db87b631aa352c3db18d9002e1ed800a818b0314635469b818a31b2347c0c5001517262e4868e8d23172434846938b9231a2346ca3f0d191a2651f86c486230c4434642d1802a0b42238c7ed142110ae4f4847087e710ac1f9430d85920c3208bc181022d02f601080bc8ad31e5c2b440cd87d22772045c0cd011504563e185db022a198a33fc8e70d25056e0f0815a8c87230c41788a88c6721f43f7851e8c5f34a40e645ef8da217ba315cb01144917be5a08a248bd731cc11c86d6849f0c4436241cd993a12e4315800b0bd617bc3688c6b18be1eec3978b8d147e093c0e6462b818a0d743628c13147e2e343de85f10f3a1e122fecc73047225222f7cc73001608e436b45eb801631b436845d789f226122d8c7bb0e5d159612f8798869317142b2408b8692022a2d3c7b914b115fe1648b1c8af326644ba4571918e1fca1fac8c711420f4416983b887df024c27f856c84e309c41f783f48adb07a447e45658c661aea29ac3bd09be0ee2288c4dd09c60eda286ca09164d120e16984828983078c15c40b7816e151223dc5b114ad11d627f87e9142511b614983c28837283c1488485083511a602380450c8111662ec88c310dd10862c787bd0f5d10064f58a0c872f30dc61c8a830e422b221c3c25904ea168a1b5c4ff068b14bc20184f486832a7469e86a4865b024c476430d87a217a2081c1031425033e06789b285d7285415289f085ab05dc0b78175124a263a118c8c306d508965068087040106be4c385e283230b4c297847a822f104420041138bf6264207ec7470bc9021606587808087283c4b78386807f00fc50a8a1105922a24292852b07d2079428989fd0226021450882c907d2144c0f289fd02262a2426482d50636043c02a811708ea064423482a100860ae2042c68301fa102c50882c907d2144c0f289fd0226148c02a81170e46089404284210fd903f618d832506420cc4114842708420c4a021c1ff0bd500fe5088637013200fc5c58a3f0d8a031463688c918e61e5c52889a700161b4421681c91a7a363c02181e5154a1e7450a82c9061e35e411885091a92357c07e8a1107d2144c0f289fd0592044c2918359193a2b340d784cd05aa0c6c02a8117032207aa0d7c1e5061e35e47388a2d1c861ffc35f40fd8926102c20481af01f90b562898a1103ca0c9419183210ae609bc23a42318f52327456641df8806257a0e4cd3d142218dc3714043839236e4021803f171628fc36280c50016026463686d1119231cc3cb8a51134e10b4552879d01fb284c50a881b1186382428981e513fa22c46bc8e71142234f41f488a91a520b8431b85070dc6142408981df06a60d4464e8acd01fa390c20184970939077e5098a151036144c4588d790ee223343d38a1503ca128c7218e090a2608e46098c5f18e639c41758c250e321a2429a86910d36327407e41139422044c04f8aca8393010c5098d79007e2e2c51f86c5018a002c04c8c6d0da22324639879714a2269c21681e50f3a39c42978c9d1c862b343d486df0a1228542898e0901fb387c50a8c131b1e18c43758d3d0ffe35242918d831092365c4f98dad1b3636c42f68459153224d42178e290d5e1c24587870d0afe0fe436086bd1c762b2457f87e7131a2ba2021cdb90f2e097c1a3804307620e8c1d9808b142a079427f856f017a) (ReplayFast.packedGroup 6 0x34c46a285cb0e5919a636186bd14911476356851c8b532bfc32482510d5500b65088e3110ba2b2420a851700590ca633483290b5121ae5378478852f266c43589a4850b0a5c1428526965b1c8c27d476193362c4c38186c307f21a4c35e8e090ec12c8e4c385e4934b1ac44d24b0b96661bba19fcc251669096612c833e9607304c24c8c5f0d411eb646187ac95eb0b744154af18be22b02575cb8b17421fbc3d447dd941a17c43ce87dc95d3217c2e44315864e0c52566c01b003a014252cc7bb14b119f6508867d0579206640c8a10958b317c60885c9158900fe01f84ac95970b24029838c958b08e45144ac18f3a25fa47cc8f90d0915063ce85fb0a8227622a9c9930aa602e45914abd818a1a3a45ac10f11692ae61f183b8956b0aa41ab4aa597162a945064aa39062230c34280fd0e9206da3f7cb8b0fde28324c4caa3057d1f264cd87611c22269c71287c90d6a27cc4c44ab18be21ef401f87848b6f0ccc2db4aa5974217d4219479b84721e1a300c5fb0f3516ee2dd8600912738dc6d18da50716224c55647098f92269a2d7c23918e6317c5c58a0d129229543ed86910e1206b42d74a9d98be0e5c570823914a922b670988ac905338243db46a191e21a8441485c8953725bc4b14a998e06387a0b6ce1f02d92a3e35986b4829b1a240a64a8d8d4a23224eac9d500112a2e52d89359c8624d20b6c70302d90d3652d8e3b0d7a1bb44cd89ab1c22114c712834c950b172451448f390a60e14479463b8c76081a541ce430d79287e71d85de8d93238436449a78bbe269a3e4cac9143e1f22540ce090fe1269e36089a694f7206c51183f713a219b2396cd8f0afa1f444de845d1b061cb2367c40d0d9d1cb67048d8f1c3e365c37789bd14b61c0c3b0872c90471abc21747619c3e285471d8e3d1c6238cc3fc8e25089e208a3afc75f0ec221ba31dc63b1661292634983f88e5b1b0c39649a78d260e624c0cd970c922b5a101c3110c76080a3dbc6eb0fa226ac3db49358d8638ec396c3990d7a1a4a37fce110e5910be6d6842e894f129c55846b58d6a38e2229c4530dfd22b62298e2a910b24d437f472d926a38aa377cd9d1b651b5e6cd86ee8da3366c6d946cb8d961b5a347c68f0da1002e00586d08e1b1b2c36846c39ce21c32360ce710d851a4e73886c08bab146454241e183c22212168c01705a10cae4568a1281ff03fc19541b190622a3a0b7c16f02e206c2202c4051429172624c85c8822f07a408b457d934e284224cc2070d250b3616488c70779080e1668af483731e543cc41a78afa2922019cb210066032c557417b8f862602019c1b907a2011450a8a1103c600cc39d8202806712640dc8a1107a201140f18a1514f62a042ea87e9138e15943cc80f111de1e54396801302f6102c46b89330066069a396c72d08852a060dc8a11008a0f44162872d088529ee47088e30ba929de02588a105f5295e28486ec8e9b24bc15e449983722854590849885d7285420482ea83e3176432d41b98372238447185d4837307c43a689c7141e27b44b7869f0f2a1b3c0dc8b27146a1fa4484474d942607c41a38a15141e27b43ca8b270e761ce43a6859b0372295a3a6c96f0d3e1b3c0dc8a3504fa1d3448441f18a5e07c450a84028887078c53941f183e20dc450842498fd6253448341f194260d1c1b58a1483df092422187d480d701641358a1500d605840f8406b9266285453981610a2612940bd81ef00d529ce50a872305d60ae252bca13141e2a2c0f2840d09fe11f2528c607101911261e48b0a8117022c27f8afc84931f5422482488bd7002c2f54a3f9c6238cc3fc844f0485289e07d86e7144524a62cd892894170a4c51c465582921c7a0d3c655034d0c2e0128023061527ce00d801d06151ede4de8e710f6d080e396820315f927be53082428933284c1a38a0d07ba05040498b11141a1de410041918932100c0c84849825204f20e1c6fb12c506460bf819080d701ac0e142618b360982395c8490e551a8635088f093d70d046c147ed985a1fb247ecc7311f907ae201852f03d527766bd82528dbf172c36f49b38ef22cea4d4c3e90afd269e2c389388713368c1c48da4884f34c42134995838e06fc2cc48fd95ce23f24c8cae70d411c6e633871a93132b1435944278d76109a4c0c7bb00d5154e00d855292bb098c24b895c92e72834022848515362bac17d494b82922c0a30bc70f0c2d2526639823915e1208e4118e10927318dc12944818472120247ecc7b11e308e451448d998be209a285c50f0a162882468c607155d22b604988d890f31f0c3dc822a90b7008c010801b04be1e543ce80631419212e1d68db880ef01dc505483794d60c3a17bc73b05ed0f5e1eb83c90aad177669985dc8fbf26743cc443985a60f443ef4435942a10d454684389067142c27c83448fbf14bc395477f9186181c3dd89ee8e131a44570885f0a6508be55a822e8b0717c42c141a1941e05fc24281a08dcf38c44a58e32832312140c846498c6e2842185c30b1421157e3b9851083f7132c26885e6829b081c5a18c12817317c405c41378c8e0a2c5704091846a024209acc250e1102e63a18a0d07a205343be877f0196079c4258001106e07ec2468a150abe192412d80450fbe080407888ef012a1fa44dc8a110ce6144c164876310fa0bec30e82950646))))) (q (q (q (ReplayFast.packedGroup 6 0x296c44284d388fa110452444bb94b6110434943f39b2e1bbc4de8a5b15320fb41cc86930882125455686ad0fe10fae1f983491a660faa194c585065112de344863b0299126609a824f0fd90bb671e82ec892b38f4541448f9c7a177a23ece3b0d81112e71d82ec888338ec54144379c263892219ce110d6d109669986ba87ff390c56f43ed9c861b0a1cdce430b710e3637086d687131b1436b43818a121b5a1a5c6e10dd50d0637086ec867f1b14376432f893229d2184cae714e90bce1a08d8485e3172c6c242ef94ba283215bc6a91421030606086a085570f44395425587120e0211ecaeb1549084620186ce830f1ea4219410f918a2752060c2030de501662f9897f0bc6188439f8642807f00fc50a8059068e0daa02cca0d00b2284401f810f030e03045088a0d00b2084401f810f030e0d2c50a81e50a2627f427f809108c60b2422483fa81830304507421180b2169c506418787d21bda0bac9830881043e5088059007e2834087834b13ce032c4d4410f80b2134c26e8a1109c214bc50685a710b2132c01f8a150a4a14ac1648553141e0244495844907f503064aa81750a81016601f834700b1022e36a8aec80b300fc50a805909fe0794184405980b22c84506405983ca016450a851313fa284401f84ff141a0d1c292852b0792148c1f482c91286022c4be840d084a015443c874b1256283a02cca0d007e285450881e509fe0d1c29785250a560f241f482c912fa2b042bb8a0f00ae0c6c02c8a1514220b241f4803f09fe28340f28347079225f42bb8ac1141e015c2918af91586098c4fd82a3165d0166087857e80af015c49581490421014e27f81e508fa0dac367403f9422061c1f482c900a600fc02c87310f7228343cb878b1486284c5508a130b86030450989c714a5061e02c803f0e621e3450641339c761c2204dce1f1c26389471e84e5134d0166506803f030e283401f80590be22b0202cc09b1b7201645088a0d142600fc16483e90b4e327402986310c6e34f46bc8a15171634a40998e4308062adc0c18a2f030210dc45a838c830f283c2f88ac082671a2462f80c5029a1cd45808a3704a630946098b351b1e17bc37185090dd6319c70f86ab11b20e5c414409b941a284c01f8ad10e7e105c4964059941a284c01f8ad10e7e105c0298a11142a1a340a0892d1595014e01f8a0d0b62283401f8a13082e2844568873f0a5e0fa4164809b141a00fc568873f026636e4509852f1c86284416483e9047a2e2c62f86311b1e18dc6bc80531c1201640528c1280b334f464e8689157a34a425c86e30a121bac4d580c51c3e28541038c670e6a2c0451b82530fa226f43b08a5b1b2e1c0c6c186690ffe38ec7188397082a209c4fc833e80a728340528a13007e08f450a8a0d15a21cfc0f2824702662a24295852500a6304c5c58c25166a284c3188d8f1af234f4508863718be1a240628c9d040e17bc37185090dd61cd45808c67141a00fc568873f026636e42978e43047a387c02c82531a5228da02cc7d1137a117470480588137283c2d5896f030e2b043ce89b70bf2032c24a84790b362c7c23584b70fd209fc2ae891f0a3e2cac1a6832f0c1e270415b84bb0c820aac480853880b332743b08a5b1b2e1c0c6c186691c760e5c46c87fe80a7284416483e900b21dac346805306360ae43a7885701360bc417782550caa0142099ca130a5e1ee420b88b1103617ec4ec8785036e0f5c56187a3117a23044bc894f1386123c2ae8817123e274431287e90266162c532894505e50d364c48a12868b147415d423d903e237c4dc8920807f00fc508416d941e284c4b789c7073500fe506803f014a283a035c7e9066900fe01f805300d500fe01f8b21141900fe1a68a15184a2e2c0a68a8d18be319c3908c7318f608e464e8a291af217ac21686bf0a1205b47048a130c62387c69e8523047a15f472186ed068a00fc50643459b72363c39687b7108e0e5c564834512910f7e5768a2f09450d1659a87dd182505b664e8a150a2607944fe82c9069a284c3188d791716283469e857d0dda08f4721855318262cd41a285fb1b72363c0b643459716285428981e513fa0d3411e855318262cd47218c9d05920d145068a1311622a8a1a2cdb91b1e05b6509881f141a26e44668c5f0c6235e470f87ff1b060e544de845d1b2e266c589816d0d661abc58789490fb61f9c38c8ad314ca16fc4e7832107be282a11ec5230a2607944fe83cf0592100c24b8aed07da2064517823d01360d1455984f90d790d361a6805300d50d36506834d15610f5e3d887930f090d3646f8a131372285440f84df09c2144c50682c907d20d343cb85c30e76279c3c4897d0f860f5c1ff87e916310d361a68a0d142617ec4588aa2869b36e46bc8b8b029a30945468c9d16021a2431581c90a1231cc62f823918ce31ec51489df141a363c3de85f1142618c43e889bd1c122854291852507d214ac2978e43099613842898d791c3e1e143ff825f1b06365c1a68e311c66169457f844b047a01d403786608aa7237c2a98a0c90f328343ce8993110d1c4e43c87128aa71e742a9888688cf215c18d439b9426170c1cd8a7108cd0f1616483c51571277e69e857c910f0b244b788870a462062397c9df0ce51af6152872e865316341944203840605320d0c1a105791ab61c5899a8d57) (q (ReplayFast.packedGroup 6 0x1b720edc8c514450246507896f140d015e0168c731716283401f85f51742080c62f87b30d121a6c46482390f0e327451480a518260ff450785af084a1a3c21686bf0122382470f8a111a7a18dc56d86df00ae36e40ed80571b72284431b802d18e62e2c506803f0bea2e841018c5f0f661a2434d88c904721e1c64e8a29014a304c1fe8a0f0b5e109469e8adb0dbe0b24347842d0d7e17c43de8a15012238243068e1f02ca139425d8d7b0c620d044d586f907da0fe4349844114b626f46c787d083b7284c6bc863115ae295c1ca89ab137a15044cd8d8f1b2d015e5088637005a31cc5c58a0d007e17d45d0820318be1ecc344869b119208e43c381db193a28a40528c1307fa283c2d784251a7a2b6c36f868f085a1afc2f887bd0f0a097c0488e090a5614943068e1f11860ecc1d187ad10ba0a5c50882c903ca00fc50a8a0d02ca13fc163840b00ae112418d8b2f0b2601342d684b0852f284c6bc863115ae2c3c52b83950d6217b42fb84de83b707940488a150a26076c50986311af23824506803f0be21ef43068c5f0472327414b802d18e62e2c506803f0bea2e841018c5f0f661a2434d88c904721e1c347842d039207940488a150a26076c50986311af234f464e8a290afa295c50886371c1217c43de860d1c3e22c440d87cd1b1e0cc214bcdb91b1e00b46398b8b141a00fc2fa8ba104061ecc344869b11921e1c347842d039234f4514857d14ae26ac50886371c3e28543e8816f137a295452d8aa50e06161449a4091807e285450688df021e0244292852b099614dc3de85f1141e18f42f287850af20f5c4d1825f0f460ba450983c9100a1fa450b84210c3618843384091941a00fc3de85f117161a242fa8ba104061a6c01688c90d1e31cc62f87b304721e1c2168e1f142234f40e48637012236e464e85370f0a28a45078c1304be161c1fe85af161e2b6c17886df0ade36e431b81e51c3e283427f86f7017a382428b8d8f052d15be5098d790c621ac419f83950bee266c22e8b130e0610dc3598d8f0d5d0f2643f887b129e2b72174ca1103ca0f242b78b07089228e4597829314be12342448367146626141f182e900560c6a14bcaad052d162e507896f0a71024650888df0c7a283401f87bd0be218340f28a150a26024446f896f0c02255437a88f68123283c2d384ff0c6a024455184ad11f2097c310846112ba15bc3d78a5f0b15169e41888c30be2284c458897713722994408880f0cfe12d42dd892c8b17164c33e45538e0612542a944bb8dbe2b5c25d8b0b00b1161650882c9141a2174564851715990e266bd8ad6852f1b7c1788b0b137a296c22083891b2e26ac37c839b07320ffc71b82970fe10cc63188d29084e34f43e887fd0bda2b5c198434f83ca144c25f834f165915fe2a8819914d9154e1ff839b07f110de21b849507360e641ff8e090d6900b60168a59141914e6507833d143a0afa1dfc39b07fe0e621a2c59b068900b650687bb005a079c4ba402d941a00b42f88ac0805b284401683bf142a0f7c507448f9c6e123a25dcd8f07110efe50a802d077e079418743bf941a17c41df43d393221e6a1a2c98706890efe5068ac1141a17c425d41ad835606b428b834d07a60efa25dca0d007e28440168a130976363c6dc87c50c1a2e2c34485f51742080c34d8c13065e0ff469e86311af218dc3478e1f193a16c45808b03085a07242be81fd0fa205bc4de845d0a721be41f683990d2611047048a5a8a730b24506803f0bea2e8450a8b8b072e217456482830a2e2b3461244bb941a147450943319b2e1be42fb8a8a82df109412987d1137a117456d8ad71b2e266c589870307da14e41cc402d805a14ba02cc9ab137a137a016cd8f193a2e2c3448a0d007e17d45d082030d362c9462f8735160217bc2f88ac118260ff458186bf141e154c27f8a110c6e387c16483470a4a14ac2bf8d7b03ca01ec69e85770afa015c1c0802d184a01646dc8e091a5211244d587fd03ba2b5c1a48b0b161e26f44d2854080b317c40b7813d0e660162016cc9d17161a24506803f0bea2e84101869b164a317c39a8b010bde17c45608c1307fa2c0c35f857f1af6363c69e857d0702154c50881e509fe14942958a0f0aee015c3dd860d0592176431b8e1f142a12941988db90b0a00b47048d2913561ff425d45858aa6059450a44bb8df22b5c25d433187460cc418b457f9b1e32745c58689141a00fc2fa8ba104061a6c5928c5f0e6a2c042f785f11582304c1fe8b030d7e284431b8e1f0c6214746dc8d3d0b0e0d2c2bf8c251c1234a44d587fd0dbe1f444de854114b6266c3818d9707da0bc41fc8b0f0d260a0c1cb84408aff283401f87bb0be2183450886370c62363c64e8b8b0d1217d45d082030d362c9462f8735160217bc5608c1307fa2c0c35f8d3d0b0e0d2c28e8db90592387c50a84a50afe00b47048d2913561ff437c86df0a1115fe2a98165142912ee1f68b0b0975157652d84408aa714bc6bc8a13142218dc5c58689141a00fc2fa8ba104061a6c70f8d8f0c62327459285f118be2b0439a85ef18262c0469e83fd03922c0c0fe857d0fa214746dc89bd08be15044cd8d9715ae34a43fe454196261c0c1f683f90a731a4c54084948a3b105c496817102f206ba284c7d107da12ee4de84bb07f1030662f80c089cb38c4209802c89bf) (ReplayFast.packedGroup 6 0x12c64328501150e13c217bca150a26256417b42278bb6176428982268937186431184d70aea278a23ec79d0d3a1c2c51586e908da18b4313855681fb365c0ba80fc87cb144c4fe436186c20f942cb444585ca0142211c23918e6317c12780c50bfa108a21cc25f12f505f6246802d12aa25940be8a0e806700cc19a40b38166151221bc48d086325bc4b280ac885f34a431b81cd0dc510a61888c250c8e10da211c3110e350f4e62f824f018a04d439a8c25141e3044323828b07a5107e507825b091a259438f441b84be00ba1cbc2070f6619ac62f839716690f2607888ef0c890ee60618a04863f0c7c0a64399811a046c07943978066309218fc4451719063e609841f141d02b650782fb08c60524056818f042502de025831e816302c405b436f94260f341954335941a17c4557408994b6022217bc55114cd092e56d824a84c334f42be424b8c6e1b7a0dcc5290936258209bcc25026d022623e87f104c101ae5908a150a260224544835106a628445c6824b01160bdc55781b911a22844164808915120f4406583b9068e284c271806a837334f41a38a130b7a2e843188d791b1e18bc50886370dc607f4557860311a236e46948e09072e304c0dc833514690cbe16483d112120a6c4878293111612c2186ca931211092e04483471426283c2de8aaf0372180c1258a3485ef02245448a1111a22d3a07ec42f01f90986247830c82eb17dc6c78d96812f05d41fb4089955e17c45c68033184a0dbc6098b3504c2011404b82f7029a032c1cc88d107a236e4044862f1a523274704863d142218dc5348ba11b1e34f419786310dc62c0451b834b072e15346bc4397935632740198c2505ee053459a832f160228dc70f8a1504a61f444de81ad14b6266c54c8d9707da2b5c1fc87fd0d260e5c220436f8c0617fc04481b9146a0cd64e3892884c3180c2ff8089141e06e451a824b941e271c4f6896f04c2092a04bc0cb142a144c1cc88d107a2022431e83bd0abe01ae08780cb0f7a1cec3c487b5141e01142f8825f11de025c2b4881f0d0e24643c78429137e180c2ff83c9142201ac507804515c60dbc4458a39007a0af418380aa80d71cbc19a806b091a1a5414989e90e2a222c51c869902c60c1c2ea890e872b295c1ca89ab137a1be452d83ed08820c321cccaaf11a20b4c1e880cb076e14ba186c69307f10b6e297830c84ab216415e408994260f740448045155e2c84065854c81ef04ac57f4089941e00cc044896f04961c4434f8795039e2aac694862f193a30944688a11059229a45d08297026a3044145864706122c0428387b51b72284c6bd81b9155e20ec39b8739019627a430183df0f82238458f852b0a4a363c54d827d1a7a14ec4c18971138a0952044ca11142a284c16d82cb11a2022421c852f086102263de85050732108c507804511f6121449d8a0f008a1ef41ee8799160a159404488ef01ee1b5420d431f80560c7a299cadb0c6e2b5a284c58d0c1a14243d745178c0e0912284c67b01e11396173846314720bec149848d04c9137e23c867707ed134e46185f312ed12f623c89c883b719240ed44bb808e194225bca1502b224341a180b5033912c630881cf05ca2a5423d4499943611ee50a87f70f4e114e0ac87ce826f283c60881368897238c595441f94522ba420f8a2887bf31cc1ef88f0883f09e420f85c8809f04740208327009d11263e2895110d504ce564813280b335e4213843f0702016221fcd79084e1ff46bc89810da110de145827884ab38240fe89ab146e1ff470f8e09084e1f4412a89bd13e6296c5648a9909a509561c08e1f142a076c02b8ad7035a16946cb825513350cbe184832f14c210da1cbc397147e2082084c109167910de3ed8242883f251c29943df826a30945078c110c8e0a2c33543d78c620e520c3c68b030d0efe54287fc830f2e8457089ef030d0e6639d89228713261c2db82ba80170bdc005433f8d4a002a17bc4b70d490a5e24c86a484f3264447841db8fa22c2c3188388835b26f407e419190fe22ea035c06b142505b6509887d0b8d03f622e854081231fc43578a8f0aa5015e36f838d097626ac6bd86f90c621422021c5dd13d500fe318833e805b015c2978057142a100c289863500ae14bc5c58689141a00fc2fa8ba104061a6c01688c9193a2c043158a1500ae100c5098a1106e2072469e851301fa0794278850109260d5461287ef0f7a18dc2f88d7918e6387c1ef8a0f182216ac6c78647052e18c446681fd11fa17340218d290afa2b6c58789eb18be10fc3e886b10472012425e842f1c12117452d84530135010e5078a130f4a1a7c04888dd02da010c2e78667095222e445b861304f21c442e081db09ad03f607e8a0f0a6e283207eca13103e015c2978d79142a100c0168b8b0d12283401f85f51742080c34d88c918e61a3c70f819105a630943f780fd05ee283207ecc5f142208e43d98187137218dc29b8ab70f0e2cdc64e8c13145e1ef42f8842d0d7e16bc4ba80fd084a38243a482530c622334306892d14ae36e40d689ab0e3221741f586f915ae34a41ca841f137a1ac452d899b0fe238dc50f844b073211ec69e85b2868334f456d42e990821fc421b84950d66224c1df405780ae28343de85f10f2e1e1214bca11059200fc50a8a0d1c6238cc3fc885d1592253451d8517064e))) (q (ReplayFast.packedGroup 6 0x222c6088aff093210a437c85a3084e1a743e88339137a0d2452d80431b2e266c3f88e37091e0bb440083f91a7a31cc25340b7805a0f4450885370f7a100c4b782dd1372207c24b8513122e099424c8003064e010423c82a7016e246c2e78889133a1f7c58288688163239c05840b78a26235c21e82a9054a149c3bc841b0fbd02c60a288e513d1014605880b7080614bc28984f50072283c508802d1122284c00c89b9103e25bc16e8607092e1a14256814500a226743a483d10bd22aa43f9811d0b1e16345a2883d08ea1a744308916823b1ef42d082f702c6047443340b78072283c508802d1122284c40f852f12de0b7430384970a6e1a140a2893d133a01041e8800313722aa44458293054e099446780ed08f20e9444680b6816300e45078a11005a2244509881f12de0b743038393075a14dc0a2893d0162000c445802f05260a9a058c02d11a200e45078a1105ba1344256885b073e125c289840302a211c405887f682a3284416e849702b211c20a2c9a10bc9050e016800d0026031c241411d8d9a104a08bc9ff162103fe6088397171a16ac29c40f18eb21d6c43740bf823a244a054c7fd04b102765098d790c62208a047ca15092e100c50181450ab613142a240518e8e179201cca11011e140401688d100a20fbc509846d0822051c0c0868503ce096c01c81a9013a00b4468808f09fa01441f78a13022e0b1405f868503ae181c01c81a9153e086410a81a301fe1ae40db409d8426050c52787e110a9023e0288411005a23441f78117028e1a140f3825b0ada25ac2a280a9011e0884341408f812a284c01c81a9005a1f841c840518d0a079c297802d01e2031c06483ad0ac20274342802d01e203240f38151005a11b404780bf0d0a03c406380c9149a0eb43bc85d900a2000429785611482079c3de86070bb6131c4d084b50842163c1e18b470ab2034c2a882290e26058c13189530382278454a891082a307ac50a409d813a2852078c68503ce023c05f8a9f005a234412d852f0f7a181c01c81a907862d1c24283d1008a057428482930ab20bec5978323064a284c0bf850109f22724078847905ce0af409481250cba28842c983e7032205420bfc55104b60b7c031408f805a0714047817f0a02060c0d8802d11a2096c0f281e1005a0b8c50841e188fe2a9c0f08682838b284c3928a10836300b406180bf0bb603640d8840f08221f6450841b1811e05fc280852f09e5060e0bf802d0a02023c29780c3017e176c0c18a2f01b21584279417f805a096c29780c300722d1c24283d1008a03c42398a1105c60b6c0368a2f043d043e02283d1113621543a840f1805a0f0c022817f01e1023e0d884d909a2139c1c9802d11a2096c0618b47008a2814087808f0ab228420d8c02d0a5e06a421885e9142100e60168039018620d40d4852f1036284c54b8812807300e445285e480731ef4452889d106a06a401681e7106223440d882c50072206c50941b1905e00b405f81f31062079c3de88a3114a227441a81730582163c21587850cba011c31181b10a5e0f3427f8767139906c640d8a128073096c29784ff0f5600e40e2840f0cba273436a877906c905fe19d80f8817f181c0d88a2f017e14bc39e81e702fe02fc0d886070e7a1cfc3dc8785145e0604016825b0a5e06a412281b1145e00b416d8a10848b126c11888c30b1e20bc591824508b20004173827f0daa1de445480d9010e1b1c4168972843f252c08b41b18a5e28445768a14821f00b441887430f720f4402288df12422a1c3a88780817f043c29781b1005a06a446187bd0c0e02fc32c8593032211fc2038a14836306c42018a148363145434241918306032440440bf9422043c0d4802d05c611dc06181e504b614bc1e18b47090a0f44022806d017e0bec502814308c502fe016825b01860f440228a05052614642978635142607940d88a2f09b626e405f86d5142a034c1f284730ace23cc1688854821f043c41a835306a20e7c01681a91422230c43782a90322164c1898497142906462d087d9080e2852087c1e50a5e101430387bd1186201c32f859f08ca230c028883110de21d414382b1043e0afc3428999096a09ec50a836b095a043c11d8a1304ee0642232c4a3142900e60f2825b0a5e0f343d584ff007207142b0443187a200b2202c02d05b628420d4c2dd1421068607c866f01dd00e6064803904b6024c3bb876e82ff272c469405180a20792041c25b02fe020c0a4891c81072d1c0d04051805a28440f18a15080e01440418a11142a0584203802d03c60ae4202851280a328540288b47005901460d48a1100a20e3c2ac40519422007416e8050835300b415e81490351020e063808308fd086e00d80210046018a0e2c08706a6031c06c820f043613ba0d4c045168e01ac12d848502fe06a40e28ad9109d077e20681de883f0b2c445432b92de107a081ca1308ca040a0a7ca130a06083c0a78376820b041419542cf87a20ae4167803b0c391056461858d0bb21992209c6fd0e0e254c4eb833c80eb0ddc01780751165061e5d08186847f228411f4315891a10c20f8c4bd0b1a12cc0f8867b10a501365088e3115fe104c20a804d062914ee1aa881b077514a61e88505961224fa12cc64915ad063e6128c13051604d462f8239031d08ee12c826512ae14f4126823b120d) (q (ReplayFast.packedGroup 6 0x1ec1e880d101961792068c05f00a2237c4d8895505c225bc3f285350a22231c2a385e10552107448d8917121e1fa434b8530816f30943238a151c3e02da05aca11016a017c46f80791362276c016804b010e024c03d823918e6317c64e8b391742093c06285fd160202f46c786310d96017c64e8a2500a200b459c8ba11c3e28546bc8e091b7204d43de87b312ea28a45c686bf13be07f43e889ab137a296c0c140bd82b6110a05ac05f114200b41e8855f1429012e45080bd141e0f3c05a804b03ca029c01683d101a2132c295820f033228e2068c02d00be0f441db80cb0bc902f602f8051005a0f444aa82e1017a157c50a40bd805a017c50888df016a012c03c89b1014e0f4405e814b0e2e0eec06585e4817b017c02887df12aa0b8450888df12de1f940f28519005a243c445819110b602f426583b6816b012c03c805111be26c40f28519014e00b41e884e309a2082c107814b046a02d40f280a7041e08d4105802d07a2228458d8a10816b283c4b789550fca243c50882e111160642025c8df03ca029c01683d1052602d44ff84d106a6082c0a588031212283c24689650ada228417d8779059e03e4025817e816b01e446f89b10a3202d4016805f07a2132c45083b70196179205ec0cb0bc902d614981e511be029c02f802d07a2082c107814b10062424507848d12ca0f3c2b688a10c3a15fc29584f501b629fa03dc8df03ca029c01683d1142613fc1a3809306ee0dbc05a8367141e123403d407980f20b245084079805a207c509809300be0d541e884ff06ee029c4cb899f06de02d45078045022e0fbc3bc80f900f2043414883b709c208340a7836711da02ec36d848d11e902d64b781e506cd029e028825f0f3202e43de878480ff1e644cc87490e8e0144401896f12aa09f44e9864080c7173c440888880bf017c031869700fe27643a4868480ff01444aa80638d0a017c1118051005a052c46f874913b2018c195895e80c72844028802d00be088c3a489d907a2283c02288d104b6052c03188df12be2b0c246819f11fe240c3b18a1504c60674289807f0552037c1528a45052a0b0414c829d08ae062c0c4815f081610ec09f80b508a2059c0b4816b0bad01fe028805f04461d244ec802d11be257c2468a1107a2079c4508a150a2600b4507804511a2096c02f814b033a213c17d893711aa133c25b405f80a201fc450805e80ff283c47c895480bf014402f848d11be23e44af405f80c6284c4dc88df005a011405e82f90526242c40188d104b6079405381470e3a01fc427819d00be286c50888d6814f018c50989b9017a00b402282fb11a20be40538a11023a133c26382931006096c06187790002034c0688063142602f401680a70196023447c868509a612d44b381290841034623184b6814f28440318a131372014446f802d008a02f417c82931212200c17d861d11a2096c0f2881f064e04742a884c709a2132c27e84f901a2284c4dc802d1022203c25a80a7116217ec2ab86290f05029e022825b11de03bc2318855040a225c0ce8781014e236a068c10f07820f9c463885712ee214c1e480d102f9064650a8a1b0fee114c21e40bd87a200b205bca110c6e34f46948c5f049e03142fe8b01146e094c11c8c7306221ecc51487fd15ae0f5c4de8a5b005a10bc01f89ab051602f43f885531c6e02dc35a41839742284431b8d3d1a5200b461281350f6628a43fe8ad71b2e266c3f885531c6e1ad43fc8a3f0d66061c22340bd942218dc69e8d29047228a43fe8ad718be252458786311089024612780c5142234f421786371a5204d439a8b01146e094c3d98a290ffa00fc56b89ab07ae26f409b8a55161e296c358899b012102b66c78631159d018e0288063141e23e44aa406391a202b446f89b9005a08241ee81e504b613fc05e8183012606440318a1103460a4c51982c90629068e01683dd0592222a0c8c8d1005a08240f2825b09fe02f41488a11005a0f741648b1a83072344016809309fe079447640cf91da1b92056c0ad142101ee04984ff04b623b42b68105019e01ec02282bd0ef229dc07c40ad83ca234402888f912aa283c016825b068e024c27f88df12be12344b283dd00f60b2405641819032006c00f859c82a322144568433088238dc1cd83ff07f104160828376828b16a4357405180a2285203ac8ed00e904760f28327064205fa041c083141d02de51f85b281631ee43c0405183ca144c201852f02a202c45078407142200b4297805105ba04742f383e70162283c05b84970a26100c0a283d102862acc242804509060004152825d05f6032c41987bd14c61e9c501846302221e040468967096a188c21041518c6a284a0a2c2dd092e0034008849c823b02c45078a110a5e0b7424b840313fe0d4c24e40b7942214bc5a7802c8163284416e80b1016e2844297802d00a22d3a05bcba10a6e1ef44b789b900a200b405b82e507a208d4046815d023a097c42d886d09f213440fd8909053614b41f1829308da0cf41b48651024a29f208ec02d00d60f440288a110a26100c29784f707760804268835b065d02de05880b7112235e205bce091b72284416e802d0c62363c69481cd193a00643de831f184a1a940358c5f0e6a2c0428381fd135608e41e886371c3e14dc5c68647080625bc4dc881f0a2602dc149846d0fd6) (ReplayFast.packedGroup 6 0x56c3038a4b17420a2c1848b01067e10b441d8c5f04f21afc0fe85f10196019c1e38db90f720de431f8d3d176e15f43e889bd08be03da0b3c16710fa0a1c319882515f61b6428082c510ca16d20b3cd8f01ba18c41a38d79193a00e450780190c8e30441ae8b430d36309416983d10c0e292c5d0828b06122c0419f842d1076317c13c86bf03fa17c45c680cb00ce0f1c6dc863706720a0c21282530fa226f422f80f7971a2e8461288211c3e2854141815d1c12296c38181651c6238cc3b48927089e095c479812501ed059604480ad1a7a14ca0adc7b90f01054670480ad011103765098346807300e406e83530116285201cc03906a2050c16984850daa20ac50a406b80d60cd20a6c0070d2503f600380fc8113001c044413f800e0e5202cc00700b104ce0038132823b001c0d64117800e05ba029c00700a5026e003809a822b001c1f6410f800e0d3a07fc0070661039e00383f281c7001c3e440db800e07aa06bc007106d03560038afc81a3001c27d40a3800e028a05cc007061d02de0038246816b001c0b240af800e28b2053c0071285025600384be8123001c25f4085800e124a03fc00709b501f6003868280f7001c2784079800e13a2031c00709d5017e00384ec80a3001c251404b84be23ca01fc6890c9a17f40a680c50066317a004c14d171a02642564007809626844cc89a3005a0f4450882c9000e024c509800900060104445832705260bec432848d04ca11e2004c05f00a200b41e8804b14220b2400380870126284c046899d13421cec4d181e7001206ac0cb803f00f2283c4b787e50fe6018c1538479118e118c149852703f614d448a82a9019208fa03cc02d00962844003809300120254509802d00be0b244ce89990e76268c1e887f3139e231c14981fb023a28e201fc02d00be0b244ce89a309c613742b885e68013284431b8051005a001c0498d791a7a017c64e804b0e861cec62f8b391742093c06285fd160234a451b8253011a2bfc5098e09047231cc3658a2503920b241e88db91b1e18c41c087d1135626f44428009118e14d407180d5171a2ed410187b314521ff456b8d9713361bfc220839b07f20ffc71b87f11c3d0026003802d00be284459c8ba10592012c1e8807900a200b40038093142618c46c7808d15fe35e4704805f14222ce45d082c90c6e012c3a1873b18be02e40f383d1193a36e40cd81a50672002414987e9162a12d42c4803f1472118c08e84c70eda2852004c02d0126284c4cc89a310aa219443f807b0336014405c899d12d225b400487bd0b1a137c32e407b934226644888051017226744d080090f7a16344b187850cba0acc157407980f600b400380931426023450882c9009626844cc89a307a20114272807d08f201e203ec02d000e024c509808d14220b24025899d1342266439d89a303ce0f440228a3909ca047415f8479098e133c2658285096101ee507896f00a200b40498a130c62363c6bc808d1c12284402f8743047231cc39d8c5f017226844d181e7193a36e45078955054e09f450a8e1f096a144c2af809103761db43a640798526219201fc1a51a7a093c06285fd160234a451b82530fa226f411c8c730d9628940e48381135600b45078c110e5203fc51487fd15ae365c4cd81510d661abc5878a550d2216ac5c64007805a017c50882c9009626844cc873b03ce029c1e88079000e082c427853f0426133c0fd8a13118e01ec149807d000615441468779086e00fc488407d933a268c01687f3059226844cc873b03ce029c1e883151222099415f82890a3501ee025805f0e76029c0f3802d000e28441e882130592082c0fd83e309fa0f9c500884f0466118c26784d100f201ec0168a11053e1de42bd813b11ad01ee4458550807f284450d88d6800f012c03c8e0900be1cec62f8743047231cc3658c9d00a200b45088b391742093c06285fd160228940e482c90c6e34f405c899d134226644d183d11b72052c6948a37000e011c022896501ce035c5078c1100fe1944484890f05362e345da89550ef609d4149827d158a1a443f28e1f0c9612d43fe8a5503761b7c01f8abb13560bcc1eb89bd14b62a6403d80af046a118c03182bf03a21eba03dc05f0e76079c0538051005a36e417e820f1af2132c358823705d1001e0258079005a017c50882c9133a266439d89a303ce029c1e8807b06460c9c19283210aa20bf41078a13098e133c27e84f903f6231c1f383070fe62884003807d12d225b43b1831505260494076880500120fda03ec04b03ce029c39d8051005a0bf4509814b018e032450887430e8e02e43a489a113322424487883d052608fc4af814700fa24c40dd8b3f045a08a40e8811480f726844cc82fb11d60bfa03cca11059226844cc873b03ce029c01683d100f6052c03c805f00a200b40228a0f12aa25940238a1105920f4429a88c7167202e44d089991006243c03f8651053609f413a877b0ad612d433a81bb0cb901e607c807911da01bc2318315061901ee02f873b03ce029c01683d104161c5c26883ba80f3017c26884cb0775012e016806b005a012c4dc8a87005a284c1a380a707a21ef44ba8085005e1a8a025c05111be382403c805f193a36e401689b113b601ec02580931af202d45078c1114222ce45d087df0f3a2e3405b80b5141e01e4016804b011a)))) (q (q (ReplayFast.packedGroup 6 0x48457c857300f903ae2388a1481c31ef43df88c301bf07dc19e40d9942a01544f282b906a20a8201ec5931426206c1908a0f007a041c13180450f7a0f4437e82fb02c61a54206834280a32844028849714290146011802501a201442388a1480a314bc0f2839f00a22852031c0d11422079403183210a5e2854151849700a20e7c18e406380c6098c561406381a228440f280d901c2037c07580630af5036606c8103071e0b0c1cf83a3064203942bd861d051a041c01d82b913c9040e50881e501b20e3c1cf83a306420c642c980e50602041c031861d008e01145798b1f141d03962308085142903665088321063903461648a1080bf28441e6805f06420b24571803b01a20f3427f8093052203941a3837c81a30c7450a83a3021d01ee50a851302be2562031c461142a0a8c4f0405f94220f3403180d114220f34468809309fe0b845718aef05ea046434a840d00be0d1c1be406384c601ec561405f812613fc0f2837f07060d7c031805f02ae055431c40d1879a024c27f8347020901ee22d846f15dd01d606182bd08e602341e8856a80cb030c1e8825f0f3a15ac2da82b508e5013e016804f0186079450a8085009e01945088c9d02c2144c3fb807501a235e470f80bd109600cc7048d8f0c62317c5d0824f018a17f463982390d962c0421681c903fa26ac69e8637141e30444b783110f6628a42be81170fa229544de8a5b00ce38cc0a5894d089e1a445c682c90b5614e41ce8444809f2854016803303ca284464e8d3d00ea144c03d84fd1c1203446bc816104ce387c11c8c730c62363c62f804f04be096c0fc8c11102a24141ae87c304da2e840628311084603ec3d981fd145215f43e885ed025a36e41e289bd0ed2023a027ca11125e285428981e502c2099c03d802d02ca0364138826b07ca2634482822f03fe013c08a856681b3363c318803303ca28540688d7918be2e8412780c50bfa31cc11c86cb005a02145088c9d160210b40e481fd0206176c1f8892f06a634f44f882a900ea382470f83d1017a14a4608841d10e221dc188887d0f660c14514857d0fa217b406c887d141e25bc2ed81e50be21e7409d85510006162a09dc8150f86197c431861f09a903665c6882d0d222ab452a8067029a0362096c6070f0904560e989f48207285401681e50a2601ec508892f02c21fdc27e8775107e08cc11a81ff0aa209b4231804107a20b2407c812d02760bea06cc17514b501d61b88a1080bb00b406380d8802f01d41b940118022005c081405780ba0452003c00700ad02f605e802c830723cc506417f830e08f20bec925071101b6036802c802b004c00a8353055502fe05f8a0c82df0e64506416b84de06e20b4c03307bd059e003854082cb07940038abe82bb092c508414d8a6628420a5ca3f005905163b9802c81f717bc0e440f784be11a202dc351068e00b43bc884b01960ea402d802d0186285470f806501921c8c50886370072284c3188d8f193a35e41d3839d1a5201ac62f8e091a7a10bc0fe89ab01f615dc69e8ba1049e317c0628637142618c46c78d790b260c6c19381451822050409a858d0e6a2b2458080f6828b2e841278c5f018a284c3188d8f1af20c4439a8b01146e094c3e889bd14b61c0c08a83f9029a11045648aff038e06fc427814b028e283c4b7865081f72e8412780c51c3e28543dd8a130c62363c64e8d79101a231445f8145049e031464e8c111826050409a8735160228dc12987d1137a296c381811507f2053422086e701f628243c2414586221cd4580823911ae28dc12987d1137a296c381811507f2053422084951c6628fc3fc87f1129a02b451d8ad7171a0efa098cc110851048e37380fb141225fa07bca370df2094c08a87d107f226f42ae814c81bb387c6c78d79142618c45d0824f06221a6c34784b90e6a2c0428381fd0afa1f444de845f14b61c0c61283490b8a14cc0b280ad1b2e026c07180c18d66000c0a240a3984a1a2c060408f94b6019e37c8115088201760a683f880b70d4401681e90ef100e601c802d00b61eec0f3878080b7056c2ec875b005a285424b80c301920b4c06e815b009600641aa847f0e62019c387870b014611e4293888905520ed419383250642023c02d82bd00ba0b9422a833d02be165421a4067805a03740ad801906aa1eec1698067055221cc224897f0f221e7c4a74067918e1d5c24f4039941e00e2025c5d9142a125c03380dd05a621c4154804b01860e744d7880c809703742ec887105520d541438039141e00643f9833d142a028c24b806702ba1ee41e882d300960b9c1bc86a706ae127c192846307d20f9c04684d7026215ac3c2404b942a0b4c2ec835510ea037401c8a0f00320a1c3f9833d0892254c43882a9092e019c0ad873106a60d443dc83d1095e0afc1f48a4b158e27ec194841504d2048c0e5808f00961662033cc9d007230441ae8a0f01ba00645a1869b02b61cc462f8735160217bc39f86311b1e0d543238c25068e35e431b83d105a6032c1fa86070efa36e452583c700ce2e842f889e908522e3431986bf03fa03dc50780190f7225444a989b681ef0ce4141842504a61f444de845f01ed056e0ad85f10bb2032c1fa835506a60d4406e8a15080625ec12f81671b1e037431883471af2327401c8a0f0032191c608835d16861a6c61282d307a2) (q (ReplayFast.packedGroup 6 0x217c00d8c7301c2284469e8d290f3a18dc2c3857d0ffa2e343e88ad70d2217b46cb80bb0b5228f406f40e1895a36e2048cd791a52024206fc09d02cd034e6dc80cd8042283c3058609114e2c7a00ac02118220c441288a29019a004442f802100d62b145c68417141e1e74016808d05ca079411a80150042283c3ce896f005a05c40bc88e30e7e1a5c32986410eba18544c5401582260054069869d10da0d6c074850101be00845078113005a0f443ce896f05ca004440e88cd14220afc59c82c90f7626544da40df85760b042c0872307e2233419e40d38042283c3ce896f002200b458b8641039e193c2cd846b057618b4313838702da0d32066cc7302d21f8a048ce091b1e0e2c0108c1106ba0c4434d868f144a1afc0fe89ab05ca109c073864915ae34f43fe4069819617c410040078b0e001a02cce1f0239008650a8e1f019a01ac62f80df1742093c062802d04b602341e880451a52363c1c5823503ca13e427f8513193a293c6bc8147114203ac2f88069142a024450a8409005a0f44066806b09f203ac2f881e5149e006c28080df0526034c54880e1005a01ac0f28a4f04b6006c50a80cd0a020a4c54880d306a2144c204807f07a2023402284f9004203e41d98db9000203ac2f88e0909fe037c5d08c5f1a52363c1318059152a10640bd860c80b3327470f824f018a38c42a18343026a058c2f287350ba62c044c38d3d01f6005c02c40e193c22c3454a409185b22842034c77901f20684034805d01221de446388c30a522a24393409180e2195c3a28195031a309409a8c13186e135c145873501f617644c8879b11e225240fe89df161e010c3e886af01f9017623f805d057101c62c98101101a08aa010c351142a144c204807f0a5622841e7804500420494093809100e203843d040eb80d6079452781471142285428983cf04b6023402280210ece03bc07685b5028a0494093835100fe024429587a10912038606982fb022204e44f040cd805a01ac12d821b03c901861648011005a0f4402280610342147406683bc81bf00b4022825b07a20ee206cc3f710e5034631885628053363c01440cf8ffa2b5c2be813e8143053405640818f721c12037caf91585018e0538a14806f00b450782e1006e0fbc50a82c70ef100de01683dd008a2b8c3de809304b613fc0f288ed04160fbc008884d0342028403185f100de11cc2318b1b057a0d8c147802b006e285418d82b9118e2ca404040918db6024205dc93903fa1f442f6806714b617dc12c8d96816b284416583e9003e007400d859d1429028604983dd01f102664fb884907090246285807e80a7081c04c8b8c800f1ff400340338ebe03c43c040318c8e31cc64e8a29072e02945c6400b8066309400585eb0b622e32014c34b071a18c44ee401798e61202008c091142a00b450983cd068e024c27f8011127a079405c83b30061004650a8a131422079405c852b0a4a00b45098093068e0f3427f8db9193a0044608835d01222e34103869b141e387c50a86471af634f4029802d1426024c1a383cd09fe0ddc02880110122283c50a883b002e032c1d083af0aee00a4067401780220244507883b142613fc0168093068e0f344b780170aee10e430185ff130e26b4140827f05c20ef446380f080a731cc2fe862b047202d40298397160228a4204840b028a382417089df03921c9c6c783e3070226ac01882570ed2019c52d89bd03b634a43fe403180d6005a014c031063600ac01480ec812300440528a0e811f26f4513808e80e3122456a401180d6284c27f802d04b6024c0f288ed005a01ac50984ff04b60bf4008834700e10046035802d1426096c17e83ef002213fc04983dd008a28442318347079e1de41648377029e03e449d810d0176122451086db142a143c048406380d613fc016825b01260f7402280f903ca01bc476880b08c6064c49d405f825e135a02ac7850c46197a028ca13012613fc1a383cd020900f6011805f1426018c5088055141e2bfc4688c5f18260d740628e09008a00f446386311af234f42178d8f03fa014419080d1061608e41e882fb091a387c05080090e6a363c407881111a2317c64e898f160231cc1d187b3145203fa02ac03d118e363c028806314220c8440880d100be284c3188d791a7a0c2c01182390c8e285470f85131c122bfc4b780a100aa0a4c08380d904c61f9457b840d0fee058c509881b000a14f430b870b1132152206cca11142a0a8c1908005004600944fd867d0f8e164c0b187bd01be219a02ac8d1184a10bc0fe83d11472304402a83d307d22e82050ca11142a0a8c1908023004a27c42528161081a27ec33e81c3037a089c2d0405591a2317c1d1805501fd00f601e8513142901561ae8b31193a203c4088a290f6606bc639403d81a2008c01280eb142200f453c8a14807b098c0288a1100c60c84068805f000a0b5c3e98593007a038408185db148e028408587b907a201540f28a1509421c8c06a80d909fa10641bd83608217284419082d70fa6164c509881b101e0904380870f08f2227c37e800510ea21dc3b283d50ff609cc22583ca82072844031832101a21f4c02f805105ae00f41318a13142a12442508a150b26203c408800503ca25bc595844b15ee1034161810307c20f64500888f0e261c040be833c82070c840f280d90216) (ReplayFast.packedGroup 6 0x1464e802d1a520f4450886370116073457a8a0f1822121c323835d16621cd4580850703fa00d45d084291a7a109c3fe87d115ae17b46cb817514b62a6401e8003003a107c02087d5052608ec23c84b1100a2e341a480e31b72212c00d403d942a00ac50986311af2363c69481cd193a01ac62f8c2507b6100c297851300fe0d445088353011630441ae8a0f0c8e2cc439a8b010a0e07f47048035174210a421387d10bda18dc69e87fd15ae05d470f8a5b1532365c01e8035142a100c297851300fe0d440f28a1106a6022c507849705a600b41e887bd000a181c1d6812d1186097c3ce803f03ca28540af815305ee017c0c1403f81b616d432b808d0b260af4118876c807b36e40178133029616ac5c680dc806b14bc50a81e51422100c01687bd0a2601fc0028b39006a02d4096847f02a601d2015c34706d62852014c17f14a9009e04e8088804b387c52d8d8f1b2e18c405680e30112030404d402380b60f44282804a803f04c45074005942a00142978029028600b41e88a11077603242b0851300fd0016508800508fe2a9c50a849700f500160168b47005a00ac0288a0f000a1a743858a1514221ef41d580250046118c16e852f08060a8c2618357004e09043838af512ae093450c4005805214bc0168a111b1e007c0128359193a00ac59c8ba1026a309414b806b18be1cd458083471af234f46088a0f085215f43e880fb03fa36e44de845d0c8e0b741e880c9127e01443de802308c62bfc0028243142a387c24b82a30df20d5c2c18b8d1c120d240508088805f387c37c8150805700b450880510032008c0414029805a181c00f803c801b317c13c80a88013181c0048733005e28540158a11001200540088ac312f2260c461897f00c2002416a802d001a011c4b28605135900360298501005a234400485770022230c05881e7007e0b9c39f83d1142a1ee40068a1100521c8c0a281df09921334160876306060ccc14981f0805300b40048011118602c41e88a150056206c4bb80290b1e144c0ac80f10fea2c8a029c0090162079c468802d00a6002400880b103ce25fc561897906ea1e443cf807d0a32206c04b866c80a7283c022805308c2018a030c81b115222bc455806107d204f413b8a7a80c32844231831b0302164c118403f89fe0cb2017c2c9142100ae131806f001100360158a0f005a021c063825b001a004c508847f00c20022015c02d018e284416483d111a2021c0f682c30026003400480150022044c3038577142a03cc177802f005600244078811035d00ae58f821115860cdc05b82630b2619f417388ed103613f4015877f0a2e230c23c851915ca147a015ca1105920fa4036811f062e14ac42b40298bb21eec528895b08010026508802d00120c9c16483d10c6e363c4458293005a01041e8801105f6123469488c31036181c50a8e090a2623440f28c5f002a1a143de893d095a00a40088631142a148c0168041003e00741e8859300561ebc0fb8623155a2e3407688cb005a073464e803f1602141c0fe87d51c3e285469e83fb146e2e8412982030fa2005c2f687fd00ce2b5c33c402986360e7c1d180b900f21dc4072840d101e204444c81d48013005457f8d3d0c0e01c42178d290022206c50a8513193a18dc46881e518be0b9c530855507ca08cc0ac87c31742299c30388c3049e201c06284790bfa21dc58082a9146e00a464e88d118be2e8412780c50bfa2c0451b88c3002218c46c78a151c12387c01683d10c6e08e40f28c730f0a015412f8b8d05fa35e412987d10bda019c52d85f71b2e2b5c3fe8a29002e0e5c0048c11094a12ac02281e30ece1c8a038c015005a00f415e4053941e096c0a480b30339005600a8a14804300b40e6850706ba2cc46dc8b3917420a2c13c8006802b01c46dc8c9d002a2a2401683d1004230441ae8a0f10be01ac62f80c500a6032c2ff85f10c062c7c5c682e1040e0ef439a8a111a7a03ec4638b010c6e2ce45d083fd158a161c0148021141e166c41c8b1f00d6317c64e838b0022191c4bc898300e625241a285d9103a09fc43b80f110fe21ec28640739c3e363c69e801102ba2b6c3e8811d015a2c3c17840538042283c0f2806b046a1ef4608835d18be03140168071193a1e1412f879d00a60bf45c687350bde35e4580864700e60084507801503ca08d43de878510b614044b78011005a023412f886d0d92132427c879d0f0201c42898a890a4a14ac1e882e502c2024406183af0742284425287f700ee092404a4073984a2cd413c86bf1c3e008450786471b72304442f838b002200b45088d3d167215f45d08a57069205341eb811d161e01ca04ac0ed067a12ea03bc129024a01dc3d788570b22261a048c021141e00b4046825f0f3a0f442b5816f025201dc3ac865f059a2842038c0150a4a14ac01683d10042283c1d883a30766033446184ad142208d40f2808d0a26097c3ce885b0ad605bc41684f9025204940388466803721a40964015802a2e8411a809f111e00b408d83d1011a030c2b5812d1672284200ac06b0036327400a401b804230441ae83110d36317c39a8c9d1601005670f80150a260d1c04a40158042283c0168015012236e4069801b0aee044c04c805b028a0794042401b8042283c6dc88d118be35e46c7838b18220d74188869b0d1e289435f81fd1c12))) (q (q (ReplayFast.packedGroup 6 0x34f42898e090c6e098c03d846b0fea363c2e881dd155a008200fc75512c602042c9848d03b20c6a00dc36d0b1e174c33182630c46006c3188b8d05460a940c78d8f03ba1de42be81fd0fa2235c00281ef015a0a0c0a6401980060034065805b142a07940a280850bca1d643ad874112fe00443c8879f0032000c0048a11005a2ce4006806b004a34a406585e50eae185c64e8c5f1742093c06281350e6a2c043ac897f01f6387c69e87bb1c1235e431b8db90022163c2cf85d306f2198c38382ad1306152c09186d3003e033a00cc0190b362c7c140827f107225e44c180d8804b003450a806b028a00b406380030012284459c8ba1049e317c0628c9d017a283c60883110e6a2c047048003001236e45088d3d085e35e400886311b1e07f44d58e1f1a520034065897f0f3e1e4431b8a37005e094c45f88c501a2023a006cd79004a0032015ce311c662bfc3b4844d1086095c0958182804b2844164802d07a2000c0048a89077a231c50a8b391a5200943dd85d9005600cc2f880548067000c008802d142200243188d8f1a52073464e806b18be2ce45d0824f018a1cd4580850703fa387c50a86371b722e340198003005a28440048c9d00d6317c59c8ba1049e031439a8b01142a00bc50781e30282089453940339a7a28dc12980d1137a047422e80ad15ae1ff4051814b00ce382452d4025942200b400180091c3e28540358c5f16722e8464e8033002e04d418882eb18220094609403380d6000c0048db9002200b450886311b1e073464e8b391742093c62f80c50bfa2c0428381fd0c6e109c068811d015a2b5c69e87fc805f000c00886311b1e34a40e6850703fa002450886371b7234f451b825301a226f422e8003001228440168b390bb2387c00a80110b3e00640bb881d163e09fc20e8aad00ce382452d402b805a2844164800300122ce42ec83d115120ef44638ba1026a0c446088c130b3e078c0a080a5003208943eb402583c6050405282250571008e0568004801b00b450882c9000600246bc83d100220eec49f853b1a5234f400180110c62363c5088637005a073437181fd193a01ac62f800916722e8412780c5004a1cd45808a3704a603446dc89bd08ba005400680ad15ae1ff400b8a151c3e382452d8067155a052c3f9875309522e340518023158900960128a14801b387c006402794222854252802d014e24bc2f084fd03dd008e1a883531422008c016402586a20d4c0018009142200b459c8ba1026a0c4460880238282130200eca110006002401680d7001e26ca006c003001236e44de845d162638243f8800c80171c340058c5e803300644c7401b887a02ac084831c8033180c2ff8344801b1c0c24a8056800b000c0048db900b1000e508852f142a100c289800306aa01fa001ca150a26100c297802d03ca01fc0118a15080614bc289806b0c6a35e450986311b1e327462f801900fe28c461283db145e283c608835d16861cd458085ef0c8e006c00685ab171a2cd413c86bf03fa382400281a5005a000c1828ba104c21f442f686490472387c63983eb1a7a096415b8d9702ea027452d8703013634a4024400380d6001400d800d0006006450a85130a5e100c03f8a2f141e1c3c2d5835106a602bc2808635142613f40b281e5005a030c0b583d11672181c00e802d03ca285420185130036003400280031672181c44a802500ea280c42c82a90065009601684ad1671007600e82930fd206144748853008e1a0403a8a0310b20aa44c78033113e214200ec3d1018615445078a13142a148442a888300ca122c340847b008e2504429401b942a100c297851300d6006403f8a2f141e25bc05785010c6a00b423e8b8d142a100c297851300fe00b40f28023142a100c2978513003201fc5188c25145e304459a87f9003900360358019142a144c297840300fe28c46128a2f182218d450980af0a0200b423c800d100a2e3459a801b0186212c02d8d290049006e29782dd005a2854289806b015e14042018635142611e41e8801903ca01fc518800d0962201400d893f0f7a30945178c11171a2cd433984970046009c00e40259c3e14bc50a85131c12100c31a8d79142618c46c78c9d18be006403f8a31184a0f6c5178a0f18220d745a18735160217bc32382790d7e07f44d584270fa226f452d8703174231cc4a48137008634f4012402790ba2b240fa8217064e2ad2011c0230eb6056a00eca15080614bc28986351af2284c3188d8f193a317c00c807f146230941ed8a2f141e30441ae8b430e6a2c042f7864704f21afc0fe8e091a52109c3e885ed1c3e1be44a48043161e365c0ba8026803700b42978a150a2601ac1e88019080601fc5178a0f06a20d4c0f282dd000a069c30380bf00ca25fc4c98254801b00b42978005142a100c289806b0c6a284c1e882dd05261fac20f8d29057e2b2417282bd14060aa400d8a15080614bc28986351af2284c3188d8f18be006403f8a31184a0f6c64e8a2f141e30441ae8b430bde1cd4580850703fa191c704802d0196030c4258039174226ac00b828b1a7a003421f8175005d006e49f841c803314bc0158a13142a100c289801b00fe0d4c00c80bd1421006650780191421006e3de8c2500d6317c1ed8a15080614bc289807f06a20d4c70480af0a0200ac50981e507e2387c3188d791b1e) (ReplayFast.packedGroup 5 0x5c6948006802301ac00084ff005a0bf41ad80f6801f0004002802d0126003c0528200801f0014000800314222854163806b001a29ac00482c9163a0f8c6c7801d0a4a14ac69e802d012613fc59c8ba1049e317c06286371b72327460883110e6a03ec580800f193a01ac62f8003001228440168b391742093c0628c1106221cd4580800101f62854163801d000a153c59382c9163a0f8c4638d8f0a4a14ac69e863707a236e400a80110e7e2bc44bf8e1f171a00ac30189e908d618cc6948ae3060a2b147048006801f005c7048d291c3e1f2c003400d83ca2844164802d0076001400c89bb193a01ac62f800300122ce45d0824f018a00040498a15058e0074007801318220c4439a8b0101f6003420688390a9e25bc7048015009a0b0458e88c71b1e34f431b83d11b7200443de80a515561bec37881b3036a387c3c280f50c9e089c69486970cb6001c23589e90cea18cc00b4019993a01ac62f8003001228440168b391742093c062800101262854002800f002630441888735160200347048015009a363c69e8637184a191c70f8d290041004e0528200801f0034206800100d62844016809300060b241e88015141e096c21b803712bd00360008a1509fe029a005c001142a13fc009800f01a900160008a1509fe00b406480c701a900060018d79193a01ac0048a11005a2ce45d0824f18be031400085fd1602006409a80170036002c21686bf184a003406587bd0f0a387c6398e090c6e36e40088d8f0c6207f44d580d1137a001400f8a5b015a2e340338ad70f3a0d04609828b1539007e7048003001236e464e806b142200b459c8ba1049e317c06280010bfa2c04005842d003204d400b86bf1af200443188d8f03fa26ac6128e1f142a08e46398637137a001452d80ad00ce2b5c3fc814b00520d0200dcd3d0af900660068003142a05140048a11005a2ce45d0824f00d6317c062800b193a00042fe8b01085a08e406380c91af218dc6dc8015002224cc05e81dd141e30443188d8f009e02942958031171a009c35f83fd03fa2524212834104a62b5c06880228003003402d8a1500d607940a28085074214ac01680c9018e035427e8513000600245088b390f76032c6bc8ba1049e317c06282c91b7200540088c9d1a7a009461281350bca1cd407d897f0e7e1d643ab8b010032304c00d802d0032283c0228003004a00340658a1100b628540f28145010a17943ab857707420b2400a800111c21de40a3801f142a003401680010ef2057c00c81450006004400a8a1100d6009469481731826327462f800916722e8412780c5026a1cd458080cb0bca1d6c39f8c251c3e)) (q (ReplayFast.packedGroup 2 0x4001800914220b240028b1d118e2854163802d01262ce41e8800d00ba176c0038a0f008a096c03481a109ad001e0008a11142a0b1c0068a6b12de003c008800b00ba08740018009142201ac70f8e09193a317c0168b391742093c062800f008a30441888735160203ec00a804115fe363c69e86371b72) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000860008050000800840080000000000800100840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000860008050000800840080000000000800100840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000860008050000800840080000000000800100840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 100, 115, 159, 170, 175, 187, 204, 206, 215, 229, 230, 235, 250] 0x4000860008050000800840080000000000800100840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j17.mp hpred)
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
