import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x118a2f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10a163) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1021842f851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744d895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2cc53837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xf61cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2781f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c63847)) (.fork (leaf 0x10116f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1021842c821) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x16629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3703e05c8b61682a04c038)) (.fork (leaf 0x10915f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0xe618c29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842e859) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x103175) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc53897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10115f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e195) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0x10616f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1538f6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x110a1f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1101b9)) (.fork (leaf 0x10c15f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2b9)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d61ec35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc54831) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x185703604)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xde1a433863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xda1341680d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f821) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0x102175) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2dc59837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x4f01e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c48821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2844e895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x122814))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x202384688a1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x10416f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x10e1b9)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xee1d439863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15429845) (leaf 0x20238460881)) (.fork (leaf 0x1822c457831) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x10d197) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2344580d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748d1)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde19c17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x10815f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5a034)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc5382f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c428831) (leaf 0x120810))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43582d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b232463889)) (.fork (leaf 0x10716f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844f891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1ac3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b859)) (.fork (leaf 0x11718d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d42a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2bb)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x105163) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bb2139cb4104e509f63bb877b175509ee48f8c29123909e68198153206909de60983dc84eb1ecc3d8813e84e71c643f5426192a20982138c83718a620f2133c64b0d1d02b6056813e84c3253c09f425f819a038c0a1425d8e8e2e5212dc8bf122909660878142849b38e41338e3a845708ac5cd424992aa04fa04ec09d0c462e62123c505173d091617782e90279023604686091735089617d8224848712bc258876884831c543b4423f82921bd4376423d9332316c4cb423b945228ac09f423991d62b3448a42378d262e4211ac42d046714cc28042318a6a2d1c5cc4229934208a2117c3ef07ae08b61be837f027908ae0838971045326940a142278d2e2e42112c2f30279088e5cc85330443026c125421f8e2a28ac376421d8ee2311c3b5421b824604940a0421996562c642844217915629ec5234215926a24e409f4213973209545f48250820f2e6c4b6810712e1084628c87c2841b2e4410683f9027a0aec190420f86ea0dc409e420d97220fe403e80e684170bd40d9420986f60de409e420786960d440a04205a0aa41920ccc1991d35080e0cc8e988403066474b41fb83323a520fcc1991d25056e0ad8db083ef056c6d741f582b636b20f9c15b1b5507c60ad8da882bf057c6d141ef82be36820f5c15f1b3d07960af8d9c83c7057c6cd416182c236120eac1611b05074e0b08d8083a305846bf41cf82c235f20e6c00b1ae9072e0c88d1c8393064468d41c5832234620e1c1911a2d07060ba8cfa82f705ec67541bd82f633a20bec17d19b9064e0be8cda82d333340c98169197d06ee0c98cba83732e2416041b7915a2e720dac8c514d106ce1f383d683471dc4614876e83431c3c3b7419f8eea1bec3a6419d828e17ec4a085ee8337046c5c941999d1e0004748419780fa01d20bfca2d145e04fa0bccb950e9a308c3a5417799e633d40b5c605172d05866bc81491af5057e6cb871b1b3105766c38be31b11056e6d2814d1b4d040e6b28d631a6e2f7469c400b8016357c6a7400b832e040c0c88d1f030234440bf8d0102f633c40af815d02c205ac0bb815b0016418c8308c808017002c647415b82b632720bbc177194d05ae0b58cb482c30584662415d82ba33520afc17919c5040e0c8818102ea05ec0be8d331a6a34846918d1d1a1a343c6818cfd19d63374081816902be32f465f8cb9195a01fc6554103999a331c0818b92832f06440c081751a92352c69b8d39032a34bc68e8d0f19f633cc5e58cf4832b34e469b8d2117ae348a0c9c19319520514655419382be32b20c8cd13029634520c0c17502fe33fa0bac181032205d40b4815f199e33446648cbd197e32e4656807b195506460be8cde830305ec676417f82fe05f40bc8ce082ff05ec677417d99ae000c66c417b99ca051c673417982ba05d4669415d82c20574661416182d60584659416b82ee05ac652417782ee05e4830905f18fd05e60058c8c82ef056c64d417582ba05a4660415d82c20574658416182d60584651416b82d605d482f905d18f905d60058c8a82d7056c64c416982ba057c657415d82c20574650416182c205a482e905b18f505a60058c8882c3056c64b415f82ba327c0af816120b2415c63b4161801632120afc15b192505760ae815f20b6416463c415f8016321a0aecc9502b72e34648400b9712320a004c0091842002a0acc009183e002a0a9c009183a002a0a8c0091836002a0a7c009182a002a003c00917fa002a002c0051776001a0a6c0051772001a0a5c005176e001a001c005176a001a000c0011766000a0a4c0011762000a0a3c001175e000a0a2c001175a000a0a1cb8f17162e9a0a0cb8d17122e9209fcb8b171e2e8a09ecb89171a2e8209dcb7b001504e65b8800a826f2dbc005412f95ca002a08acae30015044e570800a8223282c005410f91ba001a086c8db000d042e46c80068213235c003410791aa001a082c8cd000d040644d800281ff225400140fd911e002a07dc88d001503de397800681eb1cb400340f18e56001a077c729000d038e393800681c31c9400340dd8e46001a06dc721000d035e38f800681ab1c7400340d38dd2000a068c63b000d033e31c8006819b18dc00340cb8c66001a05ec62f000d02ce3168006816318ac00340af8bda000a056c5eb000502ae2f480028153179400140a78bc6000a052c5df0005028e2ee800281431764003409f8bae001a04bc5d5000d02562e980068127174400340918b9e001a047c5cd000d022e2e580068113172400340878b8e001a041c59d000502062cb800280ff1654001407b8b26000a03cc0070b22001203bc0070b1e0012039c0070b1a0012038c0070b160012037c0070b120012035c0070b0e0012034c0030b060002033c0030b020002032c0030afe0002031c0030afa0002030c0030af6000202fc56d001101762b4800880af158400440518a860022026c5410011012e26a800880931084004404785be001201ec2b3000100ee0bd800480670544000402f829a0002016c14b000100ae0a4800080530514000402781520012012c0a70009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6ee6d98db88327064c0f981e503a236320c9cdb31b6d05de0e1836702ee06f40c981bb076d12363828b96891316ac0218b90890b3df41f88f7a858f268c4cf82c70451120e29a82ee82ab05240c6816d02a911e600088e11182228223bc1470bea17ba1acc7d50fa229a2157c3ef055d0c2e5ca877906b101d60a380b7013601d2151c14905450b561858b9e85a729dc53c82d505a511be4f789fb05c20f72160cb910c920b020cfc19f1729087e0a4821e846b08d45cf419d8cba1e7c0ce446d97221a44616822688d72e5c3e58c2f0f91047e5cf85091826141208dc11b023d02d60a580b488d314245cf44678a022e7a232c50b173d118e3f98b9888c31f1c5cb445d8f8a2e5a22dc7f11731115e3f68b98800f001c44844558e9e2e52229c001114105460a88aec889b291c5ce415382a62d3a225c00511bd05660ac856481d703ac5c844498d1e2e42223c14b0c7911164b98b9a888725bc5cd42b780020ada220c9711735053e0a78a0c887f05240aa43a7874e2e6a1d5c3ab173510f60a3807481cf039c5c840e981d22e42076c0ed172110ee0a28030836306c45ca41ab83562e52036c00300d9069e0d38b94835b06b45ca41af835e2e52217c1490dd9093e1278b9884a309445cc42ab800e0aaa129c253173110ae5248b9c8853292c5ce44278e9a2e52212c7471729108e5268b9c884305645ba441f960a2e7a20ecb09173d00260048b7c882f2c045cf44158f862e5a207ca431739102e5858b9e880f2c1c5cf440596062e7a08cc1191725045e08b8b928803140c5cf41d3828e17ba0e2c0090ae105f60e981c51ada35bc6b28d63020610040e28d6d020635bc6a78d531a7a05f469086511a4510065c8812b1a9a354c69e817d1a42030c69141c5838a353a15acf51056a3d4a15cc84f057106a60d48b9485ff0bfc182813c87ff031c062813c87ef2e444248603046d0fce6f2877d1bcd047608e8b9283431dd40d043b7876e332a0e2c1c51aad0c36186902887d30c34813417782ee33da1b3c3671a0d0f8e17a82f915aa2aa21e9cb970c020f3e5cb87fd0f8d0d4e77f83531e010f2e71c88011c750f267a889a71ea5011e190804706450f1e3c581ed02860f160028140878739d443c8e72877f391c7248e391c7638b45fd8e24877b1fac5cc423387aa2f541ef40e59722039c5e980e4839b0ca45df832483932aec1aa41c187b630141ea419595aa0b8c55441919346267c5d54181926e24ec0bac233173d058625b81870915057e38c876882bb0ec44d38b9a82b705142cf40f3972e1f2c62187c681931be43e1400b82ba0ef40ad815f02f636540b081c90382002c0ba8181032235d46bb819501e6348c6908d651ac633cc67a80c90cc22e42079ccfb1a1e07346908d631a0603cc5c941cd9a3a342c68d8d311a8a353c6ad41c1838234ac0e681031a8107260e68103039235146ae800b1aed0ef66d98dbc82bb37446e783bd1b7e05746e043bd82f636440f781f703ab36cc6dd417b83aa0ef40e28d5d02f607246a343bd9ae607146ab8d4e838b05ec6a18d41032a05f60b48d2682f705a40e08d2c82d307141de83bf02f605f41db8168877f05dc67c43bd86ce34221dbccc70b8a33221d4ce81000e3a0a1d2cebb000a3af21d1cec905f23b2a1cbcb931f16103c7c64395872a2e747fd8ac31ff90e565ca8ffb093a3ff2186cb9d204a0c34811438fa08a056482341cba09a002482741c9838234c40e58367030234320e0c1c9071e05dc0e0438f86ce342a0bbccf3172e33d40bb808d17210e1e75688c71d5d092e1258b9886eb2e5c58a83718e021f0a1b4cb990e3221bc3f943679a06027468243659ac635941b1c6df0db2050a1afcef91e1a3c3c77f8f011de63034775435d8b4a1a3a1adc143029605021acc5a90e9d0d5e491834286ab2ac462f8aaa868f1f245cb42af97220fc41f382af046d0d0e494814286832aec557433f87de0cc219ac71b013a1f9c125424195aa090419f88c106690cfe1718914866b090409f433191ca23ac1eb40a18ed6035c0508142865f2e745248c5514950cb64b58b9a86571f045cb40d78ed2035c3b5431d86d60d840a0431b9c7238ec40a8b9684ab09545cc4319861a2e7218bc507173d0c565cf8b3714422c02189ca19143604fa188c74917290c365948b9686172c4c5088b0a860f2124423884d17222e5402080e885df23144cd42e987de0fc4173c69517210b960b8824a85c7238c474813e85c302ec5c942df887210dc09e42dd973625c462a897285b7081c19142d992da2e6a16bca45173909664cd825913210b5636d86dd17550b4e53e8a7914ee29ec0a186d50dae2eaa165cfdf14fe3f82164c9b51372050a163c785175509be71c826f1c750b0e37086e317550b062fc868e8493255c12442b98f6220d213ac27510750ad64d889ad02850ace5408a8517550ac65128a23027d0abe2ff8b9a855b37ac700411f823e2e4a154c97517350a9e4cd8c3513310a965368c5914e10a8e37b86ec854340340a8900e853f1bdc09f4259817a0962090c1211725046e5c98bcf02350a761ec8c0f07a9027604e8b9285373c8c79c42959f32053c7cd428f95aa2aca143d02f050d0a3621685008517304428442898fea2e6213cc27920710a1e13c9036850729e453b8baa85031bf40a1427f8f3a)) (q (ReplayFast.packedGroup 6 0x119201ac035087506de5cd81b70c060b62154cc2d055116e61a38c2b0a3d16de257848a8a3f2e5c3fd851e868f2e5c3fd86ff068d16c64628a7481c710540718460856f0b3c15b43fb87f627945cd45af807210ea2d6c7750e1a068a2d5ca11083d042e3ba8142817b2644085899b017a050a2d3c09d0495064e71c88031c7505a65cb845d187e1182081c1690206064a2d1c0850a01167e102804302ed167676f8ef283c337940f08de68b37025c18840d181a22e622c0cfc11fa5057e0af87190b0116666f2878b1bcd165e7078e168b2b2e64386876f01e20a222c9cb990e1a118c078876e8b2302cc0a1458f9c72201471d42c99ea20b247a940b5813202d22c6c91918ae246a2c5c6f5027d116e6f287831bcd034630b899701a2116a2c4c99b017a26422c3ce39101e38ea2c2c21b01d11606045876e82731fe42c0412f97321fec09740fb81f604e45d5458381de0d1a2c0c7ff175515fe7a48f5e814301c4035808f014115f62048b928af73a7415f8e9e80b3016428842d185a20ada085c8b91336042c48f45798a9e08a44cb454f986a185c2a7457787d60f5a2bac4250126109a2b9cacf02bd15c67e2856f9fae3f9a2b6c8c5159a247a0aec15d028115ae258839704f20fa40ea828703ed15a63fe81428acf0f6c60483d68acb385c71645638abe315c2b0c5bb15aa246a2afc5bb15aa24622aec5fb03a515563fe861708b5153e11481431172266a2a4cb990e1a1fec231454781ee037423144a18942122a2a2cb9b028608a430084448197105406583468a8724bc4958baa8183211c41e40bf817e030409e42bf836e0afc5cd43438686203c40985428687202c4098815101e0d0c5d54543925a050a2a0cadd096e245223cc8a908f114fe24a8041064114f60ad813e825f1c442314113822604bc5564539972a011c28081aa8a6f062409e453597220b4c28d85a908d9041648a8919020a0282297c7350e760b5a0b7c16f087d14b656a8aa88a531bfc0a145238852042416b451f8dfe117228eca13142a04fa28aca130a29146e53d8a7d0285146658a840482d705ac5c8451795762aca28ac8a708f1144601a80c1030a10ea286c02d0056119a285c4670a1307fc0fe813c8a0f07f4282c16d087d140e21a84330279069e0d38beb035114060ec81dd028113fe01b818f087513f645f845289f7211c41d44d18cbe20ca0fdcfad1f0207ea267cf571ed512e67968f4689573cb47a044a99e0a3c6a253cedb1ddd0ea676d8ef487470ea41d144a59c7e394a24bce3f1cb112467098e288837384c71741e383c63802018c0311bb90f0e6e28ddc874b00c46eb43879b8a375a0fcc1e507863c1a0f2c1bd074a3bc20dec387037a07940fc8ea4870f0e1c76e41bd883606f42558e6a8837104c2548e5488270edc2538e40876f07c42528e2a83e307c424b8e1483e3078c2488e0283c7073c1db8dec839f00c40f88dd8832f051c0098209032d00c60f181cf1b8d003e007800d028a0154122803086d727ec209435b86d6249c498836106b50f1e3c181e9078d09fe50a81490e2a1be413f4419883610621cac4d1099d0e3e2af853c86df157c1b7430d8aba148a0b4c1690971064e0b48d5303260e546b541e382d2078c1c78d5485430a8418644b189620c3227bcfdd1fd913d67ee8fea89e73f6c7f544f19f6a3f2a277cfb51f9113b67bb820289d73d3c7b244e99e9a3d92273cf4f1ec513967a68f6289c73c8c79d44e19e4a3ce226fcefb1e21137677e8f1089b73bf478944d983ea3b9a0ccce5f0331135e730819889ab38dc72544cd9c6a392a265ce371c99131e7048e1e8983382c710400b801637e225dc00b1bed12e66a981e282d312e40b48d288973349469f41cba07a072a0fbd03b039507be81e904083ab40ec820417b82f637820ddc17b1bbd002e0bd800b1bc505f60dd8dc882f712e40ea81f703de05f40bd8d92897306ec6e644b58376372a0e5d03f039509e68188278861b407c18643e9a0360fa2150cff9054112c67fb82a086cf3fd41b343979fe60d9a101cf89040508067c38200852b3e1414a83971f250a5614a8fa087873bb41d2c3871db107d675581f483e73aa40f941eb9d4e07aa1d1cea303c90e1e0fc83a3074a3a841c38eb0874b0e9475f43a387463b320ccce710331074673781d0838739b40e143a99cd206f20fcc4ab03f20ea473383c31ced0ea61d48e8489573944254ce3d094f389c252ce11092f37fc248cde9076f37540f8c1cf1b85078e6b48192839f0e541db81f103c6362c6b381ce876f36cc6da43959aa20e3e6928d3a82ef32e40bb4205996e05da0e5c20503960e3c82541cb8396414a102c205072a0e3c824439583964142150c2a120160e5480142a1854240521b3c36720120e5480043678542404a101c203072e3e5a101c2951f49080610083971f29080614a8fa283f707ec1cb8f9083f70a547cf41f583ea07ec1c38eb883f70e9476341f587463b520f9c1f303ea0e1c75b41f5874a3b120f9c3a31da507ae0f581f3070e3ad20f9c3a51d8507ae1d18ed083cb07940f583871d6507ae1d28ec083cb0e8c7674199833207941e18e7e83cb0ea474641d1840607441e18e7c83a30ea474541c38402070c1e18e7a83870ea474441bd83f606f41e18e78837b0ea474341bb837607d40be8d8f03d5) (q (ReplayFast.packedGroup 6 0xf0c5ca8def1be207846e983868d9329947e646c787e2110230dc2eb0c351b160718142891f123c250420b92a6082a361c3c91eb51b065ca87750dfa109a35fc719159e29a235ec04502b51ab645582a88cb70b8c32d43ed87da2ea230dc3e707bd13564ae82d6899713542658e391c7638c47128bfb1c4509c613888370ab22e7a278cb27172d13be0618834890b12142784203840613c20f5c20309dd070e0e181ea837706ec6f9457b82f637d2278c61b09e10a5630d8fc683eb0a547ab8f7083e707cc2bd81f51dd11aae0f98ee48c3f07cc7714295852a187a100cf7504010a4e3558b9710ba0a4c5c846ab972a21645cb46a580de1a9234fc3130d5919f600a86aa8ce701a433e466d91de19ca2dfc0670cd902d601080b48b7301a434f456b817216fa27fc5b9172d11e65098478842f0bec27f4197842e2e72006c00d032d148618c8520806b014c01a4431924e0c74498856a82df10c40b74515927a14520dcc2bf03710f0e1d183c2823b2e4c04c811c8cc31e64330445788ae2e6235dc8ef11da04fa205cb3708151ae658c84068d6f2cec20346b58f421012359cb9f05be10022d5cb9f126e2cdc2d546b19ee60802357cacf01ad1a963528b9c8d5b04fc38987970d411aae28182b68d5321bc08246a789120c82352c51b0dfe1132351cb950b4a174a350c6f9085d1a7e0328935118619f2335cb970cd61052337c66f17391a762d0815a8cc317ec330465188120f82061c0c30ca22e4234dc48509dd1a5e21d848904b900d605c818500691a560e78621055a07846e94693892a176c32b43b5876a0f245cd469193b62e6a347cb93023a2f14090468d941e2b3428b468b9eb61a1e30f8f6f05291a1634088328d0704b45c9410b8ef2042a340c7a70f4a04fa2f0c0f502850ed67a883b51ea517366b28d63025a2e4a27bcb9d1f6e3f047ec84f7096209e42e6828707d217841cb467f9642108233ec313114e114a267ceff181a3c020fdc4cf03f519ee32f865d056108e646282388cf320cc61c883a8ceb04ac36c8b90836b2b340da40eb81d62e42339cacf155119be3808abb05ad19b610a855c8cd7312c19546699732388c1e585719c5a390a137c61b0ae10936137824d175102d610d80b48ccf1c3c56d876c8ccb2b1c569819084e709cc5cc4663928e252c09f4661929618740e940df806e0c8206cc0d901be011c10d43bf9c920efc7118e2c8cb717042c7c5a502b5064e0c9858f0285196671c860b1c75195e1928bff064502de05b80b9027919567af8fe71ee63f5c10086538c363f1231ccb95031218e2325c5ff0285191e32f865d027d045e08b8bd3023105be0c6816e891b2e74246840e81db0234076464593de2642321c71b087d19065398c4714d918fe027811a8c7b21245cb416b9092180c224408d811a05aa31ccb95092a18e231dc7a116322c3231cc04103510b6e17682da8c6f036c3b646359186114a319cb151619093e5cc8253179e093a318c3f90a7d0bbe4f782ee8c5f2a2c225437586ea2e5a316c8bd1329134643784d08c57284459b8b0c84c328441304629820206b20d5c847109a06aa1bac7a106e9092615d813c820312345ce40ad8cbe0922041c083020202b2130cb3704c22c32313ceeb1e163b5c25340e780821264190402781ce009c07441ed9bca379c0f481ed028100ee0d4803b035504a615e8328824f049c0948ba88ba72e543808abb0849174637b8b9c8b3f0c7c60383268ad705340a144ed8ab220ea154cb9b0552110a1d2c64f16c620d2102cb9d040a3f6427b85e10ad5078e2e88dd31722167c69c83a5055a17240f144b5840a15aa242c48509d907ee2e9848503f50a5624282948747174425a41bd8af60e8a0bbc5d10af605dc0de8ef483d715ec0f544138ba205dc2098e5883e715ec0f944d98af613620ddc5d1037505f62e8817c806305dc2e8803082f717440bd41e58ba215ec0bb81e4876f17440bb83b683f305dc2e8857b03f23c6a312c1770ba20e92311c1770ba2104c72946218ba205dc0f141cf8ba205dc0e741038ba205dc08141f18ba205dc0f88e2e898f002c26344c180161302258c20509610a8610282a086cf08141b34397840a0e5a278c5d309e113be2e984ee840312141004203890a3de4101461f8ba63ec230dc5d31f651866324864d027d1856324864d02fd184e0b8843e8c1f05cc129460d877e383470b4605956a2ae45d5430b972a0c2c2d487790c09182e409880f028518265cb87950ffa03ca303c1430a3622ec53740eb81da2ef407545ab962616aa302cc41062117d677f835b1e0117be5518834811b02345cb45ed85e20bdc09e45eb973e1ea459d84168bd3185c4ca45e795aa02842b045e5972e1804408832a8bc72d8429645e185963f9a2efcb950b4a215c21245dd82ee17440e783f30559176e1a6834f175117664f789d28baf09e41f482870b99115e22b8c4b07790bf61ef856705fa02fa2e5c55916c22e7a25dc8a705ad002e2e884bb0bae374c2ea85cb0015175e0dd800a8bab07846df45d39f4e289c7d445d19b0e2e742468d88840b2b5480241778ba205dc24482048ba32e54102804502ed173e1fd8b908b9b410c0e545cb82fa05ea256c4ad091517261f98dc08b8f2ce45108b0c8b8735940958d628aab15545cc45bf80aa00d22decb3b168e) (ReplayFast.packedGroup 6 0x209c1cc87f51725218650780af126a08c446281b514e6034c28d821505c62162413ca0f015e0e04061847108fe11f456f893318c608c446281b514e6034c1718b9301761fd41fd832d146a2acc5ad8b53104e0b4c35f485d83be05d45cc8795172d033e0678603172d1a76171809f01121a74460891a8dc7283c3718231036a034c17185b9027e21662da869d8d3a04fa152c51b14e60a9445d87110285214e71c8e42819f030c5ce847108fe07e45cb80cf07f6041c1904673914e1d32083c79d0f3e0b8c1f486730e99033e3ca8b9908fe11c406187eb1092077c23e8adf103e1124022832107760f9c3638235020e033c0a18a0f0fdd19ce45f867290372d040da47d58112025c3b546e3918a08c43718a728d7f11b402286bf046d0d461a883de8863206c09f436d88620db23e9c92702851f1e3fe87fb027224940a14561813e15821f4c5c10d790a1e1f482868f2312cc2ed477183f211243f8804507ce0c82390c7c70f2109be3e987d504dd08163ea82950e42081234ac7c70ee21a520ccc7d30faa066227bc7d509ed17763ea820483c71dc43e381e28af71f1c3b885dc896b1f5425a44a98fa612a20bbc7c70ee215ec0bb44138ee21f1c20944e38fa6138a14dc7d3053500c63b88030876f1dc43e383b68c4b1dc431246238ee21f1c31146218ee21f1c31041cf8ee2073a081c77102050ab63e382ac83e31f1c3b881f0898f1f1c263400b8f8e002c7048e2084f31f5413c42878faa0a1a428c7d31e3d21363e38e0690871f1c702483b8fa63c821f6c13307d920962e2811a90472d843d887b305c62aca3f9c7f306511e4e19483fb03f21e4c19245d991ca1762410caa7107d207e30188490fd6024422447eb90920fdc3f5846c903b2d94327883490370ac438b8a68903303cc5ce42a784520a9a40bcb41141e2314539480f973e11945fb8400900b2e4c20483d49007038c1154801863210523ffc1070f911fd61eb8bd907bd1fce1fd87928fe3041c12f47ef8e1e29f40c747ed83be20d22b4c7fb0ad1046604c81188fd7011435fc3fb064103be5a086be807300e4063800e81b700e439740d581b60cac07780d5031d1f9e080832a8fcb0ffc1ea47e3867624c42b045d993b62d9432785d88fbf2d94327883e81b7036c07b8a6e83f30fbc29f41e58f8e1f4c3b881e509521f6c0fc45d78faa0a842eb448d82021134636848c892f125c0e146b5973e2c5435a416582ca1f760ab843e8fb7133c77547d5a0562d0c81647d39e2a1f4c78a893b1e2d1f4e5cd83771e2d13063e38e0709811f4671983be8afb030c2be829c8b0703dc2c147cf900209b45cc425f8f7a0fdc224809104bd1f2e2ac88348b1716942c547c9882a097c23047c79bf6077c6fe460d97323894718860c8f8b018c2e087748eaf2e6c11983df17220fc43ab47c19eb61cda3ddc3ef0f090d461998328807f00fc1a886568f6f00fc16d47b58ca63f5a3d7c8e111ce04fa3d6c0450641037e1fc80de8f572e7453d84228a6f062c29b47a3894e1e6e25281bc808b12240228b948f27011422447918ee20fcc5ca81ed0b9a1a523c7ce3904d238ea2b8c26d1c1a38ec70b85708f1b0f7460583da8f13102405d83d88f0b102405d83dc8efb1dc45c98d4f0b86073a3bdc13f0cc6114a3bac2e30b191dce1c083d48e931d243b8cd210186348a3b7ce191c5a1c8a3adc61f1ded1d5e301832c8eab22f4320807700e2146c5ce474f87d602ec1ed474d8f3a1e7c09f474b97360cb463284428e93040c6a74747956231845574745959e283c557418f94de316c538418d831a063c11647438316062411643ed87ca0fb23a0c84910691cfe3d08834863b3bfc18e8f008e7b3c341af8eff1e021c9476f89270cb21cee0e18e431cad1ce677f84311e011cde3438fc08d9b0cf419d83248d8b1c6453a41d1879e1b120e1c57b038506662bd84cb1c66066472384d91cb6137c0e8829b0c3e139477b869b1e1a13cc79086cd096906f62bd81bc8e6b15ec0e844d78af6135a399c57b033107962bd81e483f315ec0fc4585972200ec2c242b996c20ae2398c37307ce0cc2397c0c700a610ea2d1c23103690eae1d583a7057a168a270c50f0a26076a0acc51302b109be76f8ef906be136c79084e11e6a13947a4869b1ebe13cc358826f09691cb650d86a08b2f391c1df83cb0b2d1cae118853314d51ca63058b968b2b2d0430e86d08b272e642ca8c350b251c9e45c89a1054d161e2c38b968e4b3bfc4988f008e47391470684908e433edc7e045e18aea1784213471f91ce1c762e089148e1329a46358a6a8e0f16ec49889168e0b2c4c315464b9736192c11546ad97362684356468f81321a3a23bc61108ed1c0e420886910751bde05085628ddf1c5c21745c78f36171a376cadf08e22ac2375cb9f12a6105a374c49d173a2aec5ca46e796c219e22bdce650526398a0bdc57b02f61b946ed417b82f637ca372cde51bce2fc46e9457786e615da207c40f18d60b5a371ca7d1736146c2ff822a8dc3285c5ce428d8f2a1e843d18b99173e14cc1b9855705191b665ca88470ba515ae0c5856a8daf2e441fc804101c9003605b800c83bf1e8c5cb41db83be076c5d446d58bf2074a369cbab0ffe2c7c23046d19322318c4c946cf939a0be41eb46cd9e6a3f9c7a48fd71ebe1ac432946cb9b82)))) (q (q (ReplayFast.packedGroup 6 0x180c23287f506320e143638219082909765cb8b95033e0c44114860310322e7c234838106e6200c58f87bf04ba05e4244875904fa0c94495858c88d32e5c30184650fea0c641c286c7082a1bd424743e59176249c48b423380c2196a10cc939126a180c2c5844904660ccc0e640d5972e01345ca847108fe03541fd86a70ba62e7206acb9d043223145cb8603173e01345ca847b08e211fc23e8adf15761c045938a0f06560354234838106e60f941154469941e2e543808abb118a2e7c233823114e629ec2e985e10d4e0334157423590162eaa10ccb970c0601345ca8219071e2e7210cc04d172e11fc238847d173208d45cf847b0a6608641c084691822141c5ce45258e9a1d02283cb950c062aec360830b0ba608a436386a689fb26942f4448f9272196c10a40578f4e015a229cb2f175510c6308823c87cb2e542d4859b0d310e3e1c78b9687ab283c28b438f964e1c043354311972a1de42d48310870b0e141cc880e86c731243ee40b19ba602c2064c091046d02a620183e507b101365ce804d01522d8438240a9809a1e845cb404d973a0134054864d0c9230e4189836301a213c45cb860301910d8e0268c390c9202a45ce82e3172e0d1630182e7964e0322121c603164e09fc120c2d9114e1862087c0a10abd041e223814281a31934068861881df283c32686491682206c462871708620b8c068c21505d1033e1fd89db07ad02ae389872c8127276c224404d81522e7c5ce847108fe2b7c026837307022e5c0558603164e212435681f90fd61f24044809f0b1a2a9c41a405d918a03ba02bc61d0da901365cb8b9d0c0602a45938849082a206402680cf08fe11f43f685ef00ae2a541eb83fb173a2c9c3d581f904bd015e424881c809b033c0548107173e2e7423d847f08fa10042338319009a043c5cc8b9709fe180c42483cf082a1be443787df10420f541eb83fb0732015c2908525071e27ec5cc886f00ba2b7c118853b095e024c35485c10429024e2578b9908fa2b7c2bc80d10b761f54121876b020a1c4c049833f05c617e4173410f88f611f420084670632033c0548107173e2e7423f82350bb20f541eb89fb07f60e6450785a3118a08c456f8a730e2a211455389150b76170410a885c820f11fc23e83450bb20f52055c0cf173a11c423f847d172e180c59388490f26206420a833301561dc41fd83d8815721245ce8b270c0611fc23889db0ee102a65ce8b9f01560e04054810f172d02c63128862815f08a42ff82dc81572e7408380a90162077c5cf80cf08f611fc23e8adf0802119c19c8319141e02ac326864f10560f541eb89fb07f60e6412080af0fde0d8a1f6c5c10d3d0d8e2dd88268673193c402410781522e7c5ce810707022e5c08dc0ab0c9a1e74189874d05c60ba2083c0a903be2e7423e8235173219343d2821508a502a65cf8b9d08e211fc56f8b97020e02a41b9838103f20fb423f8b9d172e2b7c50787ef164e1ab4067847103f2180c3ca88490fd62e643c9833906660d8c08d43ed941e2c9c3ce879f0fd60b8c34e85b910ba1d3433b84b681532e740838b9703be033c23d847f08fa2b7c20084670152013423d848108fa11fc247805d019e11c43ca8b991092180c0fc87eb0f260ce41998b9302360fb41f040a983be119c5078b9f015e02a225bc5c102b5041e23f8b9d172e2e7c0588603096e0dcc1c081f9164e11c456f8849020e0c841fd86c7103e0b6411488a70dfe1d3419585c10c6d12de5cb81df08fa08d43ca8b9888a71e943d382e30d020c4c17440d387f6276c1ec40af815e23144998231036a0f5406989fb05c61c7410a4359914e286427e42e9914e13f2058c0b1173a2e5c3ce864d042a043e0558a0f0f3a0b8c229861881632e7c058847f173a2e5c1b9838103f212dc238847b090211f42db88c5164e1ab43018a0f03be2b7c3ca879d0f3e21243f58b9901aa043c5c9832b01b604040aa822c81632e74238847b08fe120423e85b703be2e7c0678adf08ce02c4054410f8d3a03340a140a983be10042ec80a907320f5a058c0af070211c423d847f090211f42db8a0f15be1764462886104620f541eb8a690bfe27ec06986d105c60854058854100f60ba2054c8c50bb2077c5cf83d507ae100423389fb07f60c6411886e301521b42067cb9d019e043c1ac8a171626254c5b08b3716190d665c980c70176043c06780c3173a11ec238847f09022b7c5cf8373070208b41ac8b970c062c9c42486bf0d5a20f420a87c910de040404b808917321db40fe864286b3043c5cf8b93018e08b406780c3173a11ec238847f090211f456f85b7141e23145cb8603164e212441e8819082a0d6408085071731043e06780c3172e215408748658f9e050242acb610e81043e0678b9d172e2c9c30180c308f611fc23e874110922d9454a8aa3107a206420a8b9310de02ec3fa8b9907f6203c12f839911560cb408784228e0b24dc382484594ee1c5446288350cf2215442288770ebe0a0c0c889e909062454474821490c70ab42e486948bb324cc2ec47dd80e201dc152416382c61f723d5cb9d11561eaa229c8a71182114a42ec7ef104f1ab4325478b914e0b623c1c7830f16050a31bc0f10c6d033e06787a1172d033e0678b9d164e2e5a067c47d08fe11ec5cf80cf070221740ef846708022e745cb86031266) (q (ReplayFast.packedGroup 6 0x395c0e18fb704dd1fce308855c8fa71f4c22546f1864a2d9402480bb0b1a23141f78559172a2b7c2f4832707b21ba44fd8aaf173a1c1c3f7822913322e5c33bcb9d04fe2c9c17187ab0c22050a2c6c04907de2e54175833b064d0c965ca86ed0092010456f858d0b8e2e72024c3250092283c5ce4325973e2cdc5b082d5173903be3f9832480933b5c6e0817d02f6130442687490d96210c70e84cb1c9e1ccc26c8dd3070e2e4456f80491a9e16b470c87d11cb61cd430f86f116c215644189019173a03bc17c8aaf01a21c5433b818e81df0b2c3278f6701863b5c7e683c91fde06cc0778f3d1e4e38943b78e5703863edc13746f180922e745c88649032a09fc5cb4677946e10ba2b0c3730ae101260248b9c820f1bc43b7404997222e5456f80490bb223142b08b5316b615645c98b97109203341f88677172227841f88b97164e21243018b93118a17641b989630fea0be455785b9043a041a33bc31b155e08742dc89e107e22e5c59386030fde08a4083456197222b7c55488e911c614945cb421d8ac2158c04a846c820f2ad43748b97109223143f7881b109223145978bab10d220f43cf874d0f8a17041f4891502b6087418f898f0cee03f4493810690371a845398143050628dc404832a819b2e5c5938b911092180c3f7816b07ee2004048837307ce08a43fa897705f222ac5578143147e0334195431b8fd609fc4248603118a1fbc17c88e311d20b8c193874d0aba184441e814310d21c1c18d898f14e5012656f881b103a15645ca8049172d208e34388219eb6207e79e8f4480930124175880107e20cec1934801972205ac1fb809110010126175837307ce1fd4024481d95be2aa44718adf103a2e5a1a8c2eb06a120765548b9111d2149240dc5d91721112e114851b0896050a40cc5610ac60254113480580f6035a400cb2710b906ce1b981b28fd72c9c35644138826070a0b5c16b17211b4e3ca86d28fc3146c53943d193de15b2194c3d106511f6656f8aa90dda0be4190435186e60f9c1a845b78fc21f6407943e387c616dc2f4431b94ee0a0c0c889e105b908d671c8e3b063608d2316cb410ad208a431644659f9a2e747db82cb08c91f764d284448f9f0ab420d47b389221e8e24082ac8f2727bc38f461b8c463832024c2eb06e60f9c30d8049064d1e0e1b9861a8ddb1ba43768771941e2e7239bc8ed0b71112e45e88ab0895115e38c8456835f06bc5de81ac8e433c2c428471d93c20fda385ce0d172e12a40f28eff1e021c9449386588deb197435d46439dbe190a378c6a91c8515c61f383dc8097012c18f4005855a00142b881ec8dc735940988d6283d337946f3845b03d217d2370c10108511b5639b85dc83bb212430c87ca80db04940ee806c826b06f432c85990c4504ce6b1813302691b4e424883c8d831b5409f46bf8da62e5a354c3cb1c491a9e507874684d338e471d826910c91a8653d88bb14e514a6294832e8c0f01e403880770c0d189e7128e430e46189c32c44a5837a1294136ce391c7619641368269078915be558856f0b8d1a765b2869991ca171a34bc2951fad1a060de84810a76129233cc481076d085e3cb82168b5b34dc6e085ad055a0014390465b88b617d232aceff1e021c943e946278b320ab2064c0c90891133e42884cf0c4d190e779858a8c77171c5ce4637829a050230acf5f1e621ac47a282030d1608122fcce5b0e6917be3ca8849107117a602082748ba337bc42145c7955a31b455445b78dd21b8455845ad9a6e2e446e08b95055a1a5422d836482530d2c094459b878e379a2c6c2f904e9162e78488508adf0be437482748abf0e1c156447f9e1a139441d869b1e6a13cc7a4847e8a830ab470c453b855a124228bc7a30951141e25387390951134e3028ab089873b84779448f9e12214479844819bca379c0f6814b0f0511fe32a84b488f721bc33c44719e8a1a2a234ce5703850f061568e191c5904d609a8ba886530f04190432786522f0c193446589e6194c2b784b4883321bc2d64385809a2e4423f838503f22e521c2c04d17222e5c1c28b9c871f24c42af438588e211fc1f7853f0642122436c42178e2e1a82029c0530172085a1b8c03504590dae378870b085d0ae65978a7285472c642e3400f806e003a14eca2116c22cdc31d404980be012c199804909860dac20c84d284fb129c254427587de0c8212ec8ab149d045e08b8b9282f327ec412405587b20a74363404d809a2e54427805503be2e5c3018b9d02372e5c593837080ab11f402a8179173e19345cb8603009a2e54427847b02360e0449a821508021d3437a8800823701540268b95109e046c5ce423f9c721f3c71d411b972e180c59387010236105210cc715047d05fe43b800882f32e7402a8adf009a2e545b086150c92213c3268abb0a2e238c10c82e304ea0a8c2e8875302f101560268b9500aa213c5b088350f660ae456f82e3046605fc28b8b9c84332b7c5528a971045035677f85431e0103065ca8abb0d8101560268b95109e11c45cb804d172a11fc02a83fb0d4e174c5ce4055809a2e545cb860300aa2e641c78b9c80ab01345ca847108f62e5c30180d503be20642ec8b9f08fe120423e8adf17ee07f43f680c1154e2d4c54a8b5b1726067c188822904ba08641c0837306fa08b440183ff00aa1efc34b4219972e) (ReplayFast.packedGroup 6 0x2e541c386230c1a385c2fc8e2d0c3e189c77b846909b61cf476f829b0cee3bcc2728f491ebe1ac410183611e623d147ad8687040910f604d843c83d3060c2828101082a0cac3cf83430e520b8c3ba83590b6a1d3209ace0d172e3bac76b8dc103d2129c09a879a86c33bac76b858b0f4e3bfc780849106c21e8a317c34705ce118417187f906b204fc26b81d1045222e4455897713c21afc3e3862e84b33cf477b84db0536139434d8edf06be3bcc33b8f491ebe1ac4329826f1e62162c7808a0f0e322d0446285730b6223e453e8258895321bc02b80ab0da60b8c1ac8618814316ec05087690e261dd21ddceeb06be3bcc33b8f491ebe1ac432985dd1f821a1c7ad8f451e62162c32a861704e5064e7758ed70bf2187c77b84db0536139434d84691dbe0d7c77986771e923d7c35886530bba3f043438f5b1e8a3cc42c587211dfe3c0439284a7124e0d840c98680812302445c9433385d61e0c1f38332812301242b781dd172a12a42288b6105d62b7c0488b9110de0eec06186d3172d0eee204878305d61b543858b9681232e640ba809107760cec1934091972210243c184f10d5a0bac25f86d5172e180c42482d905ce229c30c816b07ee02443258803105a20143a6470b90de2c9c30180ab04821b4a254cb650add07a676b8dc1172a12a40f4870a88fb3bdc78684e309ca11f230ac51b0b610dc605d837107ad15be5ca861500822b7c507856e829f0d5c0a742e7972e1e7417347a78b161c8439284a70cb21e6a30acb9115be2e5c30188490b8e238c474874d0a4a0b9c30c447d9de619dc2c58f490c29077623e81dc87432d04462870887332e441cc83a10a1e049c07546ed9e963d7a2d3c8790b4d1b765cc80db027a18ee0ff8722829f1b740a7447b8f2a11ea155c5c70ade23a418941dd95be2e542ac863b05f207745c886ed0bd1079e0f382aa8f2f2e641ff8171049d07765cb8adf03ba2e72391cb990532088a002ce251732189c002872283bb180c42485590b8e23a4471874d05ce077239ac64f11de23b4292473380e601ac32540578c92015a2cdc59b1bc91bc620486e1845a070236ac3f101a60cce199832684df40642ee826f1f810ade1be82b68d9b050c11484468d971ba43a28b9c8d4b2e6c3dc87f089af1934030885887572e6c1fc83aa84ef276c13b400d80260054006436b944a1e741b541f389ae07ca341c73303e5136626b84d884f31ccc26c41ef84f207ba0eac27903a9138e41d84e28cfb20ec79b467790763cd20ddc1bb109905ee0bd884c8c7f397439a46239be2210a12fc7b904bd0ce6061833885d324d4174423380c608ca2bec64f0af9186e03087c48b4714cc2d145e780e61a922dfc0610b7d1636008867c816b007c05a4217942a085a055c7970155003e05c800e891b12345ce44c19e621ac47a286531eb61b5222bc6e10c2506f630d81bc87c71704437857286a30dcc3a7419b97321e9c30e886f04e504c65c981250c7d013e0278131033501260248a0f17390b561498834809301245cf8b3716c20b545ce40db85ee036a173c2e7172d0cf60fe81ff0bd90cd64fd856c863718742ae426f90421a1a128c9e30cfd090e0c78a7316860cd210ec185030604f20d5c623037904de12882550e36168a08cc2eb07de1eec609878881b7061406d40ef81de2e42066cb930d060462024cb97172a03340208adf03860fbc3ec8b5b026e231402481bf038e06ac2ac83ef118a0be45498327173a1fbc5c980bb07b227ec38382290cee08f20d5caaf0dd20c7c3f18b9d0dd20c7c0d586290fde2c9c2dc87d30c02032c1a8879f0e9a24ac3e241c396ca23945544137867a0cec1f78326819b2e5c5ce8b911092180c18d8b9500922b7c5578aa9026e2d945ad855904862e4c46281bf038e1fbc2dc827f0c32070c10e80cd13c20d4402283e9044e1d34137883c86a32c9c3748629063e0cac3e9880910221812121c6e905d61b341a8833b008a0c9c1f88b97172205ac1218b9c86372e44471831b0c322e7413f8b9686372e741f18b9515be2e5c3f788e311d22e442ec88c505f209fc42481c30e9a0b8c5c983270f961fcc3fa87d306e61c1c40089f713c60c6a1f1c2f917222e5419d832707e20f9c1f18b9d04862e5a1f1c2f906760c9c56f8b9d03862e5a192cb99168221bc22b425390de1e5441f402584960094129417f967a05fa13bc3f104ee034a137c8770ec20b4c0c741c387e20f9c4004049972a2b7c02483e30386283c5ce41c3973a2e5c56f87ef0596163402e8e25118a0c941378e4f105e20a441880c300922d941f78b61203215645ad8b950082374c76b8fcd079237040be817b109a130413f8b271726353c378810305f23cf43658387155e179c2dc88430dd208a470e860d063e132c26b8e5b0fa6136439a80770c02187c0e180a7132a08f459789fb13d218140e0880906e61f3451f844287c72e7c5b08a2107c509be1378a0f173909be024832516ca0fbc5b090190ab22e540208dd31dae37040be817b109a130456f858d1726231405d8e4f0de20be455786e91a9e0c7c08187e30d960e1c4218e1d09961ccc26c805d0c1a396c39a861f1e7a2e7402e8e251f9a1fbc3e98b9700ee16e416588c5079209fc0e1879f0fe5070e7b38ed71fde04fc2e087c5122a0d844fd848103820ab41b9876f1e4e))) (q (ReplayFast.packedGroup 6 0x2d8476b83c900923fbc6e0817d02f6002c0068d390e920f0c0738b991c4a14cc0d28f2700a207845f380db0ba21c8c1278b971c1a393c70e860d0a06385c2fc84cb09b238b430f8ef71f6e136c39e829b0cee13947a4869b1ebe1ac4329826f1e6237043a483c3172a07842e88e251c2e38b45cc80e908d200143be40e982ea08b45ca81830c2604045938eeb1dae370476f8ef3141e065c3be836080a301242288ed71b8205f40bd800b0e920f0c6e983870c46387426580e70c1a13640248b990a6638940ee856f16ca024479e81191dd62d8480c8f67172a0f247f78175023e0dcc1bf8f271c9e17e430f8ef709b60a6c2728b971c1a385c716873d0cee3d247af86b1040601442f68171049e00142348edf01d1014605d839500a2117c12741a581760dcc3a7831700be04120c9c58b06c2249c78040e99dd63bcc102847d0d0e3bfc7808f5b124e3d141b08f3081cf012422880910ade2d945ca81dd00820fbc025800d0092039c25e8be7032614cc14c8b61023e036c0ba822d030610fc07482f901f104ae095830681f32b7c46282410d961f8c18f40e981760fbc02085e907b2126c0d280e901f2049c0288256832700345ca80e7009207742b7809107de01040258fef1c1a370469c874907862e540f085d11c2e2e5c3348ed702fa05ec0058e1b099638cc1df84d9097a2d9479e811901763d9c5b0877d10de3b5c31f861f1dd63bdc26d8e23172e0f2c3ca8e0d20320f241568491092e3b7c0e883731e4e3edc727819283a340641e48467080208c42aa85490caa11f479381058a260e62073cdc102fa05ec0058e0d1c36132c5cb8795164e1d241e180910ade2d9408c81dd07de02ec76b8adf00922e546e9886f070e188c70b8e33077e13640738a27086a03ec05082f905ee17b41ac86f7045a051c03a83db0d3e02344fd85c10a3e07442bc40e79dae37040be817b0016383470d84cb001a1d241e18dd3070e188c70b8e33077e13645cb886f03ba15bc5b2809102323bac2e18b611ece0f2456f80491fde2e54082817506e63c9c72785f90c3e039c17c86f703d2078c6a741e98836041c2348fb704b1039e5cb80ab16ca0fbc05d8adf0bd20f644fd872701ce0b8c365410590de2e5c3ca8b6507de3cf408c80bb16c240647b383c915be3fbc711866901360be437b82b706e6393c06840a1972e1e545b283ef01760f5c1ec80a113f61c9c07340fb90de2e5c3ca8b2716ca04641f780bb16c240645ad804107922b7c71185930cd2026c17c82f70bda0d6437b8aaf045a051c114849d156a0f6c34f831f13f6170430d87270a9e15e4082892b0ad22cc430083cf01f6111a0e8c7e90ed1039e4378b970f2a2c9c2fd861d0aba20a40e885b70b761da2068cf271c1a3edc0c9409b9c1a3cf408c80bb1ece3fbc2bb8f271f6e393c0c9404b8932012a006c0910ade2d9408c8b5316c22d6c56f804903ba2e545cb8b271092180c1998b990a6600345f380db0e46093c173850302ea0dcc11687eb03d100360248b9503ba15bc0488b9706662e64299860310922c9c5b2811901762d4c5b08b5b001a052421a817102ea047c127837300a21fac1ca82f906b212a4079832b0dfe18643cf874d09ae17041af400d80922e540ee8adf0ade02445cb8333173214cc3018849164e2d945b082e701ce289c227800d06fe08b42f681450bd21ba455788e305c618643a6855d0b4e20f2006cb99023202ec1f78041067e0f5c1ed8359155e03442f689fb093a051c111809b063e04fc43c800d071e170406b835e81cf2e6429983ef023202ec56f8175023e0dcc1bf85ed0bd2039c1ec849b00be1314264830d0a42014422f824e8953182c1a18562872b0fbc56f85e901ce0f6424d805f0a4213141ca852686bf14f4344822a86672d4c5ad87950c5d0a9e08183868143046443780a107de02ec1bf822d0bda05142f483d906261ba44fd8aaf05c61c4c21787690de6240415342b787b605d423389fb0b2608c42bc4241941e1c645a088c50b6213f428d41359e1a19da048c56f009207745ca8b910122077c5b284a9173207f419e8b97164e180c42482e708c2105409a8be717262e4430180db0c4e1b7411680010d021fd209acb91012212a45cc8b970c06077c5938849082a1184173833d03fa15bc5b2804903ba2e545c98627026a1024120843309f21f92120cb910c062c9c19982b70fd60ffc36a824104bd04d676b80910952393c6e08d370e920f0c6e983870c4638945c88b971092077c2b78d4f0b5a1dbc2348edf1dd63bcc0be817b1c1a386c30685f90c3e0d7c00584cb04f23be426d84e30922180c59380e316c240645b28f6707923fbc0ee8f270fd619dc1b281350f4e139c7998f4b09723d7c7ad86b10d0e080c14a85dd1f86192c0fd46818c320fc4352464b9e7a12aa254cb9109522e5a317c057172e2c9c30188490c5d189e1b9850587ce1fd2048c091172513c61168174812301242288091172215bc0248fef03ba13c45c8856f16b62d4c02b8b97164e180c42487950c5d13c65cc84f116ca2d6c5b08b531ece40640ba837306fa3c9c3568f3d1c9e2e545cc8b91172e212430182e709e214cc3138dd317ce071c12786dd0a0a040420a832b0f3e0d0c39482e30ac5189e76b8dc102fa05ec0058e0d1c36132c13c8b971c4a3bac3a483c30792) (q (ReplayFast.packedGroup 6 0x31bc2f5407d8f422c5420f407580fa01d22dccfe71fae194c35885b7903e3d821acc359172d16b65618b9c8b4f0c6458a880e8abf374c5ca8dbf07e6157a2cbc9ab135e2eaa298ca0f0a61160e56d8708843f1ec410f4579820e11a212dc9ef04b515be7ae8686839b1e8431940ef839a03ba2b1c4950032006c3db41d997220764280821b0913021407542ff85fe1222135cb150ac502d605a826504d62ea22b1c9490c55157643488770321152638d876c8a8f032c2c181428a7b2d8c5cf855916c6203a29cc293108e212436b8b948a632b3c3a3452f9c2e1834719859682e32b6c0b845279722180c4ed823683e327bc47288c51229009e5ca8b910082009c29c41078e920e8c6ed85d11c3207c40838b9688773f9c1cb843a8a430fac0fb41d38f3e074a0fcc3b703f106ae71281aa835f06bc5ca4505881a100c0ed44d59726353c2e1862488770a842eb82870776064a1fdc61103a50fd61fa85ce83db07b41f98b9486eb276433f42818a6e1254245411f8602047a0c6c3fb0fe902e605c843a823f2e7455d8b9d172e047c5cf87a1108e0dd45938701031a285c26a8404823f2e742828abb087210dc60c8a2717262e745cb8b270e020b5c453811f0e9a051428f845f1739047e5ce8b97164e289c38082d7114e10e421b8c191726211c0c680cb0502061c08f883504fe191a28fc22d079d14162828a0f173914165ce8abb173a2e5c593870105ae229c291832f1726211c0c6855702c21784065879d0f3e1d342ef8b9102322b3c1ea42818aea0a0227ec8a70a5d0a7e5ce8abb141e0a7a27cc29b09c90946560825089b30fbc11681f6899b296c36842cd859a0d2c1a444c58a02075a244c56b0279109607b81dd0a8d104605f83d686b317ec08d42c1908e1c04213429f973a1bf453e832e838b14c420881c48363284c0d8418d831a2d845cf418d96ca2e4c20483010776131421b8439173a0ffc1e78773031a08b455d81450e5e12242668b91109e034c160811f154e0d6414f8424898b131408c8b92898b2e745c8830107762a9c0b084c4899b04645c944c9968213f2262c5b9098911ae5cb86fb084e03c423544c5972e180c423811b0d461d32140cb9d0a3610a43d582808983177c09f44bd8bc210a21eac6bb07a912a65cf87a1074b2c641d2449d973e1ea435b42218532088224dcb9f0f421ae2131c2630bb512663d08704892f1974330424b97320a64125445f96ca117a23ecb27036d0efe5b286bb13a500f62ab803d08720efa22fc8e50d1911661418a7487170e741c5840084972e642998173049511465cc85330c1d113e42384138e9a20d20b0c49502c1101e5c981230d1d0f3e20487e4877f02fc11743bb8ab22d845cf43a5880e31cc2024399964e1be430188490f850e565c9812302390e3e424864f106906fe0df8b96870b390c31f43638e2e1bbc51b8a7486c31ba43b88aae86bf29cc6248a6e832f01bc37f819681f7283c07d4347972234e43be4345842e1aec2e3433f9e1a138a199c79b07962e5a186c9230f8d0ba602681a517210b0e1f787f4856f186436942ad80d60b22148ca31147e2aba144c5ff0d99083e107850484b321bc12c41ef8c321d02046c08d0cd5072e0f781ca84df265c62b899484b321243ef425783be1e8423340e381c62e5a126cb9910de1e540684241801a2e72102c053045d04ce0998d6483f3125c354841283ef02ec32841e98d563bda03ac1ff00e9038e301884901c50566148815881a32e6438687fb01a1078e13f813e83bb30d414441d587fe19420e8c5ff0fb9071e6b282c31ac500361c2800c837f180c424866a81cb0d1c28f8293011a039201dc03b028106c64538634834b0bd40fc41978f2a15a43e6419383aa07da0b8c7190741047e1ff80390de103ee1b1860681f31e8442483a481d31e54437883c81cf22f43844005800a214a068c289186a1522050c66908d1026e3bf87811755024622c845108cd017e60b840080a30bac328400d801a2e4a025cb970f3a21241a2404994320ba2006cb95012201041f7804b0ade2d8480c8b651ece3b5c1e48fef03ba37040be817b001602ec08c8eeb1e7a0034028800d0ade2d9404883ef15be07745ca804903fa0cf41b880a080933b5c0ee856f16c200345ca804901b62e5c1e58e231b8205f40bd8e0d1c3638c472381e103be02445b281190e920f0c2e88e170cd218fc30f800b099a13647758ef709b62c9c1f78f3d017640647b3804107923fbc0e381bf10de017c1b9822d1e4e00ac14d8e4f0362139423482931dbe0d1c7db869b0775017e020833f01f101465cc8e2503fa0cf47278b971c1a17a4193857701520f641b88e1b09363c9c02f8dd3099638c47db824d1bb609e472385f90c3e3bdc26d829b09ca1a6c02883870206353a028ceeb1dee3b5c3118e171c5a390c39e84690cee3b7c7a48ef31ebe064c26040499c460034048856f16a62d845ad8b651dae01240ee8dc102fa05ec0058b951ba621bc6ed805103be18ba028c749070e188c70e84cb1c62165c26c8051144e10d47068e1701f5014676b8e231c62165c26c81df15be164c1f78f3d023202ec020804b20323d9c1e48fef172e383470b866901360be437b8e4f01a20dcc3a789fb00be15e408285bc801b07742b78b6501220fbc79e81191dd62e54020804b1ece) (ReplayFast.packedGroup 6 0x2e4c6a785c300610e2e35d8ab283570edc0d543339dd63bcc267430786021e2210fc2eb0ac107361f782f507b102f635f80bc815b2e740e6821f173602b45c9421f853a2e5a056cb370c5602b45cb41cd966e28845b08acd0d0a1a045ce821f0106073210fc715043e28dc2d841ab866606aa0e6cb9d039a2e5a11dc5cd0dc60f141b240ad8cba197c11d8b6304fe02b40e642bd8aae0eec254421b808609d20dfc32d0e960fd41ef4179857e069201dcb95057a125401d40cf973a2c9c378408d8e462e7a015c2f5172e2c9c0808189092a1d441d08149031204045cb8b27092a1d440ab802b118a155c54b829d15220ba40248a9507160afc2f3808d0aae2e4c0618b9717b202ec5c8863d0bb220d43a6863504521d5c1c082a8811b2e4c0468b970aae05e45c888490c32180c0678834811b2e640df8b910e2e0fbc10d8307011a03aa1d0c40f057e0ba2067c74d019e18d4392417997262b7c24a871700820fbc10d832306760d6c48d8179123d05be0b7843f0e360e8235fc6bf1229111e30087fd134a111a267c4cf0b151a46472894d06e61a444e947218e9a0d62253c58b0e421f6c25343bd87de07da033c06900c2019c32383bc8bbb283c1a0415194ee054203ecb3700f913de58a805e875f3edc7e084f7077617721d6c3af075a076a3a8c2f50aae122a31ac5a10c691d1e5c8864f02d51d0603a82de8e7b2d0c59b828a8ceb35946b185cd0cea1ce239ac0790e511cce15f84fe89372e7c49b849a8e5f14b4215872785f2189a392c22905511c8e21686a88877194c21d42e5973214cc172471f87de0bac3c44717808212541f782f5008d1c4e6e983f30ded1c3629785f881272e4432780928e170c5c60c8246880314240ba40cf97360e046318401019e0cb22afc2bf05d102c6058849082bb157c0ae4645918a2b6c38f45978b2e3d4226ec8c50c89136e26d84dd0fb63bda384c52f1c19039e5a080e70d6d0e1e3a48386832f21243018b27032d1b8606d86e0815721bc05582b6871f2d941c7411780b6102408b45ef8c9e17ba382c64f0e8111fe30f84df1dee0a6c23f4005800a11a237ec741172d18de2e686e30c6e0d9237dcb650d091bde6ed85d08de7393c2fc442388462e7219bc2fb01bd083619b8322804f2e540138183030a0832049c0931721103e2078b9c8de32e7450984ba8ddf29b46388a6a81ef2e7437f80f7101a201c30284288d332b5434c46d585be0582366c2bb0a7d1b1656786c486bf146c1af46cb95762ac2363c2f905da171a0d3c101034d102e2058b9e8d7f023c48f46b99092182235bc1430ad2185c3fb4213959e084a35ac72906551aa65cf8533051513c62788b9e88eb1d9c3b1818e864311d419046a58fde050a325c6e9093a0c82215c8e50c95108e2118c4308551a8638087508cc319845cf45978b2e3d4a34fcacf0fdd070e56681c28d0b2b3c55442198f3a289410c462f91de056a256c42d09590d665cb884706b1142e3d789ef122903c65a18b370a162e7a070c0e101e21f321e3cde71bca38e471d823f10260f1a01fc49505da00fa001c0030f3516be779858b0c5e3c02001c23f000510ee7eb84f50875096e470825a88c721243a687ca877b21bc342418b83160bec2d740b388c602cc1de4003879619645cc80030f1e050234acb9d141e19ba347c617134a2672340ca21159e2ac233fcacd05c62aba335c13f117e1dea334c1df0f4205d2330ca170cc1164e56686a0895b12542564273973209cc30b8b410e32164c0af81430a3622f453a44ad85da12b2330cb15060512261f5848886130bd41404035861200d2304cb970bfa182232bc4390459192e5b2852c8a472e743808abb0a450a3e472828e83432b3c0d046358b6a056a2dcc11f02c22e5225acf311e9613ac34d84f30b7212d2319ca21159a2aa220bca21159a2aa2205cb370816313c20b462f8b161e9c4938efe8093238c024405f973e017c18b462186e614822f5cb9b1722193c4ed88490c0617ac1fb44899722086c244814081631d24058457b8af61a545ca46138d8e0afc19045798b862e4a144c07700d601cc14444ff85da1eb20ddc1bb1bca05ec0be8dc11b7e2fbc6f343998f3a0e621b1ca1506c513663df86a483f307e45cb43d585d61362109cb6507a9039627f80e4826f084c09b41078c42041a2b5c6210af111ae2358b94832f01e40cb44d798c21cd2212c06509ad0b864f782e087fb0374212416185da05821b0c49506c105661fe8158863724e418d41d183a22e6a12cc79504b105fe56c817e883b01dc399429d926e0a72202c43503fa184a145cb9f0516119a181cb9f083a31a4202407586f601d20eecb9903ba118a02cc30300b1094642f825089df0eec2774305860a15aa02bc93900ad05760ae8f508817102c5cf462b8aae0bd4313401d803a00640f6460f8046007c0f645ff8a36050c45e86408be3285c35a43fb8be20fea2f5c0c90ffd069e0d38b948803077c18c8af5080108061008f5b1eba0f2479484aa8b4f2e5c3a685a7082908c60ef823115ee119a2afc14d056902c6058855e8bd31e8442a45e1860216f2170c9fb05c21e320aecf53076a05722efc7a1162a10722edc4950cad175e566867b0385173e41b8c4d106516f61f58784893b2aec0208b9486172e54427830a883f2e7c5b18949093a))))) (q (q (q (ReplayFast.packedGroup 6 0x180c4248b9d019e2c9c024874d028a16d45c9824f0442140c354818109e21ab40c187290fce101207fc765109220f200bc0ff0c9a192415880171732193c5c980c30eca1e540978b410aaa2e6c1b981b30382087c17c89fb0ada23140478143021a1b1207fc0170eca2e643ca88491079005e5cd85050c12017429987a117360dcc0ef8669086a1e543cf879d07ce03fc00b8b9281ff2e7402f8319144e2e5455d86950e0210a42608a5701fe0c82304c37300ba14143348a27051a1e7c3ce8b650d761a12282c50500ba0dcc29980ad173a283c5c9864f018621241f381b30382087c17c833d13f61aa42b688c5159a10d40478321002e2d04304863f8a361b12282c765109220f2048c17306e6171402f80910a1e075c2828b928c5b1f3c1e94607894e3cc22e9cddb0e6904be5cc8b41025d151e5b0866085ff01d417f405d909201743cf87650c9220f2276ce250d7111fe5a089950c5a08a438887f680bb01745cd8b9d0092078a06ec8c5159a29cc06e81b482ab00ac0aa40cf972a2aec38080cf0981035639186350bf211fa02ec84900ba1e7c32487651079017606a84ed0c9a0ac402e44ed81aa1d9436940d58eca174c06a864d05621d94424854709da0b8c5c9863f0a8e0eec315852c8ba72e7c3d086e689db1e742764547972618fc0618acd0c561cc42a388311551151e31f8b930c56030c10f8acd0e622e641f3837307ae0cf442488c5038227ec35f8b9d155e0dcc3b1854681ab1d9442480d5173e1e845b0883e86432e743b78849172a19bc2e98467057e011417a83208333077c41e40d58eca2124138863f01aa18ac5c940d58b762b34303879d173a283c7db87a10efe2b3417187411c9e283c5578abb1b8205f42bd8ab905963fbc80c8eeb1e7a18fc7b38ed71f9a212428d8a37146629e453e8a7b0bfa0ad432c878116b6078c6a78049020638341958f290d02385c40480d503311e06507852c8eff1d8c0c746078eca212441e4547941e2b3430385a3031e1dbc51b8546862f13840ed852b062d078e2e081e28ebb2d8420b47418c7e0bac3138b928dfb146c12146dd968602f231fcb650eca193c2e744b580a61d02229c7a116c609aa213c75d084d112e2a0863e841f2e7c216855709e104ee09d845282432e4c05d8120802f2e640b986dd01b6005600b80150bda083a1abc58b0cf90c360618834843f102410f4197832e180c424835701e60c34225444986721122237cfcd20323b5c76f8f3d1e5211bc7a484eb1f6e1a6c25a84650b161ac418e83b51ebd18fe7128e2d0dfa18fa0eac3e705d60752355c1350d563c9c2c586271de60bac775477d9dbe11ba224c18d08911ae62a086b887630ec40f6477b857e1dec39245898b121f822efc0890bbd1dee2f382288de302b43e542a396c224dc151446f8de211ba37ece0d0a7512d679484b48127010402280928bbf021c113445d973e28442ef41a78dc609b2090cb930132048c0904169972e2c9c0798169034e1172348c9ef0d210d760ef86fc80cb018c032835c8eeb09fc0f7405186e60f9c028423f84fa1e3c11f831c8d7338b41e9443b9e92139c7af869b0d6210ea110c221173107c656681f08d4f3b7c35340558ee601521abc6b9172d09ee1ab827a8ee31e545cb400995962cf400443a99dc20ea2389c11f00b22e522e6c4910a7617342cd44f7863213da28cc519173d0b3625f805b08120b32385c2f505851b9624a87508cef0f0c3898dc08c47374c385446f826a19dc3ed8ef282632e4c2048130888f1c045ce43c38786174431186e5070d0f664fd846f18260f621e9ce0d0ee22e5a095cb970f2a0f4c09584468ee31cec23483cb1c4a14ea0d3c293034d119e2338b9d144e0d0205fc2f5173a283c2f6814705e202fc17b822d05d60be41f7852d0856172c1ed89fb04722e4c2e0807517362e5c02481e28edf0c6458a83168ed3182c405881512462eaa3a5cb430a6629ca365c3bb0aae1b2a3a4ca7d0a3608a4300872488d702b439f40cb88d6032c12ec1430a36097239ac5d10baa040a392cb9b164e110a172c1fd05c90d7630c884f06b90b061608b948e471a043064715852620d2361cfb709723d84361871488e3162c3298f3108e20eba186c30d0ad11c5635886530d0e0eba386c2f907de23943fa41038206174431186e5054d1c2e1e28ddb0c461c4c6e082a6898f19ac2a083f31b8112a626384a88da3073431589fb0da22e6a31ac57b0d02132c306863480630f1401846779e1e19da33ecf0f0cf9138e78784e28d573c3433e44db8d56136a378c6ab1df1187e30f84da8d4f187c77c463f9c8a18fa234ce4508d106ee0dd8e1a8d0706ec70e400b8376002a0bdc17b1c351a060bd8e1c8af705ec005441b8af6106a248c57b092119ae2bd8e1887871d241e143a38e920e8a081c103078518b63fd862c89b31ef426c440188022e7a2f5c5eb172d07e63d7866a820f041c0fc43bd85d60ef230bcacd0d4d045e08b8b928bbf177c5cf442580c610922f8c5f1173d11de49c8476888f185c223465f8e162e7a1fec3fd173106c649a81b086371e6418d463d80de1cd2085c10b0d41081617a855704090f7e76b83de8be32d842f844a9899612a231ac5f90d0512a6386868287bf0f7c0bd83a30206353a1efc00b1c1a386c2658e4f04f10f1608183a28743) (ReplayFast.packedGroup 6 0x7fe5b2869883d301d4124413d80a612d409e815583fa05520f1c3bb0aae11720edc2eb0ae1074e32485be838f35940e382d30571012e42486030092012c07987d7056d06ee187834881ab05f41e187230bf23bac6a78b930af61a042658279022a03542768675039d06d65c889db0e8d061e48b8c5d1235032e2ba80ca8113017404441858016132c70681ba82df24dc15e41598926056209ec07507f20894366813c82d32e7459387ab0a3614a20b2c8ab0659054633a81bc80433f3408a401f84c6081a00cc021003e00645c880bb091104ae6b286df1ac5048650781c8822b136c048829b0875043621a8164820b2b542e340e78f3a0e3a072cee11de6133a068c2d5004d02ce71d863d1c71008e011802106390286035806f0ca901e603b80790ca9006e00c801b063901f65cf8a1100f9024676b877c8113001c02ccb9f0f42151a015cb9f16721172007c3ad0755001e0038b95108e1c0455d8426800f00ac5c88007001e07fc04480590da9022e5cd81db09c2140404283b3074d0226015800f03fa07fc0038b9100820914044805907de08b417e8acd121606d2007cb99000e2e445c98119001e0ef4190837f17361b540734007811600ac00381fd172206bc5c9408f8c2217cc0e9408b81162e6c472802b000e07f45668b910b8a01041b080bf0a22142415d827481172b344728361172200ac00381fd03fe283c2e28b93017e04341f780bb01b60f8446289fb081a1afc14e89330116061c18c817905be122c251880f020a1d2423a408b941e070a044cacd0d39001e00380891736283c5c9862b0e5e2d845cf8b65077623145cc8b41159e022c3d28a251726189c17c8aaf06c62e72045cb5316b623145cc886f16821c640cd8acf05c6022c5118aaf0b6204543b8836901660ff45cb813913d209ea045cb6507762d845cf819b1726189c1b98b9910de04fc2e0823913f61d3c5c882b7172d02265cc8171141e0c64215400797222e641f7804107be023c7b382a320322c9c10b83cb159a3bac50781e10056077c69c83a317260e8405d85d11c9e3cf470680e5024223145a08049079204ac70b80d10caa02843cd84df03d23b84199833f0d5613947a48f5f0d62080c0038f3d1ece3bac18c8fef1dae09f47998f451eb61a1c14a83ae800f205c1528a790112022c2da8007027e18742ca86d113d224144fb8168811f2e445cc8151159a23941b0804107de2e4c048808f07a1054656683190d39048634087090de504361bf822d0bda1442068ce0d17222e4c2e18d4f1c462e6469c84911b820d641f6400f830a003a043cb6510962ae41ba406d87de08b4086402b8b76021c02481e300562e645c980d102a2036c5c880bb010e051c036820505be0552036c087172203445c985c500562e6414c812100da24e4780873911f218444d2823c80db1e7c0a38151008201b414e8a0f1dae3fbc1ac8b9117260f2479e81191dd6393c69c83a30742353c39a87230bf21d6c1ef861f067e13940f08dc1068e13b476f816e835f0fbc05f837082df2e4408c8eeb1de62e6480c8e4f01b60f2479e8f670d56162c7a48f5f0d62080c3b185a308ca389480c81e10a060a2c7068f270a763cc428b86c280db38e471d858704da204c3e9806c805703445c88b93118a2b345078151010e012410b8b41005605bc044808b0b6a001c10a813f0c3a165413789e9120a27dc4d1816882df2e4404380d117260544566802b0092078c3ca88c5063624e430e859508fe241441785c682d31814557402b81b602ec3858205030e195c015816e82a32e5442387011576109a07dcac5156a0542068c5bb01a1039e5b28497159a0d12068c0fb010e039c068808681cf2e4c5078acd0a2a23140f18b9905321e7c0ce865d08ee027428d80e681f72e5442387011576109a073c24b048503465078acd12662d0446289ef0d3a1a3c18c835e81232c9c3ca80e501f615a40a1860102d1021e5cd80e706e60244043808b011e2e441fc80d1172a01045668b93041a0d44386833481cf02440478b9b17222e4c472832107a1034655d8312812302445ca88470e022aec2134091972203440738e4f1ece283c0f082cb1e522e6c1ef8ed71a720e8c5c98d4f0742170c3158119053201d431383510ba238347f78eeb0bda0be4201840d0d0214bc70b8acd03060d842fc85dd02b2187c6e0829b068e106c1e98edf1de606bc17c85e3012106be3ae8b9b02b2060c1b9831708de055c0d7420d92161e0c17581b586c20832073cb9b01a20dcc7b38a0f172201040f083f91e520f7c76b8d3907462e6471187951726353c1d085c30c56046431385d11c1a393c7f78eeb05f23cf4340852f1c2e17e40508acd155e187c76f877d15760a6c7a48dc109d612442d78f310b6e3d14358820301ce40642328fb709ee194c07283af056a1a2a073cb61082d03465c88b93173603440738b65141e1cbc03a8a0f00a60b7c39e8763036903465cc879501a2039e5c98b9b16ca283c39784af01cd0c861b983bc863312bc073c42d044103465cc87650ec61d9c06880e6800f210443387f9000d0c4e42386a08443061c3724025804a1312097c31309f9043605f841081ff2e745ca8abb0e02148c25e40cf85d615f200bc0cf002e2e741cc80490c31033e02e80ff0f2a2e640b985330f3e1e740ef8017053a)) (q (ReplayFast.packedGroup 6 0xa1a036c84702150196327869080a70bac16640518c9a163a025c54b02b100d60328b9080630b945cc402b801e106a010c8e90849005e2e586ce801f0f0c335400993ee2d6c43b8008800f00c402c800702322e4a003c021001e0124003801711d21d343ba4017802e2b342e38007800e02ec5c94007800e00ac17c80590b96189c5c9400780562a4c17c80590b96001c5ad8b53118a2b341f78021164e003c19880531276245c3568b93002e01641f7833106fa008402488e90e9a014400786031092283c01a80db053206bc2848149019619fc0e9809d026e0d0c079402b802e01642e5800716b62d4c4628acd006a0f7c1f780511c9e3d9c010829d2032003c30183c9164e21241658fef0112246c48a8b931a9e27ec4f480bb00560a640d783c5027208d41ed8f271e7a060c0fe868112763edc70686ad0a5e385c2fc806d0f2a012a036ce251c5a1cec08a8fcd080a114408083430655014600b800f00422e6402b82170f2a283c566804905c62abc09f808b157210945ad81968043005c0ff805105f201645cd8373004216f45c94051802e0144507868480a301645cd83eb06e600845b285cb0ace02ec5c94031802e283c0e140218042003c01888e311d21d343ba4031802e283c34280219736008405d8b92804301642e5837307d61b3c0158b92801f0434007802100da01645c982990232045c4e788ed11de02743a685bf04fe1aea016c0310ba1009e5678ab08043008400b805917360dcc1f5800f021a0be45078035172602ec08f8521159a273c47688ef0d961d3402085310dd20342010cb9b0b96003c08683eb16ca0be43c48b92801f003c05d8b92801f005c007829d20320f2459383a3141e01440e48dc107861a0408682f900b20fbc029803500820f7c47188e90e9a23947b388c5159a393c0f08fef068e150479e87d10bf20084028800f002e016401a806d141e072408682f907de2e4c06d804100ea00b4374864b008e009c15d839f03d2076410e80eb035a055c06c402d941e0d52010cf27005a1ba43258323057e179c010813f042a17ec2218707045100b6507835480433edc50782cb0df210bc10b844d09da297c010400f802e016401a806d141e01440e48b9b021a239417c85770aa6153402083ef0ac20dcc02988e311d21d344628b9301b601d4201800f06aa1ba43258027057607a414982d5043a14240a486f1010606b4314813f005a029c052899104222d0c1234051802e00d4036810d05f20fbc474805900a6172c19888e5118a1cc45cd8fb706fe0df410e83c9164e3cf47938b6120322a4c471874d1ece3b5c7278d39141e0b2c0f08fef1726036c0d78509029219fc06583591b8203547e680510496115c04e84cc821b005c0868b65159a171a086c10d00b204645c9410d802e2b3434e8017141e016408685590d0904367b383a3002e283c5668aaf157637041e18681006a0f7c76b88c51dd6048414e9019079201640368e4f059607847f78007122a27ec5c9834701760a6401586e10a820e54793818303fa3cf43e88fb71c1a17e4316861f01223b7c08a829b09ce3d247798fcd0d363d7c08686b1063a11c209cc1031b822aec3a2400f801e2e6a090cb9b002e01640908b931736005c5078059005615643424121941e2e4c37d811f86e60bac2de406d80da2e6410b8059172602ec0658017141e047c0e18b930232016208fc0170116172c00b8a0f159a2abc02c8ab9118a02245cc8b410f2a001c48a89f713d204e41b440cb85f223141f782e300a61652045cacd0b8d02265078ab5158a2aba036c06d1732085c0cd82e280db2e6c5c98017141e0164044806d0ab21a12044cb9b1726005c507805900561564296406d80b20dcc1f582eb03ed00ae4628acd00b2001c015891480a310cc21a806c807b0a6c273400f811613840074035972a005c55d88470e0215d436c81210c2e283c56685cb0bba0204471874d006a0be402c8627172500d65cd8b27006a0dac12e86010f8500d65938b95159a177447186d901021d3417c83ef141e2aec16088470e0215d402c867f042a17ec5c980e1017608a412e8053086100ae4fd89ef06a1005e00b855700b1005e5c98059005601440bc8035164e02ec00b81a507de0bd40208495040a08bc1918089118a04f45078acd00a6245c1f289151262032c01e85e7126626fc2a240cb82aa23940d7405393de0f62028c05900a60bd41f7802b172a047c05d8007118a01441168acd0292032c3cf850b07b20b8c48a40cb972a2aec0158701108e2c9c50780ca80a32e5422f870a80572e6c0158089041a02ec02881f10c5508365cf807d12a6114c385402b8056081618c8058805701645cd8b9508be18aa00bc0170aae016200bcb93005608145cc8017041a08be38985b908720f52102cb99002e00ac1068205172508365cf8b3b093508160158b99041a001c4628b4107de0bd418c8a0f008212541028323159a24cc4f7818712621622106cb99172a00ac22f820480572e645cd802b17260c041f583070c42107a015cb9317322e6c00b802b06e6001c0f8870a802f2e4c5b2855b0e3e156c5cc801716ca081646287950b56001c05d83ef05ea014c11783d90292165456682e31229005e02c8b650ab62e6c1f5830701760dcc2bb800705c208e2003c017000d05ce5cc81730c75) (q (ReplayFast.packedGroup 6 0xe1c1d187230bf23bac3ad813507922e4c6a7823b0b3a0544376818503e600f47b386b104060a7479e8f450d162e7416581170196064c04581971f6e04da0a8ce25091e09240a840d19736034410a827f173903465cd80d1173a0d7e5c8804904fe1862068cb9b1722180c42480d106c600545ce40d197222124471874d107a21e42928a931736353c76b82f906ea0dc479e837d1ba62e4c4628acd053a180c7278f67173a3edc1af82cb04fe04ac064825d04220b9406889fb013a3f3413b803107fd0dd65c8884907761f2c231879d0f3e288c0ca437197262e6c5c8860310920dc45cd8b910c06212417c88e30fea14941fa8a9301920d621b8c363173a00565cd8b91164e012413f86ad0e9a04fc23b814300290dae10b8369836204fa108c5df122e0254108416597362c9c0b24223973223142d886410e36088c13643678b8e2e720b9cb9902e601721b1c8c510310d7e3a68b91173a0a9413f83fb027d0d665cd8b91173a0a94593841c86ab2e445cd860304fe18640418300867f27bc32241219dd634dc1d183c30d02048426f85f90cea003a190ceeb06423b5c2ce431b9dd6130c18d42a38d360a8a15bc08b03262d9c0e540dd81ba02f2106cacf141e083211dcdd3070e07d4276845b1ba634dc1c381f51c4a2e4400284ed04760a8214dc29b09f21df47a88f53076a0ec427642ad8752181a152cb9d141e05a20bbc0cb0d16072c09b8176854715fc358813c82a334dc0728151091d07f6151807303f9039677580e485473c9c5cd868b055a07f677581fc84fb283c0ca413d973a3edc165813c81a334dc1d18dc107861a04068800f0bf207cc7758b951e4e1d6c13e82a30d620a6c101813c84fb370469b83a307861a0400785f91dd61d6c5ca8f2705460adc5cd4205840a0a9413e4003804601e400141ab88960f1c1c240d98eb616741ab80d903561a6c79484f307920cfa0d5c48f065a03ac0d543499346267c33284d286373b5c18d43459ece208c34b43439e52123a071cb2301c50cce7f18332865b3cf419641ab8d3606aa09ec4f3027906ae27981aa867f15fc0d5c0cb0d62064c3da8177832e022a083c10703563b840bb41578746055c0fa43358c460f142e943339fd20d9a052cfe70149065e7f3819681973fbc06540d9867e0362196c4e301b10a6e14d80d88643138c272400f801e1f4218ec5410fa10c6e253867c862f129c79941af8b163cca016c02d035d0c3e2248b90850f1e54143404f809e2e4a136c26d173d038e5a8830e802b038c5cb401180220052016c02d098d07ce0f98120862b17e42548120862710243c1430f93be2ae4210406596ca01941c78699085a19a20b9c17304d90c1e499877286032e6c593878a85fb2e6c5c889db1266193c0648826859f16842d9862e815f02bc5cd41bb897e016c2c682cf037508ee307823a829f267c4f489e1029d07fe49981fe85cb085416cc6190d810a465cd8b2717320604392829106550b565c88b9b0c060b6401a8672831b2e444248b9b0c06118420a85eb031a13620cfcb9517362aec593819e859b229c39241ff830207fc3b9423f956a2b1c1c540cf819e2e42102ceeb037a08fc102425d90ae09720cfcb9b0c06067c188822a857b184c22142b9972a215c35142b78afe03547a88f53076a3d144dc87390b363cc42b58642805b00b40fa42a58c1e196a12ec7790b521a82117cb9f142e24dc28c41f783ee2e7a071cb2701c5069e3888b4114fa2b3450785b081671e3c39d401d9a9e09746e98dc1172a34dc5c8801d02560a2a00ecdc11a9e34dc6e9825d003a1292038ce251a6e37041e18e171c5a2e645ca873b000a02cc0e78071034d00766a78b93003a08ba09ac1350efa008c03c848109d90a8e1d183c30d02003c3e885f90efa04d4124856a8543003c716429590ae1c043e1428b8f360f1c0de41af8c5a0fcc1e38dc1035d0a1e5a0871910de1ada13dcadb118a1fbc3878a270e7a160a13ac50f0a56197a137c86f0bdd099e5c885f704cd09b628186a884c7283c01340eb903e03aa0ffc0c5018e140a0edcb6500c905ee4fd84090179040e17580db0a3d02ce0818e171a6e2e44716873b08d202cc0ff412d8812076a08ec17b01a1013e08e804f028104765c9812d023909766e98b951b820e1c113424b80461eca057c0af0285089e29d85c9044d092601180790901091e77585f90eb6024409a873b016617d2122c9f702fd03960728f30845f1b8c0d542279a6e2e4429d845b0922173403b8364822b3f0c08a4211813e089a106cabb1561081676b81e483ff0d9424840518b8201420d9c2f5036507f6345856f076a141c25541f796c20c52085cf45021507d61d1867683d3010434941d98d061832015cb931a9e170c01541d3973e25245af8a21081504f63da8fef027907263808abb04b9070e55d8530835f00ac39d415782ae0f0a0cbcfef072d060e5ce8a19097505e6053823c800f001c5ce41598ed224943054131972602ec09841578baa1bda0aacf450142123a016c1030baa00b209ec0cb1fce04f40c9410b8f82042a09ec397011504de7e0810a82433b5c30f411f9eb607d208bc29509e9045614a8fd8821b194c27a410b8ca63f62075cf4b1ec103667a484e881ab3d247b040d18af6132a005c00b0995032e80c84b0814b4064150408ba032) (ReplayFast.packedGroup 6 0x4601a8b91173a00441dd8a0f0c922b34554827f05c500d601a801080371ac47a2810d02ed0046006801106262e4a008cb9d173200345c98627067a0bdc17c88c5159a3bac0088d37074600c47128e4f1ece2e441658a0f01122abc76b8abb15722e546e081e107861c8c2fc81f30eb6006c5b08416803705cc48a89fb13ee27a46a78015046a09b47db8fcd038e3cf40e784ed01b2006c050815d06421a6c09e86b10afe0c6c3cd82271c1900460068011172a2e4c5ce8acf141e1b2c393834080232e745c8800d00222e4c18983bb043e2124277879f0f3a283c0ca4011972200443268649056201441dd819504fe2e72028cb9d0022030c00683e706e62b3c1988ed717263cf46a780ad074600c40fa87231c9e17e40f98eeb1ba62e647b382cb06be17747948dc104760e1c048859d0536054407586b1090a0142008cb9d001a2e4c01a862705f2353c0088f2917322e442f483a3006207d43918e4f0bf207cc7758acf1ba63d9c16585dd1dae37043ad823b070e04d42ce832d02a203ac358848500a3189c19e82f706e63d9c7db813d021a3f34065826d00be064c062843d01160e4c0cb8f3d1ea2042a01acacf07760dd447485c7173900465c886030bd22e4c00488c5159e2e6400683731092189c008809505f20bdc19e836706c22d4c01a85c104661af411c89fb13d2070406283ff04da2e745078b2701121d14028887910d204ec012822280a31dac0288b43165e1cf4286860500661e1c0d640518c820a0c51b80fd065500d6313833d05ee0be44628b9d172217a45678849141e06c413f874d05ca04fc41e814708ee21e413686fc802b004c06286e0801b2e4400680150c9a2124074402597220b4c38e8282802b00345ce8b911736015c10b82e306d5003600a800d077601840318b9d141e0652006cd4f00a22e4c2048b9b002a3b5c5c8864d028a0bac5cc829d0c06393c7b38849173a2c9c15c80350532016c0f0800d1276318c183830f0fea1d5c06280810b4216941fa82bf115604e46e083f7019a00945ce8a0f1722180c039814d00f605a2012c0251f9a06ec2818400804b34dc1d1803104f21c8c2fc861f1a9e2e6c14e83c91e4e2e441b281cf09da1df404e400d9726014401a805b17320a6400a8b91173a0ae45cd8b27141e1024326814505d6025c1f882770fea03141be822d0a1208740b6800d00422e42006c09f0bce0a7c15f800d0d3e016c5cc82990049027e5cc816d17222e6c5ce8b270d5a180c11481430e4a052c15f83270696140419d81d6813b3cf4057409797362e745938b910c0621241fb80c9045606dc0668359029a01ee10386e901dd00d65cd8b9d164e283c0288b93081200540a282eb17322e443018849006a0fc413b87f507020df4356850900f6025c37f869f0a661e5c35a409797222e6c5ce8b2717260144175803507e21fd41c086ad00f63d9c72780151a9e0ae401383c91e4e3cf40a28b9906fa14242048277018a34dc1d181f50e4617e45678dd31dae0a74301884904520d943928625057e0c9c1a5848109da1df40578fcd0a66140c3cb872911d20a4203dc015028a2e645c9805105d62e6c01a83f10fea0df42848f3d1722102413b89e313c2393c69b83a303ea1c8c2fc8acf0c9a353c5ce80271ba62c9c76b829d07923c9c7b38849025616642d985a10c4a11b427686db012e1f5404f877d0eda21dc07d80af0d920b4c0c88bab1f9a054c29988150f2d00d67278d37074607d439185f9159e2e6c5c98b91002a19346a78b9d0572009c6e98b27141e3edc02884091dae051417583531c4a2e6414e83c90c063c9c7b38849006a05ac0648dc1010201ec11d8361155202243be8b53007a1a6c04e893b18c605943ab82bf01de0d2c31b8481037a0ea424786ed0d6204f47e681ff0b1a142204ecb9b045611042ae86ae80a70b345cd40319c1a0472013c3a303ea1c8c2fc86351dae187a00acb9d04fe00545cd8b9d00a22e4c20482eb042a0eec5078b9b17221a140138ab5157200c4061827706a900c61dd8b9b0c0621242928271114e1574392402580a614cc0124015973a01445c98b9b04fe08545678a0f08120bac5cc8b910c062124462804900120d7c3a6813f05b2149400a883d08ee02745a9806f0192053c43c886907e209dc14187f5018e0df428f85090062090a057cfb7007a0a8a04ac5df01920fc43fa82f91236025404f846c80a32b3406883bb00a223a42e38b9c80a32e6c028821504fe2e72028cb93015e0142068c051172623145668b9917362e4407b893b030a051432688e90042170448a89fb13d2261c4c281c1018a2e7400488c5159a2e444248a0f0e8a2ae4068819902ce140c0c041678b261904169828302ce1a920c2cb9b01ee085413f8b9c82cf202414440f780a22e4c057c009118a2b345cd8b910c0621245ce8a0f164e09fc1af818500c223a4010861b0b820ae413e867f122a0fa41b08b5313d202bc37f80f7065502be5c88b9b164e1ab45cc88c50c0602bc11483f10e4a0af415f8a35147e0cf418f874b06b6059c1958159049d06165cd835f04fe01245078009118a2b345c88603109200543a6852500de01ac108814f05ca20f45a9898f01a321a43b0845880a32b3406888e900a20eec2e38b9c80a3393c06888e9172201445ca8f2717363b5c0fa8dd31b82)))) (q (q (ReplayFast.packedGroup 6 0x8e42dd85c1042a020c0208361005e23144fd8b9f159e00cc233875f1686120c395817b15061572019c8c5159e119c0d086dc805f2e740a48215118a15b45678a0f009205c406e874d027e2d0c07885fb0a1a00cc01781a9049e0a4c0ac80f281072b3c5ca85dd1739006601580831726003c1f78b9d0b9e21dc434827f04c6283c00c8ab90692065415f89390bf61e7c3928835073e14e2041c013172602ec007829d173e001c567808305f202fc0a48085077620bc0e0807913f608e408785c1173a08545678a0f0fde01241148179027d021604182f9005604145ce408380262e4c05d800f00560fbc3fa83dd077627ec5ce800904fe098c507810515720654041879f014e1c0c1a4823c80f30cf405f843502e901d65ca8b9d164e1b6455d812f0581011e15e82a901d900ae009800f0056004c2ab870b172500ae5cf8b9302de1c2a009c02b0026003c023806396ca018c2e7886900f2010403a8b9c80f32e540e18b9c80eb2d9401a8933159e14c4593827f141e021c2e386c70dd20d2406c86ba80c719ec4e786fa808f00ac5b2800f0bae173c43488e50bae2d9449989ef07a2274c08989d913aa157409d82ee8057003c0e98b9300262e740148b95005600b201dc08b006f064c1dd81ca805b2e7428a827f12660cfc4f783ef027e17ec17a88c5092a01045ce8b2715b614fc19182bd057e1c1c1148a0f0bcd00ae2ab83bc8047180415e401b891e000c011801a803f3bac76b80071ba6393c0598204803701e433c401380262d9434c8b9c80272e4c00d82ed005601042ed834f069a003c318839f07220e7415d83f9060a14e40098b9f00ea012c28486b301d615440f48127016a0a5c142801e80572e540148b9c80272d8c009401b8056006c5c9402b8856283c5ce401b801e00b45ce851504fe2c9c5cf802b092a010403a801b144e10dc21c82df044a02dc0a2818b066e176c09f85c5057e0e7c2fd819d0bce14e43a68adb13de231407983e50e0e164200dc037077600b401583f9001e14f41ce863105f224cc170801a806f00b401b8b9c805b00ac0078b6300262e4c0078539073e0bd4318402b801e2e545ce851504fe0cfc07240138f4211ac050400f801e004c17587bb1725004e5ce801316ca1a62009c00f1736004c2f08b92805309fc5b2802c80272e4c5cd800f05da00ac5ca8631057601042ed83f900262e7c025856300ea0c1417f85370a1203ac02383bb0aa207a414b8285007618e4042809904ca00a436b826f04a9011e15d8b9f172a0c1428480eb00ea0b7c29b834f069a012c02082ed05021acc2598791071a0e6c06f401f892a0b6c00f81e6805b084c03080690cba113a015cb6500562e7413f879f042500ae4238b9d04fe20d432e82128027114c5ce400f801e00ac5b28f6716c22e7c00383bb15b63bac5cd8f2907be3b5c6e98e4f118a00b417c80bf067a0bdc009826d1726353c5ce827b1f9a05c41a886230bba07644fd8f3d172a37042fc86bf054e187c3ad82b5026a02ba016c2c3172500ae00783bb00561c2c5c9402b96ca003a00dc8c5173a2e7c56d82f305f60b7c284840101e209ec05e401984c6041417c864a801f2e6c05c811d02563d9c0038eeb07f23ca476b8dd31c9e2e747db82cb041a09fc1318105141e2ae455a849d172a37040ca86e905f2238c023879f03de1c0c5c98d4f1a720d1c2e180190c46018c0078f3d1c1a07b418a82450b2e00ac01683b709f202042ce80030d3615fc00d412b8c6623a45ce87a104fe2c54130411d81721a645ce40b9973604745cf80b90235037e05a8285007502e65cd811d173a00de13f80b90f3e00dc5ca81a5057e028a05ccb9f07f202e417a827f15b6211c27d8447106a23144e5865d0c8e142c23c8759034a0b0422a85ad043502e65ca8041034a1c5c24a82bb172a09fc5c9833f0cc602ec03a84790a6e191c0f787150b09028e19f851d03f100de13f879f0f5e313414681df173e155c17a8adb07f22e4c22380bb00ea0f8446289fb0f26245433186bf0e9a1714051847905be037c01b8473017104765cd811d02361e845ce8a11162a0c0a08ec7a104d62e7208dc62b17250426084844482170afc39240fd96a614b207dc689033d03de20c8adb10de057c5a087950e321adc03b8a0f0c29028e39e84dd0b12284c28e80a30b4d03ae13a8b9e81cb1c8409f40e38b02029419982b68113123c03c808881b317ec15e40d59e4e1df42ce8f27173615fc06a81550591034e0fa8dd30c4a0332059cdd301660a2a068cd4f0c46374c26a80cd854217241e040b3816215e2001c48f00060ab2056c3c90dd902865cf893f0749027e42d80e2813b27bc4628b910d7e08442fb87ae812f2e5c5c888570c060ae408d80490e9902565cd8603018618640698300810317e4040408981ca123c125879a80a33c9c0728f4500a1020604880b3048d01ee0b181408017002c0ab868280c70cd4341405f9e7a016202dc57f01d60f241a14059835e03ac7a2820080a33c9c0fe403593e205fa006c00d172d004608b80cb0326022c0cb8fb7026d00365ce8b91001a283c5b284d70d0900360068059173900360288b9d172200d43268649056200340088b930186087c566837307ce005c1dd81c113f6231435f81a716821b1453d828680a32e4423d8010806b2e4400886d310de) (q (ReplayFast.packedGroup 6 0x3ac0948fb7018a09a435982df0a2612840168e0d02663cf4240810703ca006c2bf805f097212ac0f5810d0f6a047c01a402f859e149200bc00d0022058421b8439002e2e4a011cb9500522e72010c02300420eec008800d05da2e445b2802f0186033c19c8b9b07020df41bf8b930056102421c82770502157c0e8402f973a2d9400682ed0042008c0178b9308122e6c4d28b910bfa0eec0088b2700aa031406382df00660e041be828102160ba2019c00d05da0084011802f17262d945c885fd17362694008840907762c9c02a80c5018e0b7c035807700e60a1c5cc8b5b16a62a7455188490fea06fc15782bf05a6013418482d10e96095c3e4402f96ca0044006862b1725008e0088021004600bc5b28033172610245ad8b5317222124037800d153a2a9c5518a951736180c24a83bb05da2e74593827f0362186405580c90bbe2e641f882770fea0314063838106fa1d0c16f822d0a12122c17482bf0552103c211810114ee10fc1638548806700440108b65001a0eec0b084370872040c5c9402f801a2a5401182a5173500b633482310ea900ae00682ed079e147c3a18038804700340088b650c562e4a010c3bb001a2e445ca8aa70042008c006801116ca18ac5c9402397362d9410c80230c92193403a861880472e4c5cd8b9500222e4442b85fd0432007c0478b9d17220ae41b44021801a2a545c88b9510ae0084006801116ca18ac5c9402197360c44152401f801a0bb45c88381042a1694187401997362c9c008800d05da2e440a182290d5a22ac1c08756802f0dcc0ea4011972600445cf87a11722212459b8a2103a62d84375830d025900465cf829d1735003e3a186688013154425981c4800f003c00b80090032001c567801117322d94033879509a20ac443782731739006608c8b92802f2e7c3d0895303ed0046004801102322e4a008c0090022005c5c98b65159e002400783f9173a09fc50785310d8e171c336864b11da1bd41c4874d0a7220d200bc063173500460078009002e2e4c0088b9b16ca2e7413f87370c8e173c43c8b93060a0df438b83cd0e8604c411686570a12101c03d4011860a0dec1bc804b05be142400c84b30021005e5ca8009173a00a408c8b9280230c14176837b06f2012c14085090aa20062004cb93001e00245cf89530be22e72004c023000e2b540078009000e2b54007801f07020dcc5cd88c50c060044437815f0e320f8c36980571682068c33882b10d8a03d41438229021100465ce800f003e076c79e83731e4e2e6c1e48ed707be393c0038dd31a9e188c0ec85f90c3e13e4775875b070200ac01082cb053a3d9c0118011005a370415381350afe1ac4101802f000e374c007801f06e6353c1c0802b004200b46e082a70c463c9c0088ed71c9e005c706402f9e8a1a2c08b80cb006e022c0cb8fb7026d00265cc886f02be15cc1f18b990e3221bc3ca838106e62e6c00488c5064a066c1268b4103ba153c15882870d8a1fe44f4890501fa0aca00bce251dd61594002859d002d007e003800f003e21bc56a815f07020dcc5cd88c5168213240178b9c803f003c1b98b9b1e4e2e7479e8ed707be393c0038d3903ea374c0ec85f90c3e0f2427c829d1c4a170c011801115aa1a740248f671a9e034426a8081000a15fc35882031dae3bac2ce8023000e2b5434e8f670596283c13f80111c9e383405880031e8a1a2c08b80cb006e022c0cb811503f612ac00f8dc115760394030867e805f283c31f402197360124593800715aa1e743cf882d10621d3417180210b82056c06b8689104d00b61b98b9b164e180c14a402b9736008c008804115aa00ac0248105055623a432485248047008c5cf800f12a617c45ce402397260bd400780330702004424a804115aa00b41f78c1301760c8c0e689fb118a1c1c0118ad5005a02ec0078c13039a27ec008849500820fbc19188c50e0e00cc0d280a90e2e1d0c1be8381085a1d4424f802e80472e745cd8b27141e1a7c3e98229004500ee0528333007500be15f8b9b173a06e45938a0f058a179c1b78229005d00d65ce8fb70596038a016c033173600b4008402b97362c9c024847d00561a2429288e9096d00ce1b9800e805f2e6c22180470c020494091836c802300bc0088b9f0f422d841178b9c802300bc0078381172a2e747db80331ece304c1b98f3d006a2d8402180791a72004400380f7172900467128eeb1dae393c0038dd31b7e05f45ca83f30dee1a0c6a782a7063a17e442380c11726170c2b580d50d623c9c0178701157615d416483df0c3e13e434d81bd00a20b2c0084035972a00bc5ce86d915760b043808b27030600d45ca879d0f3e0b8c34640798db22e5442380fa80872d6c5a98b95108e2e743808abb07de0b043bb8b2703061b640218ad515460b5c07f82bf0c02167c17380e50bca150c30d4035908e13ec41a875300fe1cb4072403380522e72017c00f17360ddc01785f1173900be5cd8373001d00ae33881b680330c1424a804105da0dec1fc83790c6208242ed853707120e0c1a6834f016a058c16d4017800602241e3853a801f003c0038b990f2a21bc56d8b9d141e09ca009cb5d0069003e00983ef001e0bac3c28b92801f003c009802b053a2e7c0038acf07de2e4c05d801907762d4c5ad801707ae070403c833d017e0bdc17889fb0292) (ReplayFast.packedGroup 5 0xbb469b82cb04fe12645938ed70036094c5cc8e250fda003c0398077134a0d9400c8b931c9e10240168d4f1e7a01546e981f5004e034c31280c703b213e40d580050efa15fc35882030012007c00c8d370022000400b8b9b001a0bb413f8b91001e21242ab801b172600b40fa807300ee0d946e9802104a62e646a786251c9e389406980051dae3c9c156801d1c1900260048b9b07923d9c7a2868b09e60d1401d8fb70b01007e5c8800d05da00442ab801704fe006c0108849106e21dc4348b9b141e1c0455d8251004a0cba00cc0171736003c4d28b91001a0bb400880010aae09fc00d8603109200845ca82b91726007c0298524801f2e4400682ed002200042ab801704fe006c424802104a62e645cd8023106a2e4c015800f0022000400b8b9b00462e4400682ed0aae09fc00d802110922e4c01580191722003417680110002155c00b827f003600844248b9b004620dc43b8b93106a12545078b270c061c0455d8251003e14d435682d5149e01b41f887328033102441b887710d21fb45078acf164e180c34f801901920fc44f182770fea009406380c507020df43a1818f045a0a04120871b087e0afc246400f801e12b2015c00d0aae10dc21c802a805b102400685570b72036c00a82de8047283c5938b9110922e54060830b0391006e19c83811726102404a4017801a004408d8001802200342ab8b9d005a34dc011801703ea2e44000807700e60d946e9864f004209645cc8d4f0c4a393c71280cd000a07642fc8ed70d4e006c07382131b820b2c1d1863509b6003442487ed0bd202347e6849500d6196415a814b05da0d4c1f381291f6e07b40de83a91e7a38341ab832d00b607940f5831700b213cc7a287b5006a047c25585d91e5100b65c8864f0002006c5ca8b9d04fe084a011cb91000217f45cd89a513b624cc16e8b9c8037252c047400180022e72004cfcd095a0624107400197220084000826f173221243278b9b0a4e008c3018093036a24cc4ed800d092a0bb4593847d05fa03bc27f8837029a0d2c1dc88790652013a000c00d0022155c0068023092a2e4432788490042004417680010c06024c14e835d17260dcc1f38651018e0314194839d0d6500065ce8b910c9e00844248023001a1cfc12c8b9900220d740468b93159e0bb450787ef06e60f9c3288009018a121c29b873d000200bc2ff400980262e4404f864f0042212400b883710d21c143cf80e7141e08fc2cb8d3703ea0e8c12c8e4f0c6a374c0ec85f91dae187c7948d4f172600a46e0823b0efa00f4006803f059600445cc887900121cfc1ae808d1f9a389424a82ed06a60dcc1f386510072))) (q (ReplayFast.packedGroup 4 0x1ac43da803b0b021a2c79e8f44802308645c8823300122e6c5ce8abb00920974152874d0021004e5c8884901d1000e0048b9b001a000c18c8b95012e2e72008c477027d000e0018b9c801f238c0084003972201747e6800917360f24793800d000a155c4248f67000223147758d3707460b2c5938ed715b605c47128031141e012414e800f0fde2e4c06d8e4f002209e46a7891513f6005416f8221009a0afc34a8fb71e7a37041e181210e4613e42fc869b09e6000c0388e0c8007167406a86b10f6a00ec2c0868b1e8a123c00186751c1a1242008caa711d2104a007c009173601245938b910c0621245ca82b90e021d343e14009801a00143158b92800b00145cd85d9172100165c8864f03a600142ab800c800b2e4400280f9173d00165c88849001e2e740008b91067e00140348b650a490016004800504fe0004051833f0a3a198c5c8884913de23145b283bf00ca027c1478837047e275c51a88690ebe04ec377400f81d22e62002cb911092000456d827f013a0cfc3318013000a27bc462800d122a061c12d850b05f214943a685f7011e2d544de8267046e011408885db07ca050c333809b163a0382004c005000200345c881f106320172002cb9500522e72000cb9d1722005c5cd860307923c9c00680110002155c7b388490042) (q (ReplayFast.packedGroup 3 0x30c002800d00fa078c10540038002030c002800d0aae06ca000c001173e0a740008b9f0f422e444248003077620d2001c00517360f9c0008b9f0f42003417a8b930fea0ddc0fb4001801a00445ca849500022e4442480091736180c0078363000610b42ab82f5173a2c9c507800b07021d0c245877b0099002e0048b9b164e2e4c0018b9110920034002855705ea10b40748b990c0619a43fa818d01e610541fa8c6302ca097a001c00900062e6c0098b93053a00445cd83c91ba6002c1d181f50e46000472785f903e63c9c5ca8d4f1b8208ec048803d1f9a00147b38eeb173a3edc165869b09e63b5c2ce8151015a) (ReplayFast.packedGroup 0 0x40038b9680032e5c000800317360d7c5ce4003973a000c5cf8b370002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000809000080084004000000000000010084020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000809000080084004000000000000010084020000410000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000809000080084004000000000000010084020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 91, 100, 158, 170, 175, 187, 204, 207, 215, 231, 235] 0x88000809000080084004000000000000010084020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
