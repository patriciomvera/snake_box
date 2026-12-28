import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xe615c29813) (leaf 0x12222408809))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1131c7)) (.fork (leaf 0x101163) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x185703604)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16ced229c)) (leaf 0x1ea2d452895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xce18c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1722844c889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x164ec2298)) (leaf 0x1e22c456891)) (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21d432855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b63346588b)) (.fork (leaf 0xda19422825) (leaf 0x121892))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bf)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239452865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x152874)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21e42c857) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12c828))) (.fork (.fork (leaf 0x102151) (leaf 0x5702e)) (.fork (leaf 0x1622a452889) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb296)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xea15422815) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xda1a432825) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3946686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1161f7)) (.fork (leaf 0x1822844f891) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x172ede2a0)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e434839) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe15c29847) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21dc33837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63d479873)) (.fork (leaf 0x117197) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10f1bd)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x154878)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xf617c2e85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x188f0a2ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14227c4e821) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10aa13) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635c69893)) (.fork (leaf 0x10c16d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x165ec4298)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x10c175) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x153876)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21842c855) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ca33462845)) (.fork (leaf 0xe619431843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1d239c728c9)) (.fork (leaf 0x11318f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x72064)) (.fork (leaf 0x1d22c454889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1626bd296)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19e334658c3)) (.fork (leaf 0xd219422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c71863)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f821) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x176ee62a2)) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2444788b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1de1bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x14e86c)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22644b889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15587a)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d85d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21e434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11620c05803)) (.fork (leaf 0x1161ab) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x15a2944682d)) (.fork (leaf 0xe616c29813) (leaf 0x15222414809))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0xea19431825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14f8ee)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023045f8a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b635c69893)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1656c3298)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1ea1d432855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ca1d432825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d45683d)) (.fork (leaf 0xfa1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227448821) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xc21642a849) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc296)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439865) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xea1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x2022043f879) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1a233c66891)) (.fork (leaf 0xd618c2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c48821) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x173ee02a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba354698c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1696cb29a)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1ae17c2b853) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c31847) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1b61742d853) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe619c31843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14b8e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xea1642a815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a232462889)) (.fork (leaf 0xea1b434865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1578fe)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3785f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844f899) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x150870)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3746688d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14d8ea)) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xc217c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17def42a6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b21642a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1c5)) (.fork (leaf 0xe61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c436831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14c868)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0xea1b432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ca38c52865)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128820))) (.fork (.fork (leaf 0x10314b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e899) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1776e72a2)) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16bed029c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ce1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644a889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2781f) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61cc35863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61d439833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1da2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1151c7)) (.fork (leaf 0x103163) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239454869)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15687c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x116a2b)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14f86e)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce19c31847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22844c889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045f8b1)) (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x164ec2582)) (leaf 0x1622b448831)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1d432855) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e195) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x63e)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea39462865)) (.fork (leaf 0x14624c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1528f4)) (leaf 0x1161b9)) (.fork (leaf 0x1b21642b819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0xd619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x5a034)) (.fork (leaf 0x1722a452889) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(finish h)⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 57 1 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1616bb574)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1181f7)) (.fork (leaf 0x1c22844f891) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1736df2a0)) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124898))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b826))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x5)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x168eca592)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1da1b435865) (leaf 0x129822))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x1141a1) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1548f8)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3646b8d3)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b866)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0xe618c29833) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15787e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1706d929e)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x106a0b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x103145) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0x1021842f85d) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x165ec4586)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1538f6)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21e434867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe619431823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x73066)) (.fork (leaf 0x1d22e454889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1626bd578)) (leaf 0x1622b454831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ca1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b9)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718a5)) (.fork (leaf 0x2022043c841) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844e899) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x176ee65ca)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214426811) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14e8ec)) (leaf 0x1722d452895)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xd219c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644a889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1558fa)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe61ac31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1da2b45282d)) (.fork (leaf 0xba1642a845) (leaf 0x19222424809))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b616c2984b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16f6d729e)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10216d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 54 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1656c3584)) (leaf 0x1762d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63746d85b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca19422825) (leaf 0xce595242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c234466851)) (.fork (leaf 0xe21b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e821) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17aeee2a4)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1aa33462845)) (.fork (leaf 0x1c61ac32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x161ebc576)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1d434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x2022043e879) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c66851)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822844f821) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x151872)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a23346288d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xfe17c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x181efc2a8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x19e31c61847)) (.fork (leaf 0xe619c31823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1ab) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x160eba296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b232462889)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x18bf102ae)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4c821) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1508f0)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3746684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c631461883)) (.fork (leaf 0x1021842e859) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744888d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x115197) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x10e1a1) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c428831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c8e8)) (leaf 0x1822c456831)) (.fork (leaf 0xbe1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d439855) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2bd)) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742d81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d2394628a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e234467891)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1422744c821) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1776e75cc)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x104147) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x5602c)) (.fork (leaf 0x1d22a453889) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16c6d129c)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x123896))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045f8bd)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e635469893)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1857032aa)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x18620c21803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdcc76f440786e63b72198c3311bd910161988dea88070cc46f443fb8662379a1f8c3311bc90d1e1a38dde87db0d1c6ee43e1868e376a1efc3471bb10f6e1a38dd686b30d646df43d786b236f21e6c3591b750f0e1ac8db887830d646db43bb801636ba1b0c3611ab50ee61b08d58876b0d846ab43b186c235521a1c3431a690d261a48d24875f0d24691434b8696345a19dc34b1a290cce6838333067633e21d6c33319e90ea65ec86e286b72f5c1ad419d97a606720cdcbd3033501ae5eb806a874f28d464e8a38874b2e1c47d8ad687432f74056839f898605021cec9c314de28ca1cdcbab11150e561fd82f687171e443c98bf687132fa44708ae915550e164708ae9122d0dfe0a28bdc86fb3bf447e8efe86e73b640008eda86e308cc5f0436f97ba0504022814686db0c744db89cf17ce0dae04b809286d32f7c4088c71101d0d9e1f2844f069a111a1b2cd2d1a5e0d8e38e8be286b336cc18f8db4868f374c6ea81bd837a2f821a2cdc1185e370a19fcdef1be20cde0f88be0866337841928de2865f367c6ce8d731851002e6b0800b06ba0d846cc832f1a96356c6b6800b06c20d0c6cc832f1b3636046c18d731ad235641b18d46865f362c6c48d3d183634fa005c36506ce0d846ae835d1a9e0d6469d83491a560d1c1988337067e0d14197800b2142427c65d400b80163322197c32f19ad0d161a28ce0867f0cfc6774337866e33fa198c3311a1d0d1e1a38d1c86cf35846b8436586c20d741a18d851b0e35cc6b08d6d1ab635341b1cd351a5a305469743338666338c18d8ce486670ccc67343619aa20c846a9435d86860d6469c434386ba0d841a1833b066634246858d0319ee33e46798ce702ea33921b0c34b1a310d761a48d2686b30d641a583471a350d661a48d28869734440018d128693347c18e8d20868f0cc41a18d0c86630cdc1988cfc866f0cfc19b8cec867f0d1419f8cde868b0d141a3909f213a32e21a3c00b198d0d161978cd486870cc419d8cfa86630cdc1988cea866f0cfc19b8cdc867f0cfc1a1909d213632da1a1c00b19890cfe1978cd286770cc41998ce886630cdc1988cda866f0cdc19d909b213232d219dc00b19850cde1978cd086670cc466c8333066e425c84a8cb0866f002c65f4333865e3332198c3310666426484b8cb28667002c6604331999e0cbe5eb8cca80172f4c65e4009801231bc005432d801231b4005432b801231ac0054329801231a400543278012317c00540078012311c0054005800a301c0034325800a30140034321800a300c0034003800a3004003400180022ffc001431f80022ff4001431d80022fec001431b80022fe4001431997b22f545f9431797ae2f4c5f842ff97aa2f645f742f797a62f5c5f642ed80162f2400442e980162f1c00442e380162f1400442df80162f0c00442bd977e002a15dcbbb00150ade5db800a855f2e6c00542ab972e002a153cb2700150a96591800a853f2c840054297922a001a141c913000d09e6488800684bb243c0034259921a001a129c90b000d08fe48480068463241c003422d920a001a115c8cd000508a64658002844f231400542239186002a10ac8c10015084e45f800a84231fac003420f8fd2001a105c7e7000d08263f2800684071f8c00341ff8fc2001a0eec7df000d074e3ee800683a31f6c00341cf8fb2001a0e6c7bb0005072e3db800283931ed400141c78e8a001a0e2c743000d070e3a0800683831cfc00341bf8e7a001a0d9c73b000d06b639c8006834b1cdc00341a38e6a001a0cfc733000d06663828002832f1c0c00141958dfe001a0c8c6fd000d063e37d800683131be400341878dee001a0c2c6f5000d060e379800683031bc4003417f8dde001a0bec6ed000d05ee35d800282f31ae400141778d6e000a0bac6b5000505ce00386b3000905c600386b1000905be00386af000905ae00386ad000905a600386ab0009059e00386a90009057e00186a7000104ee00186a5000104e600186a1000104de001869f000104d6001869d000104ce348800882631a3c004412f8d1a0022096c687001104ae33f8008824f19f400441258c9e0022091c64d001104862f68008823f133c004411d86e2001208dc369000904661b38004822f0d94002411186660002087c3310001041e196800081ff0cac00040f98652000207ac325000103c618e800881df0c6c00440eb86320022074c1cd0009039e0e480048187071c00240c18386001205fc1c1000902f60df80048177062400040b9830a000205bc183000102d60c08000816705fc00040b182fa000204dc17b000102460618004811f0304002408d817e0012045c0bd0009022605d8004810f02e40024085816e0012041c0b500090206059800480ff02c4002407d8122000203dc08f000101e6046800080ef022c000407581120002039c087000101c6042800080df0204002405980fe0012029c07d0009014603c8004809f01dc002404980ea0012022c073000900c60388004805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bec57e83188a7b1e1c542453996122c5458b859b0b9e2a64219453797c206ec2eb82388a4b2f74185814a8a27052c5ee414597ba305c0a244e796a632345ac44719ee63e22211cfe1064e3f8a165d06d08e10a161658051006e009c0278035004a008c01d831b000600e409e8be10a262f7c27b8be511322ebc29b8a4f04620a143b38763060e117428685e1097623d427a88810fde0bfc3878be2850b2f7c27b8be504621e1c3c281b3175e22645f08885106a13d448c80ad09c61354331842314fe31dc29c82850472139c2eb85cf0bc210dc47a8987086a14ac58a852509e514e648c8be117be08f422e850d08d606f42f0843711ea2b744c38ad7086a14c458a851688472f7c5f28899110a13d448c84e3106a08c43c38785036602bc5f0877508460a1411c84e70bae173c2f0843711ea262c21a84cd162a1494219442397c22f7c11e845d0a1a108c23581bd0bc22c5428a4537806e2f7c01d803509510abe5598b55055e1fb2295c51703a22b72292c5310a17077457044cd83a21452165c31b000600940118029004e00d401d8051009e00dc09e8be10a262f7c26683070596147c28544cd899a009409e8023009e29d4289451f97c20c1c22e85cf0bba143411e8c3308c206f45278bdf113208c40d987670ec612ec47a88f10632149452782310ece1fbc43882ff0332147a292c52503fd142e5f28be105f608f413f82c6899b00d418d8003004a008c0148027007601440278039006e04f428980af015a14142958a4f17c22f7c17d830d050a2f9411c889909be08c42eb85df0b9e17840d987850f0e148c266850b16122c5458b853117ee166c212852d15ee2b8447a84f50a0d14ae0578505149e2f845ef82cb047a117429581bd186617742e785e104fe0b1c11881b30a4a145229ac91b147632a426a450b83a2142c21a891b131513365ef84df046206cc44c851516122c5458b84cd086514965848b15162e1334219c2310f0e1e1429184328a2b1424285851d0a36145c18c451397ba305c0a2450797ca2eac44244eb9756246c51b413d806e2f7c09e8b0f17d108b6116852f15b913a6283907688e3141c83a443389e614b2211cbe517c208f422e846b037a1784275413d8a26149428a84e9006e00e401a80510076009c0118003063604f4211843317c20c1c11e845d186606f45408bdf0a1a178427b8be5113222cc45a847118f6296c5338a6517ce106c20c8be9150e2da44748533155d11c628482310a3a06cc3b18319097607fc47a87ef05fe1c440cc8be70a2211c4290841a8a672b9c5728bf6860f22dc1838be4827b144c54085250a2a04f4057852b09ee2f945d7888510562f8a298cb8316fa2fda297c279052e2552118c8990ea908b6116823112a914962898a790a4914a64b8896b12b1149601b8bdf094614940118be1006a00e428a8513006e014401d80270a5e293c5f0813d015e2f7c44c88b70eaa141429485d7050a08e2294ca4f0a162f7c44c8be10a4e074428b851b050a14a2297c2fb17c914b644c85230eaa06cc3c2878706322fdc4788b7d15ea2b82295c7470ef114a62f082388a4f293c0d9843512362562292c02317c2014401b8027006a009401d851500720c6c11e845d0bae17842928a4f17be22643aa81b30a4e2c3c5f4452797be22640de8a4f0006142428e83190a2e146c47a81ff0fde0bfc3878be28a4b09fc1634523974e2e0c45a8bc089e7148c5fb84f315ee2b7a291c51b15ae2bdc5c18bf68a4323a45f441ff97be20340ff880a8a3f246c51f45178a2e2f7a28ec8f104f2146e56c8caf15b914663a4877883a307445ef4517841e08244044515806e00d401d8bdf149e1d4c4508be28a2730645ee4511975628e2287c319086a246446b895a8a1b2f842ef845c8a1725944b789588a13255c64c89548a0f41c419590728a0b1dd45ee41d1839e074440444fd949e135227bc66f0ce6293c48d84d489eb20d441982fe89e72df455e84cf17ee2c2440c8b2889d7220c44287ef106a0bfc21b891911ea2b5c4c58b8316fa133a274c03506c600dc5ef803b149e1d4c4508be289b3272426c44e797c2177c11c44e59106323444444e393262c244ac44e183a60c6226fc8990ea5137648d848089b72f9413282c68597293c165889908dd13664e382fe847b08f45f044d594ea28da269cb0f17d113460e182030631133e4c8899317ed1336212859a85972f9416588ad0ea5132e4508be2899339e414c8e7a8977260c64c89808953226423744a3961e2fa2250cbdf101225641058434893f23945b28aa689230b2c5f24489886e0e92163c2c717c912064e18a6f147911f64e582fe88f30cac32a42d197ca0c0c168447585a22f92237ca4f0ea511b618c843511de2622235cbe10376175c1b8442f870e10ba234c31f105e1f143df446796d62d42232c453089e0c5a230cb1d08bb08dc5f0445b973e2d8c58a8bb888af00245d28b1b17062f02225cb5f16fa10e221ec851086910ee4c28c95131110e65ab8ca916a510de54a8a9705fd10d64ca898f063110c65038a09063110be1c082f6885b053c0a88316885718f4214c0ab050d0ffe20083ff05ed10965498be884bb2f9c4f3825d13d50fce30f884487a70fd41f982f687a30f441e983168843424c851437386e63b92206c3731dc5102e1b98ee08813) (ReplayFast.packedGroup 6 0x2fda2e3c5a118a216622e2c645050d0c4e2ef81d90b490c0618085c506262f822e2c8b717b90c061808be48b872f9416c82c884db09bc13682f68b7f06140c8895487770c6c35f437f97c62134642884886b32f8c5b383478f9221121a2c9b9136a0bfa1a1cbdd06fe30640a5433f88a211345fa4331946e3284519400b868a16fc1988347069237441ac800b1ac20cfc6b483bb065e35f2005c3bb065e0d0c6c08d97001636c22dfc1e71bf50d167088e0f0b7e37f41a28dfe8b7f0d246e683ed080a0f5e0f38df886930f5c2df83b51b2e0d241a18d828b7f36b41da8d931b12362c6d58d9f185636721dac3491afe35841a5c3331ac90d26199833f1ad50cce1da85bf0b860d241a585bd0665170e1b28d328b7f15f46a145bd8b7a2f7468086e11a0516f668080691a0516ee76180071d8916ce78580051e1916c678c89271e3516be2d78bdd1fae131c7ea45af9faa2a047eb45ad97d240ec588903887732fa4831853920c10d86841832d21090d76845800921190d0e19f8d6f06c215f41ae8d4a867f0ee419f836506850cfe2be8d4683cf37bc0f38def067e2f943f98df083cf2f7c0f38df08b4f00e417f89231465164e5f18b670fa221122c5cbe10bae161423281b1048208ea2c2cbe1048a016c22e457d9a7a02bc69f457b9b3a367c3d2879f063108de4908a4f0d92255a119cbe1046602fc11b4579949e1b4c48f89568aef0d4c1c683348aeb237c4af457394ba295c5fb4571933215aa2b7c84b17c515b63e8884a8ad7267418c425997d20a5c12c8aa88ad31b1c35f4567837a02bc143456597d22aac6498aac8ac70f7442984ce8ac327945f3455f90862f8a1eec85710b610d21ecc3dd07b20c5a14dc28f050e029418b829b052a2fd22aec0a5062d156e73c8e7b10be2f8a2accb4f19462d5a1cac3f70729155e21f811b088915565ef81e30b72086a2a8c80d17bd153619b87f317c914e65bc8be28a6f2f743bb81a30a571e0c18c452796ca2a1c5ac451f8b5216d45fa450f83720a1a034c06917c1034e06780d305ed142e27d84f905ed138e2d585b717e9137e4d289ab063111f65f389eb192627b20d1cbdd0eee068c3ba443393ce2f9a212caa717d10c1e3d087a317ed0abe5758ae715ca2ba418c879b0f3a2fda151d01d15da407a142c5a118a6166a0ccc29d0511065e5348a7317ed04f65d589cd146504b6212859880a339e41518e7a809f1e9c3d48bf6807702fc18b4039939a11f201bcbe50fde20cc4404035923e0bfa014c53115c100964e58024804f41a4324906a804b247c51a402397c20094014803717be00e401a80510076000c00d802700460c6c27b8be511322ebc29b854d0a3e013c5848b15025a2c545848919152a23d452782310266142c0cb412d89ea22144408307116622d43fd87fd0fde08f422e8a4f05fe06f409685cf09be08c438481990f0e1d9c3b18133074e2fdc27184330976199c1578318809f2f7c27b8be5113214dc28f8baf009e2f7c44c8a9511ea14ac2878781149e08c2027c4f511021fbc17f8a4f09be1c3c5f14025827a013c0128023050a0522292c9cd1469142e2858ad689072264440413d827a00a454084830791147e5f084610bc213ce618823889c723c428d8aef15ea2fda09ec0250046013c09e852517c1133621a8958894738b472141978f0204cc18c843511e2257413c8ae0805300dc0148bdf094504ce3c287870a6100a60288037004e013c0128023006a00ec142831b0052000c01c8133032e149a265ca75147d065e5f081490aa22f7c265853703fe0744527875317c2142429c8a751236256427184cd0eaa26440cb87850ec210dc17f84570fde2f9417d845d08c2173c2798be3065a116a266ca4f17c22f7c26587530aaa2f9c53a83c90a6e147c0b784cc8a3f14141f18307047a143423084bb11fa23ec21f82810a3e0b1a2aac71b17c5133629484cc8a4f00940118035007600e401b8bdf0266013c14285270291154e63b877c8a4f132c52785268aa30c2c0a6414982922f7229ec9ef17cd14e646d8be88a6b13b4296c5d70b31149e48d89590eaa1e0421a451d949e13aa164c2c917c914665f0823d1866117228bcadb192a2b7a28ac7ef09cb1f1c3df419f833e06cc3bc4329a09a0ca482743c9949e14d2187c19f03661dfa116cc410591082e5ee82fd029504ce1428037007200d402780510076009c0148023004a0c6c2a88bdf17c2132c2928a81000614dc1058bdf17c2149426585371502000c116830b18620bec187823909ca2c741e487ef0266067c0cb843705fe246447a898113161d7c21a8231127614aa099cbdf150204cc29180030ef214643ba87850f0e14545848b15162e2fdc298859b153214b457b8ae111ea13d428345158366000c2668526845b2f7c5f08525099614dc540823d08ba11840de812f0792293c11881b30a72142428a851d09760c6447a81ff0fde0bfc3878be284172f9417d823d08ba0b1c2308a4f037a0f245f1828104ce14d438d870f0e2a2f9c21b848918b612b41058b0f17d1082e5f18bdf0a2a08b425d831911fa1f2c28b844310122b7c22a88171032082c5c18b7d10962d8c29884cf0a79154601a803717be132c01d8a4f0ea5153e5f282fb09b515365f0850d1862177c11c454b923628ea2a4cfa108aa3e8a2a3d01d203e))) (q (ReplayFast.packedGroup 6 0xfc43718e8087e30fc43708e6a87e30fc436c8e5687e30f6c2de8e4487b70dac1f88e2e86d7079c1ed8e1a80270c7400983d306d5079e1dc81e71c0917460f78be503b207d42e88bde81270c74067809704c6024a33ac9c90e1e0c74418872b0e0d145618f8a91106614522d6ca830dd5108658f86e887832ed4373431597661eba0d3c315034d0d7e33b835e85d719d417541a18cea0682199c3330e010d961998d8f06ca16b46d243b986660f042108d9086530ca41dc46fd86521bf237cc6f90df91d0680d902a8e7f4064815473da03640a239dd01920511ce67fb90088e6f3fdc80347359f8a102a399cf9d1f691cc67cf8fb28e5f3e747d9472d9ee63e2a393cf4b1ec11c8e7a68f608e433d347b1471f88063cda1b9cea106e51c7675183728e1b39d474547099cee3a32382ce4d1cc1002e0058e3a8e07002c71c47019b1e0f02199c7010666359a380cd631af50d7683d835c880b41e41ae43eda0f641fa1ebd07920fd0d261a48e22875b0d24710400b8692002c712434b875a381a1a4c70107ae10141f6834b0692373a380c3ad1c191bfe1d68e0886bb41f41ae44e9a0de13a21dcd05f07711bf682e83b88bf3416c2fc46fba0b217e2194d03706511be681a83288afb40cc2be45afa06215f2206d02f0819102e7e9840a88133f4420444239f9e108c2d78fda8847108c7f346f79f1e1bd67bd86f39ed21bc67a985e19e7a16ce1be8f2888073be420143fb9dea0fea1f0cef107c116c677683de86fb101c2d885b31dd60df478045b38b663c3a2d8c5b11e390dce759837287873ac41e143b19d5e0ec22ddceab075d101e37784070b763aa42f08eb88b7716ec76346ef9d261bb673e86e39cce1b8672986d99c8216f671583f19c2e0f6e0f38e008783368c1b241e78b5a079c1f883db1b8a36841e041e783ce37ca2d6cd8d0843358c6bb433b99e60cea1b0ccf106750d76210835d06c242221aec35d2121108621085ad06c2421a2d6c35d211d0ca6194904b0b5a4102194c32920a915f62be90490b5a40fa2bec32920a5103620690470b5a40f2206c32920a1102e20585af1fbd102e2118fea881310242d78fdc8813108c7f44403880610241be8f08881316cc78b44038b623c921fdc3fb08060df478344038b663c521fdc5b11e450f861f083fb06fa3c121fdc5b31e250f862d88f2087bf0f7c1f0837d1e050f862d98f1087bf16c478f437386e60f7c2f08ec087bf16ec76a43c3881a0f0c2f08ebe878716ec76843b188160ec42f08ebc876316ec76643af88120ebc2f08eba875f16ec76443ad875a100c1a58dc907c10eb60f38df686cb0d941fd83df0786371a1b2c1e71be90cee1d8857d06ca0ebc19d83ad0b791b5e3ea8be28d8b2a345f446bfa0862c7482244c79502131c5ee418b863e07ac0da818a8d7b000449188f511a9170e5f281e30b851aee18e870d0e0d1ae618e80c7014e024a2b4c31b0ad1139618f84e4860f0c740558092855f2b945738307055d1ade18e809707d2024a35ac31f03d206dc0c546b3863a1c1a291c0090a4514be18088b8870b00141c243cd84f20a5c1e6852e8d631114627844682972f74029804902951abe2248c1908851ab63aa8c7b0eb505160a28148833f067c5ee40c586420312355c84917c51aa64238be28d4f21345f146a590262f7a20ac41517cd1a8e00088d48d432aa45f4432b86562e72342c32d0d091a7e4428be48d3b22045f2469b93d22f9a22bca7308ad0cd600083348d3327ac5f3469780061c02193c32715091a5618f818a8827104c5f34417882e2f9a20cc41917cd107620e8be689af0c9c26b441b88362f9a349c3250fd91a4618e809280670c6c019423984722f821bac00506e908d611a8be0844308845ef421b84362f7a10bc21717bd087610e8bde843f087c5ef468f863e1efa191c00706451a365558be88d172ab45f44689901e2f7a343c80917bd1a0e4088bde8d03202c5ef467f955e2fa233ec32d177119ee4228be28cf32a945f4414382862f720a0c14117b90b361668be4859f0b3c5f246718ef22f7232cc31d0e0d19563be8bdc8ca71dd45ee46518ef62f72327c88917c919363bb8bdc8c9721fc5f2463f80121a4a1e6cc9b12b50ed65f48b0f0a721092026c04d0dae2f7a1a5c3cd076a369c1978d9d1b3e36a43c48d8b1b1e35e46b0834a876b0ed431f83b51ac20d2c6bd8d63076215f41b283af067616f41d68cf1181633ca31fcd731af235841a5463185fa0b4a317cbe5113200da312c44508ca1144226825104aa2fd210cc21917bd188e52583a6871b0e341c982f681b7037c06d82f68c43224c38d87568c3f2f840f581b506e108c636982308c3b28cc64d8a388c332f840d78241047918565ee830b00c2050224fc49f17d1184600486650d25051e0a38bdc8c17168462a859e8b7b16f468243b98772419a2fcc3b920c90ed61da8d9486cb0d94698457d8afa35022f8c0ad06160a1a2f7cbe711ca29844f343d59e9e0f547a845ed9f42282c7d145eb8602131c3b981428bd3293c0128a3512420bfa2f3c36f062d179600283168bc33adc1808eb48bb73a247328e6c8bb33d3c4cb8f508aef00041f285768ba3224444040b18162026c1b8406980d21b845ee45cd8bae171a2e5c49b095600e41d34575886a15d418c423b84762f822e4cb6316be) (q (ReplayFast.packedGroup 6 0x7a40f682f683ef07dc0fc82f69357176c7288e5890b3217442c831893530c643c788f115b9269e5ef82d903c60862458cb1d0b311a6e47a88b08d331a6c6478698934b26f44df82fe836f175c0db837091ab2d9446a455197be1a946418550934308d461d823c91ef292c47b499f9b3e1e246ce48cd97ce3de42a488cc933b19140dd828893371e3c543851693332a1c3c7868a92ff2f940f7897d85f60b3a4bbd025054525d6471831892e32284340496d86760d8470a83da92c716e40f1859b18ca167223acbe505b2078c23a496194de28fa4abca47146925462dc81d90b3d253e5f082fb129706ec11d49359056099c17d8474926713a437d82cb12691c0e4488be280170d84381894b1c2624f4499800a92970eb4005493d917e37f249dcfed0d8a3fba1b0cdc117d21b5c6e1433b86761b541b049379f963f245334935a1020d72499c34b0691228e5f280cb0606228a498cb49167a2b5a48bcbe70e32286c2b04915895a124a489c351089e1aba129c25315bd24460308a7517b9243e24d8492921b236c212490b81ae28d21abc357096a1122484c03d0065241e0ba8652920b0d8c38d841a92071e0c3678817120331e43aa48ff8f0a1e1c5fb48f78e3610ca477cbdd06321b7429b40578046015c01948ed97d22f8c0b4816f0f9e1e64108856e91d7175c2d248e996222fa2473c89d114e133a0f0c6d50da600cc0f08bde840719ec10186aa80830104019425384a62b5a46ccbe505b2078c24840b786e202dc38048d7886a0c64470895e91ab2a1c5a948d38c76184a42bcbe505f6215a468ce2704ae38a2467ce150bc123367c088cb9f2a3eaa1b2cbe30d5232043554333886a262a197c333065e0d92153c2a717ed23265b38be2918f02643a748c580061192441c2d911062f8a461cf2f1e852306713881b1c5122fe71382491c51118e7d084631f4522f67ff901091732f740568140916f14f40e084329163236435148af84c2098c17b48ad85e61242452c6dd1309228e5f282d903aa124228dc1d30422146a44fcee70a423ba2444ce7910b239ea16bc2dd05ae2fd23e0c7c10d1d221e26384b908761b745ee48858f9e2bac33c48838fa22f7a440c68f05fd21fe104856e90d72f74181814090cb3e647d74863871e2012430cbe50606215e0f782c690ab01943b544db85fa136a428c8ef131521363e482fe830f1a040c386829097405481248498df216bc27486fb07ae0b2c20248478fa21a1a182c30517e9210e72c8e6c90832564647895a907b175c40348398e3227c2419c6cf12b21fe40c88c790eb12096387865890431094104867e859b2f941638c370599207e4ab818912bd205e36787830eb1204e5ee87810e5219c2408cbe711ca2ddc219480f8da62c3c4ab472b8e561962406ca5f0da62022405c78309a1202638d88a10ea5201e0f78598900b07bc2ef8598900717c43fe81bd15ad1ff632281bb0be11fee5f3871908b51fe60c881890ea906fe33d81bf0add1fce3c087150ead1fb65f4878f0f311fae5f485b917be1f44589868a8fd31eec21f45ef97ce2ddc2f747e7927624d433f40d581a2035417b47e591221f8e3d8888a8fc32c742ce47df948a294c299456b8ad6216442e87de8ad7215442e885f10b215ac5fb47df933e0c623eecb1d0bbe26023edcbe90d161e3c0c287d9831e1a1a145c28b18620a323eac26b04d21c023bbc77704751e4e13287928a5b076429647bf8d8a1efa325c64b190e1a7a3e5c6c907751efe3bc8be08f7b077c17b47bb815e02b432947b98972033424947b7916622d429947b5834619340c8878e8f631fc43f782fe8f5f1b2c1dd47ab836e1a523d4cbe70e262ddc22d47a391261e0438a8a4f0ead1d1e06d87468f4306940e186708f3f2fa45bb88e50d4113963f784e488b72f9c472845a8e2f1c5c3c087568f3b292c38b878111321d5a3cdc319086a23c44c5479997d219fc34588e10f9e0c6213cc68b04f210923cbca43149a14ca3caca8915160bfa327c8db0d4515360f781d917be22442a6864e8ef72a243bd479381ae1d12128c63d0c922d3a125c24b04a211923c8c26103151e3e5748aeb06311aee39286ba8f1b07bc0ec8bdf0a9a120a3c5c6c509da2fa45b38b508eff236c35e477d86020bec34f4291851e307414844f397c213cc22e477b91ba1af23bcc59b1876168a3bbc2f5061a2fd23bac33d06691dae01e80d503ae00ca3b2c26b04d20bda3b0c8b3111a1a7a3afc241048a1192172c2d905ca1a7a3a8c1b50d29085e10b8c3504311d3e1208245062d1d2e07087478972124a3a2c2fb05b2075416945398a722fa23a1cbdf008e091410e4707950e2fa201fc03f03e600ca255c4ab14c22f9a380c39707320bda37bca8f15220bfa37aca8f11e61a8a379cfaf1f6215247ca8f771f01116e5f38a4708650cb6526832d1146116a378cf7d1f2d1bbe7be8f908ddb3d547b5437d86fa3cfa375cf2b1e7d16ee7958f448b6316ec2d846e99cfe3a52373ce7f1d351b8e72a8e688dc3395473743db87b6390a0f3c1e71c3d1b667018e1e8cef079c70c45e19c0638622dec5b30dee3ea22d9c4070dea3e4a203c4070de63dfa203c3df0de23db21efc3af0bc23d5a1d7c37d0b663d021bec37d075e0f7c2038eee86fb0df479643af8b7a0ebc3778eac8b7b0fc43768e9687e3) (ReplayFast.packedGroup 6 0x2a1617b80d300652a0e36383ba94f3131c53a836e9483293c3698754945726dc505ca4b1469143e322850e93bb39e442c8e7a91932f7c16c821a8b1316242bf845c8fa702a434840c7818e032417b460594a228e22c8c5d3200513ae056871283bf177c1b84193912a2c2c33e40b1804a28d449084f481371814304809b14f213ac34a409b83be02c4333866917ca2ec42fb85ff0c12181c0c98bdf11922fa4334866717ca2ec418f8a3d1482026c0ef85ff0c1216443348be510562f8a2c8c69f13ba0c045ad8b83050e02b41d38a8317b9064e5f28a3d031a064c5f48be310562d9c4ee81bf0fa616443c749f3989210623e9cbe5147a1a7c180869d01360c7c0028aeb13e62f9451e81170fa60c7c4db8a41082e282c5ef49f3945605e401c89f316b6112435782bb098e2f745418a3894572a144e184490d5e28ac2214a8596b62e1c14384490d5e28aa541c8b30fbd28ae05784c717ba14ac3284a0b86c6282a0efc6670cd22f945d881df1692296c64e861c943f050460f81428f5707ac3d54a0794a2291c20c49dd950e2fa22e5c8fd0d5d077e058831f0cce19a45f28bb10bee181c0ef80390b9614843e945cb8b96199c3348be51762181430489dd140e28ac5f14a0797be281c54149dd83162f823e9c3a70c46294420e4713888a313422145cb83be02c4333866917ca2ec42fb8607143e2774542852117c62f94415831f15062f7c44887d30e2619ec5f383630b961062542c6050c12062c5f04a8383261a824eec6050c122a0c30385f70162247c50f89dd0c0e17dc058891f143e2fa447281a893bb2f7c0c98be911ca1a8248fcbe7083a304c20b471397ca20ac3e98891063e00e433d871305fe247c51a89dd11ea1a8a541c4eb0d2a07ac5f04a1f97c62d9c5f441df83be2f8c5b38be8919323245f44a07940e2f8a241cbe50f62120a0efc66917ca2ec4302860917c620ac12d8bdf03be287c0c98be90d423244345425b827204d412d8be4943f1a5450f8be0835306a45f44a8197ba29f605684448163199c0588be7136e19a45f28bb1148e0e9a53cc1eb17c129965f48b65150e06a2530c0ad17b928f64498be28b2f224c38d875282432f7c2dc81208b23000c18b44eb943e2f8212dc8910f621a720d5c82b16d62d6a0d4c6a1190619fa090c04b043102c605885910cce19a45f28bb10cae198430285ff0c1206a45f18121036a2f82090cbe5063e06ac5f2882b0c96096c1808be10c3a173c53a8bdd067e016c09041ab97be2fa45b38be9003a2c745f085df0b9e1d3c48d8a87067e001c2cb8039147a2f7453a86df130a13ac2918a5883532f940d481aa94bb173c19f4a598f2e1f9a51ecbe100b60be411e4597939217c45ee425f96ce2d6a12dcbe5112229020d5c46517ca06ac34a818d01ce2f7c3258301052106a64158be28243092c11e40b1824219a45f28bb10cae1984302860904be165c12d8bdf0352119451e8be501362f8c415864b0602296402480b094272a3c5134a1197c208e4607823a83532f8c5f2882b03521a540618a590c95096e5f18a1104b62f944158a13013628f2508ca1108ca06a434a4a5b949e28d252ac897037d289e48f864e84bf167c0f58be084b7096c12f833e94272f9452c869f112504863348be51762195c33086050c1216242bf8a2717be284c0908a5514b6192a090cbe5067e048452c864b10562f8a52dca5904962f8252cc301047529564158be29427026c5094a4197ca2d3401c87f10d3928f60c58be0921b2fa417f86f7121928ae5f28891105612a4527870f0d3a00943d841a983522f820d5c1ab08c9289e5f28be31056289c04d818b17c1289e34a820104760c0434f8892943f026c0c54a198cfa0aba4fbc9f717c5285618583709427062c5f044a98da612a2508c18d08c9283e5438b8716b5283634f83010479282e5f181930cf6281e5b38be894071b5c10e48979122225c10d49ff815a050a4fcc507060211724fbc82b0b251b5e36b8be893db27b41b78557062d27ce5c384d916b527be2ec8f588507257c40f8283063127b65ee814f0146051a4f5c3e301ae12d448749e9898602b421f452b8f0214aa4f3cb6717d1279610c80c30435278648d8a4f146d277e0a9815517e9276e1f283550ee9275e5ef8be90fa22c4c34046b781561ada4e7c7f10dbe1eba1dacbe911b60ed2209cbe70826316420a49c994ea28ca4d9cbe10362090411c484994b629945fb46bf97d21afc80b874112ee21221a5c3611c2a2f845ef8dff117e0d2c70e8e30926f1afc4244735926e1cd2206c6bf0819108e49b84228dff0d8437f45b1913e16c21f0c89f07c10fc61b0833b07e23a6a1fdc89f07f51c7e44f871e875b0d841d649af86c20d2a0f3c33b06c2079a1a4c3610691101e19d889f06c2101c7c843af86c2227c19d83ae86fb0cec1b0889f06f916ce19d889f06c216ca1efc33b06c2227c1ef8f6a8cef0cec1b0867692770cec1b083f11d290f6e1b0833b07b50dae1b0833b06d50ee61b0833b07710cbe1b0833b065d1c1600587048df31afc37c43298d7e0ca237ec6bf0df915f635f857c8b5f1afc2d7473992761ce239bc93b0e6d102649b8408881724dc7e3840a8c8324ec7f945d392763fd225fca650cf90c4632085d3097e0c44331863e837306e434a41ed85ee0e541aa843e83d3)))) (q (q (ReplayFast.packedGroup 6 0x130431f4c2d91ca14f257ec9b715f92aae5558f3a8bb739cc2ed4c2b97c6263c4ca843518531c54270c4d1184909360b48173039e2f8c449867b0ade1c54270424b8496093419f4c258eae31cc3ad487f842221fa268c67b09a21aaa611ce3d04ce38fa610c5b90ef126ae7328e711355307e0b08142983b164480a4c1b9246249417f4c1982e205ac3c78be8982f2fa4574867e8f7b07943de46e98dd216c2049c0ab07d2024a60acbe505fa2aec1664c1385ee034c1ff8306981f293c4908a36981b2fa457481a89817111c60e8448980f39e414e8e7a980b2f9417e80e10599300e17e81e305b2032c33482d29803099c6468be50ce62e4a5ffc8e90b391a8e17f89c10d4520b631e85f086d735845ee8d89133e0daa1dccd6107711a0e72d8e6d0d05099e133882d17c92e160568b8497fb19047a34bfb97ce297c38d856097f30bdc055843e9053209c41482fe97e7034c2e14bf18cd22fba1dcc3b9065e267c6c5453d97ce291c29e4bef83c62fb62dc859c97d72b7464b8ade97b7114c05186b097b323f44c34bd787623a0c74c4bd587ca0bda5e9c0e9062d23de05c8286913f10fc62c84408b7b2334559442388ca244c22280a3062d0d8647b8be681171054045841c86772dbc2118361113e0cec2de8fbe87632dbc1d845b196de16c21e1cb6f07851c765b7871c86e72dbc1b943af96de0eba1becb6f06f90f7e5b783de97a32f7425c83e3015a1ac41b7846496bb2d7447f4bcf97ce0c5c232834108352f365278a3e97971f3c295450f84c2143a5e4c85905212f1e1a68334978b111422184c711fa262a5e1c7e915251d0605f80bd043d1afe8058b15202a1afc3a08fff126e3fec151902497832f9417d82c681bf037c0308032918f107420c8341118d2efe30b861b167d1a1630d868493772f943348b9287d70fac4dd8be680f72d2c13c8211063101de03b807b050d2ef603b807d087d191e31c864716ad2eee24b83e309252ee651b8bb7995228ea1e4ca7507912ed65b589b116a52ece1f183eb074d119e4db8466975f2f74033886a975b2eac4e18b4e934f2f7c02589a6973b224c4454b9b96ce2f8a5ccc85917c52e5e4748564972b16e40f1859a97272f944bf8c2110ad2e4671388231c5122264448be28d073a1472886e28cf323a433c420f830e083c3414ad995ae32ac56c4b8f948e246c51d4b8b94e20bfc4908a3a97130bf414680c1050d2e1617e8286951b2eac546454b94de152a5bfc1bd11012dee417883105fd137e7a784df1ea12de65f082fb03de11aa5b9c0ad097210fa5b7cea711523a921a4c3491c2a38725b6cf671eca0fac4dd8be696d32f8c5b3867a91031bdc4404b6397d21f44472867916bf32ac21245f58a7217d45ab4b59822e046c20d4b4b97d21a84648868a905b20b45f14b3f848e090c5fa4b3997ba12e41b74b3797ca035c16c822d97ca08b42484a0b868a282a595c3e71552282c5f344db89b62f922f6cfab1f5a17b47c686ee8aa32f7c366855096530fac4db8be68aa306042a84b2791b6203a4bacbe916ca1e3c4cc8a650f9a25d212ac4ef09e22b22126c24d04aa1192592c9c314e228ca591c6c70eb52c865f282c9184a0b3a431c66f10c51c263848e651ce12c7e5f48b6708492c5e1f583e30c39297652389b7147d1fa65f18b67037d1ede3aa81b30ea506460c881830ca11ed62ee8a5c8eef2f743db87b48e732f84228844d0ebe1dda39bcbe90a662fdc5b886a08bcf2f741ca84b90aae179a2e9c63d0fd1102e20585d287c3102c39b43b187620f821d6c3ad1c690d261a48e368ba7174c39c4b158ba64012201c4231f4e3efa1fdc3fb113e100c79c4af787f63cd2320c3fb1e65108e211864088133f0c2044ac981c62b22454cbe311512b1e0b48ac681633234058499993322fa20d5c9b70355275e52f8af6938f16e44eb469b92321a6a0dbc1eb036d221e25a88868f0b22cc3c2864c8f2719ac3c947618ec22f9237ac9c70de92c465b28a8716a11dfe544877e93b720ac5f1403f870e00fa009c00d0025189e29c862683af01840eb49c5870213bc4ed472b938a1caa509c9cb14251eae27887aa8d331a645f349a193422f82325c64b17c92c2641387c50fde1a3a3bdc9b50ef50cde133833710f20b1a36cc6ff0db12c0e3398b5496032f74050814686af0f8c1ab4aff970e2d6257ecb6b16a92bee4158b5083572eac0d54af9865623fa57bc71b15e12bd6367895c95e7142c19a4af191ca2ddc4f84aef93622e1c46a4aed97c61c6c450859295c72e1c21c4acb9f821022563cac717d1019603280329593039417b4ac78f1e1f3c3504ac58f921a3a55dc0d901ba0bda0a4cbdd028e303c0a447358e6a1cda0ebc0c903ae242255bcfab156719047de842282b7056c3c48bdc95631d5c6388758841f083c18c4aaf9b3e36740ad899f17b925de4bb85ae955b2dcc33e4aab9e9e315c7a84aa993760f9c5f34035924200d2553c95117c1077e5f081ef03bd214653788508cdb19b45d88be4954b29d45258a3e95472f7c1108c0d043d2a865ee82fd028d047608e831692e32f7c3698970953f038c3804a9d94ea2f7247bcb6b11ed2a6e02884c917e92a665f487cd084927064e089c505fd2a4e5f48b6713312a3e3c78ade951b270c538861c948322845204957936e255a1d9c33d0765) (q (ReplayFast.packedGroup 6 0x33d63ca8a2705fd339e1f08ce6850723a42dc867f084a08241414cf387ce29f2027cd9f009e3672678c8e912bd33be47485b9046d33b62388c5319a916fe36785bf0eb129f631e8a7c99d70bfc3ca87c908492a7654e8a3a993718f41348c9a8d1f1f0c34745638706038c072850b172910165c3856287af0f5c2024ce9940619ea673c4091081209e36482fe868f2f8c4138893068d339619785e099c73d1c670cf5d18a5337e053869092fb2f940ea897c90973e6c378884a997732ec8124cdd8cda199c52383a699a70f9c19f844498b329bc5c74c4f9f363eba2ddc5bb0bb232ca626cbe31899231e5f384a7118d1c7648e8c5887f71c741fd437386e60fea38fc71d0e3d13a61b9871e87db13a41f643d789d20f5a396cc4f0e5931566278f8698a7313c7c243ad875a31521a4c34918a90f0e74f83c2982738cc629405994ea01621eac8af18250d961b283d4978b1c4c5e2453d8a7a2f9a219c43317cd31fe4158c7e980709946014ac782de2b1a173c8a905cd13fe36284fe902320445f3492192421f2a4e7c91d139d06de0db8be08f0b1e145ee406b80d201aa0cec6d70339066e36b819a8193032446645b199a616c22f7c49b0bdd336e523896090973ebc7d5884a99b3297c2cb86c9105118565ee84b9015a336430a876499b32f7425c8c6997ba0c2c0568c691059298e5318aac971b2fac5708b8d0acd24ee49d85b09893226c44785328dcf2f740ad8c488d073a0c37343f19cca1a0a1d8c3f10761335e0bc82fe8cab2f7429586550a6d33563978f990e6a3ebc5658841a0162fa47fc82a310811b8621889d68947128c3704cd39ca224ea668cbe50cd6099460248cb9196102217cc2e105f20c8a604c21f181208721a5c34b18a507b631c83f917ba2dcc1aa84b9015a20b4134826b01b618540f64ccf84ce1ff21d7cbe11c2a22fc1d74c5d8a561d6250bc81118ba275a46fcd9f02c2367229ec8df142e14f2256c4ad17e9239e5ee80ad026201a40b2c43f13da23f41928435130d058e6ce816302c910f65f1843d11ce1aaa656ccad17b9333604b87d29997287c5ee413182622f72231c29d08c5332657488f115c1331e25c8a7c998b0c2c0a04a1f815a0c2c50f4cc382e605ac0b889a8998339e473d89dd05420a742f24cbf962a40521d4c069075132f616a82d2997740542048590830b06143a94cab91fa227a62bcdff17be2f8470a88bf195527be4f78c5699733d0c6594ca38972328a65bc3e3067e112265ace9d07852fe67188c52872b0e545fc44018802328a659cf5918ad32c602588c8995b0c2c1d0438b87161e3a655c5e1094532a65238a34994702a421f4ca182ba050a376ca5f0dd9326e0da85f09933128c72d435b913e041c2ab843f11fa0d6a64bc4a30dc517e61f1855d88ca1572165c5f90595324e7988f42991f3d6462b8f8088672d942194c8d8a622d6a644c78f15b915762248445069e1572630ce9907612db60568b8882cb05945fa4937815a185204fc09f0d21212e1f0840910831cec2c8884b126d1bb621a88408bdb1b3c4ac40c99f063e542f68b6d1f5500fe03080c9007d110617f83dd8dbe0eea1eac6ab0d5222a4630412f87ba10f208ccbdd015a04641a1812f13bd05161fc849d01ae124a08ccbdd028a046450f4131815a287a08cc13113bd01665ee84c714de051c2168059023211021bec37d075e1bb41ea8f268dd71bac3764c83943e2f7257dcb6b15f5320673c82a11cf531fe5f2826705fa0b1a22cc15908b2031263ec6cd0f061ab263dc3f9093a1ee263bc6dd0ff2260a63acbe501c22182638c52b0d591586472856098df2e045fb4b2b87f22caa636c26704ca1a72635ca75147506160c2875698d308bc0a043478e362ddc1a348118e362042632c1c306311a560de86d70d29118e150831688bf118c18b8fa108be3e8a477c16b11dd30ae190874e886723942194c1797d205a40b787cf133127c65f488e3182d149e324863d0a4d195663f8654908321043678574847f297c5f1871b0ea61b3c10184e11856237c62d823f13e1313638d8a5f1206239c4c784e085df313418c405585de2f92011c02300a90bbe16a82ef059d318e1be86ec98c31b5c10f4c5f8d921d4a62dc98718ee262a62cc6df0f95308e5f282d505e212425b7c9ad14de28ea456cbe505aa22b25b6c5491eed1bee37d82ca8d7f29c451d4027804e1afa19dcb6d1846358419d496d984635844b64937804e24da376cb6d0dd90fc66b08c2307e11cb65b6872c88e32db423841e79ac2079a203cb6d1ac2308c5b7840686fb3584611837c8b672db46118d6116de16ca33bcd610ced24ee6b08c2312750f6e6b08c2307b50cbe6b0832e8947308c251470598461c12005cc230016393473144e9804e13a2165c0270595315e5b68f6e98ab308c7244c539846391a627cb6d1ee1204652f8810989b23c43cd8c77130d154e2a9867098971b7c4c0456391f62b8221ec563087a133a02ac0550065097612e84d0989302840a14c4797ba29ec40988ee87bf074c1088adc875f308c5b68d61075e1bb455583de9267009c37e8932988b11945f34c4396ce2f8a61ec7c9163d30ee06b80cb17562f7453a89e0986f308c6b08677094624f41ed46e78dce0ec2619cb6715f530be1f589b7083504761aa844280b3023c02c811c8983) (ReplayFast.packedGroup 6 0x227c263851c9ab72f741e44d59835e1ce26abc9c3141d27e65f2882b112627e217cc1d90e9e167c08685cf0f6a039c4ef82f89aab13545ee4a1994d229cc5f08b3d1692286458e880294332cd459e8b49142206f428b8c490b3e1d5c4748a189aa72f840ec85df1a59354633389b70cda291c1d34d4f923629726a6c1bf10fe0c6268ccbe10bbe019c68c4b958cd22e52047c08f010211120f4c1e900c934765f081d51a3927ce5f389f3082d352e5f3809113e63512467c6ff17c2385470e88ce9a93007c00c80a308ca1112042c07f010a105a6a3c71b14961d5a6a2c0910112105a6a1c4530146053c0624d4187721bfc70e8bf907e134fe27884ef01a934f681289338b5e24ca5d7cbab136e2d4225ecbdd097a03845d7469986c6025c34c4d3ba0162b02662c5d709da182a1c5cbdd0f1e0e2c36e864c981307642e785ab0b3915d62e7859c8413109433f82090ae92bd64ca8af49277399449d421994f61ca450240a797ba029c662410d98122f7a084c109021a086206fc2f70e02037a4dccf27120d24ce37e89330df62ec41eb47a997ce26e43d4464f91ea193a425cc530e62212a127ce271c522f84468824e9a7306bc2f84d378c9202b42ab474787c61d1a69ac8b317ed2eb65c38bac9a67119448f4d3184ce2f02697c445098e2602696c24500be13ca686cbe316ce1aa25dbc5c91a192ab65db89e0949329245564d2b936e344a5b1cb6317d134a627a82509a2b07bc68a4d27806a2f322e2c1bb0b891a5e411869699f70c0467d4d2597c62fa444889f70e35348e27a8b509a4311c43974a63961a298a68fc1af062d347659f823a860b2fa43e68aeb0ac90bc617883049a371b5c3a84d198616187a4e9c6c711010a5e5f488e5052d27464e889d303512d8e5bb8b6283ff22640ff8c7085af0b5c1694c71913231c224fcb0f0fa2127a68bc82b1756119a5b1cbe9161e2d8a68ac66f0b39130632184c0852f0a5c36986ac9a2720ac688cb6b16011b9e32681a3071505865ee86e702c1142652f86d30a112a6644c888a92ab2fa458787c71522127a127c24f062d0a5e3698a5f17d22d9458781a91532255414b852a96bf026c1c6467996be19e2687c30b08d534361958bf699b307cc66c4cfb837a0dc2467c8cf19f324f45fc413197ba019c185813089af055426b4cf3a05a16ba1c4c389063133c65f487cd15d61a32407c035101d338e81688408c6b18d45fa438b95ca2b9c1c54bed83b22fb231dc63b03760a1a66ec89110521a72189c5b90625233e36c88cf18251f063eb87c082632f7426181308f3b22643ce8c7d0f1d33660f582f699a312d42494cb19056224434e4ca3932a221a34dca950d352c065aa8caf16a127b65ee814f160118565ee80cd17ba0c2c05684b913d9036e5ee80db0c29327e449869c98f73a0c1e14c698c82338a62cc6cf0f061d520b0c161062d245e52f891697f71b3c3aa4bd997562bf25c7cc9f17f52dbe7ae872c866f03841818336953b32c45ef49d797ca09bc06c82cc922f317c1a249079e76176437548e794be1b242844885885e2e5243bc0cb15390fb61c18b9486bb0fb41ae43ff8c7a0ffc309423f847e2fa2436cbab0995219e5258b6e907333e45f14719924e166a14ac3f90529180648c891d19d5058e0b18d9e876339941d845ef87860fea29ecac70869103e449837e87bb23f447d8b72866710d41774295897229f211fc8e5163a33745ef8a4717c2177c48d877f047e0a54362858d19f618045f18b77158e0f7458e85df0b1a18044728b770d8a2b1c19983f90c7a291c20780ad097217bc29e844487bb2f7453a86ed147e1c644338af1105221dc43681ad07b90a5611f8be11236291c4728cdd17be2f8c5bb8cfb052a20ac433888508fe123c3ea8bab099631a214acbdf148e246c5bb85dd0b9e07644728c59171e131c53a863d17ba0c2c056813100c2016c11785f1051209a413583ff05ee29f421f8557012203fc18b859b110a0a542db833f0ff50f7648383dc8667246c5238a6f11f620e41994601948e246c27d84f911ca31645c784c714ea18f45ee8be30616075c0638b770a160ffc1358a7d11ce1adc48b45ef87f213e427d80d5123612e40eb87b918f6243c28585ef0ff602a41b18319086a1a444ae860102fa2f64651486796ee246c52388e50ff61c6441c840f15e22f740e281ad038e29d433886ab10ce28fa376c4350dda1e6a442c1d90b3633c4474888508691bb636e843a847f2f842ef891b17be076452388e5163a33746798be316ee204450b89d707de08fc36284f909f62b1c68586210b2e071436784350f3610c417784c71a1908fe40883ef13ae1c6c50b8b770efe246c52388e50dda224c310859719b20714367823f04062f742188d090f351bb60ec8be519a2153c17d826517ba123c167859b11521c5c3764d0d94fa2f72685cbe51592153a684c4c714f9341e5828ae50cfd34161c18c209a0703242044cf39236291c6358bdd0a9628ec2638be31022285c67946ed96ee23a42dc88850dd933c60ec859b184233c2207c3ef09361ee42c6863d07de126c25c87b914fa1f542078612966f2f940f18b369a03131c52e4cff95ee3d1a67ec50b0c251ae613586b899f72f940f18c03166e2a7267cc71b1126080a67bc6ef08051f4e27d850b07fe1f4a41cca091071))) (q (q (ReplayFast.packedGroup 6 0x5e42204117916a115a07ac7d1163d026e5f081d9013600b4290866917ca20ac07a86070bfe199c32b86610cda08e408b831b04b6075c449850719de0cd412589f9141a173c19f851d0bd60574078829a866b2f9422284c70a390a6e3a0846484a710dc17f80390d79045e11c8be103b2026c01685210cd22f9441586070bfe199c3368c9f11260cd421b81170cda199c3348be5072618242ff802d17c220ac449850706020cd421b8c9f0472076429086070bee195c330834117d22d9c1298453049627e450684610b9e06f419f800705362f8421b8cc316ce2f944158893193e2cf401c8adf039635340018d39062d0a6e35e83a705360bfc5298a451706072c29986a084a727cc12983650071094e1b184370d7a0d6417f41178a3a246c2638a5b1a9200e40e681cb04a61d3c3af811684a7199c33686691236296c59e8517166a293c57a8507060211841298d4c822f045c3574393936e188a1b2c36306b10cd64e68a4f074d0be60448d4a847303d404d8be100c2075c33486070bfe18243338be50a3a2f8402d84c71a92155c69c83168137199c3368a6f13861872038cbe1066a00b429080f50c0e17dc2ff86090cce195c633866d06ca0e4c11c89b71692272c4e68be701362f9c2ef81d90b3e16ac4748be9163e1b5c3e482ff006a0c6c51b82f903161c4c0388a0684730d94333866d0c39026e2ef81d90c0e17fc30486570cc20f14618841f0e26114c125809b04720e341de83bf177a004a20fc0ab014a2d7a1e2cd530bbe07641aa855d08ca0efc389861f01560e32038c07105ed0e4e1b286670cda270c30e436594ea04c419a435584820d5219ac02d0a4219a45f2882b01ea181c2ff86090cce319c3368c9f11262f8428381d906020d841b28b491386293c1e28927072628dc26383350cd22f9441588930a0e0c045f085df0c0e17fc32b866100ce075c20f89f8866b2f746a987670eaa05dc01c831f071a10ac055833508890f162ef81d90b3e2fa44748cef0789107e1198624880308dc1e2cb1f0f9200e21cec5df06f625421b2ca4f074d0d865f389b706c10d560d7823a866b06bc23242f997c2177c0ec8d53054f2f846ac846485372d9c37b8b5a83af028c0548334811720ac4488592810b0d8c5b4402d8cce19b401689b7148e0e9a016cbe103b219a45f2882b01ea181c2fb85ff0c12199c3368be7010a249c2c3858f03ae224c34f8301005a2f9441588930d3e0c04493839d17c2294426a8a3717ba131c2c28d491a720c5a016c41501160d8c04d874f13f208ec034802d078a06f417b807105362f9441588930d3e0c045f081d90b0a34e418b429b97ba1d8453a89c909aa22d45a48b3d166a18ec1468a53148a145c1b2843b10be0a9a0ebc00517ce2f944158c9f11260e74227891f083a0a6c52889131aa902165f3866917ca20ac30385f70cce19b4042800503ae199c3348be50bfe181c5f382f9122629bc28e42f997ba29d428e41d783ae2f9c30385f7089e247a0ebcc9f1126113c14d408597ce2f840ec866917ca20ac30385f70bfe199c32b866105f2224c283830107922f740eb8061010a175c2c589b30a320dc42c286af0e9e108c29d8d45096611e459f40858cda199c0428b3d149e0e9a042c0851692293c1d340858cda199c33486090bfe17dc3038be105f20f245ee81d700c22f9441588930a0e0c0464f81d9010a34e45f0408586aa11843a78d45010a0a321aacbe10636199c30385ff0c1219b448d8a4f0a4a296c01282ff166a07340e5841f0a2e094c0018d4c8537105c20e836314a21d4c0c28757074e05dc5a48b3d166a00e40e681cb0a2e213c1088c6483af19b463386670cd2198432b86090bfe181c07a8be105f2075c1e48bdd17ca20ac449850706022f9c0ec83550a3a131c6a4809b0e9e0bdc0548401088a23f422684550b162a9c18b8325053628645f4441f97ce11942e5880286ab19b43338a4f074d075e5f38be103b219a45f2882b01ea181c2fb86090cce195c330866d123e092c22984551236026c0eb8bdd0ec229d44e48a3716922cf459a8a51149a290c20a8363012e0bdc18d803d00720d540158be90f92357c5a58d630b110d5601e8a43149a2f7453a891b03b2242402b806500d20c5c1928bdd0876264c21a81a3116a04bc2678be915ce2eda0ebc0c703ae333417b42f98cce19b417c433581360bda17cca6f1386187207ac6670cd217fc3038be501ea03fc28e84c714ea29bc21f80ad17b903d63368c670cce19a42fb86071aa22f8c07a86610cae18242ff8355123e2f9c0008bc71aba273419a841f084e1134228845317ca20ac449848307922f8434f8bdd03b2092c1808aa7062e0be42d5857f09c6277c50882e11941358e299830108ad358636b87d1043d357e41588970cf6164c5014ca181820c8a1aacd5d166a0cd45f28bc710562f9c64f889319422f9441588930d3e0c045f0835511fa107c213844d08aa092c6af8be103b22f94449882b064a0a6c28e83c917ba28645f44d5f954e1192650c417083a0d8c528875302ee00e40e5867a954f2f840ec83c917ba161402d8ca10f692866527891b14321c5421a8385063220cc6488af48537006c34f8301154e2c742e78931037a0a6a6aeca4f074d356e5b38d5681eb19a46a88be70bfe199c3368d5b01ea2f9448d839d015a) (ReplayFast.packedGroup 6 0x1c3a022cbe9124e2eac02289c314de28fc5274165975629d44e78bae808b011418f838f0706249c5f1882b16ce067c35788910fa22c3c2b7844917c201141c78be310562eac0cf88910efa2d9c3e88927091e121c23f816517ce097c58781eb036a11dc2468a87031a163427d894d06aa30cc2128465042511262248a2300721b2c2504449950e22444158b670fa215bc5f08bab161e1abc0da8927186620b4476807b17ba10d436e8a750875084e2908c2e833f2f8c5b3882b124e123c243847f17c20e3c022816517ce07ac0da8bab08ee12345ef819f150e06342c684fb129a0d5430f8c3316ae11940348a29170619245be84490876084c22282910be2263c4c98995014a2cdc5ee8bc916b222cc1b18bb7112a0dfa109c19f17be2f8c5b3882b008a2f841c78927091e121c23f816517ce07ac0da8bab091a115c0c586c50b1a13ec4a683550c3e2d5c23280690c921eec222418d97c22a1c5b3882b063e2eac0c586d7031a2d2c5728ae915ce084c514803908ae172445a86df116610ec5db8995112a35322e4cbdd167202b42328a7d088a19245ab421397c22a1c5b3818b0dae2d2c575882b1756075c1098be1036a2eac4168c3284272e0c55a8bdd14ea1bb42658457037e084c3cb445796ce0c7c5f081eb036a1b5c05a818d150e2d2c5748457150e2d9c4158bab11fa2af460581d70872119401c85d30dbe2ce222bc457163a08ec10085a088af1b5c5b3882b131626546a68892833f3e344938be1071e0e0c022816517ce15247bc8f3b0bb239443828e1517be22fc1d68e5d0e123c9c6ff89af1c3a2fe44d5871f0e4e11c43978be316ce20ac5d5848d06020bec185877d1d1e2f746c48895196a29d4197864118ae3d1c1f88f5d18c2314c7978f991e863ebc65988cd0812102c0cf84fb09e240b482b8840833f062c36b819f17ba29d4543845707162d2a0cfc7a1033e34321b6cbab007234a20b2cbab136e291c2658bdd015a0c2c5f181b5175620ac57e8286814f23d4509404597560e641c78be108fe11dc243848f124e1c04055869106c62f4c0a480a7010e01a402286b706da2f9c5f1882b16d61a6457e8be117ba0c2c52e8cdb0ba206c42f38557143606bc0b28293163a2cda022c0ab0d220d8c5e98be101561a441b184a917be07645278149014e0114034808717ba0c2c18e8bab13b62f8c4498c5f18ca29bc5398a290b922a541ac8be8952b0bfc47a8987163a0d542f38a9504a131965278c5f147e00e41ac8be895fb192431e8afc9873190c3198b3e97a70c745d58a7514ba2f9c35b89db17c6293c5e688931396317c17f835917d11e9e2328c0a8b9326544c9898f132202b45f1882b0b920d8c38a871b086a2f9c1928465088a29f420c86490a722d522e4cbe3184a13843d385c8977b17246464bb7899e065c21d4baf80722f3259ccbdd015a2ce247bcf99196623da12ec18504b9168e2cc8c390b45085e10b8bde8f871f0c5a54adf97d22a1c5b387ec8d2b1a2c34a8ade8cfb2c345b0867c90972f9c7bc884a96932a1c57f48f79ff22d2205dc0bb11ed2e2e5f1882916ce19ea34ecbe5112220ac34e4b73960e23fa5afcbe30fa22dec4508b6896bb2d845ae4b538f1e1a32425c54910952d267c686f3119a339a59bc23b129a2f4a589c9270b1d19f6455867c95e71bdc58f4aa797ca1ec466e4a9d97ca19bc59b4a19839a335a044c08900fe0a22506c5210829281e5ee852b06321ca432849f990562d9c5ab49f780be11724efcbe1060616123e2cbdf0f8a25c24adcc7312b5095e18b874f04ae0da24e4cbe103de177c17d89b389e608ec02f8d1e92a3148420d494d847601241b8433194ea0cc211acc3504691d5e44987550eae1b3c38a878e923f114c20c4913837a0dc242fcbdf0b722a72401cbe90fa22d9c13c47e797ca2eac415825b19b91af65b38b528d732d945d746af97c620ac5f187d111221fa231dcaf305ed188e04b86b887272eac1c9460986c627da1dec3bd0d8e169a1dec3bd1836272c22046078fa22d9c34545ff97622f922fbc92718d50cf65f383e5067a106a2cfc1d90b39164e5898be88b1f23a42cd4589898e12e451b429597c620345f3411b97ba038425c83f905fa2dcc14a80ad06de046c2c3cb89062d14ee09c8135026e2e2a23cca4f1205109e13382650871107e47e88fb088505565ee81550966051a1dfcd4118c106c62638a6f088900b601681b117d22a1a016c02d17be2fa43e88be2877b306c4e44365835e08ec0748290866b02b4145425f86c61c0c33d41d79056097a0d8c66d0cce06c40eb8a47074d08e60458be283af075c5f48b6717c5075e0168bdf0cd22f940eb889117c5075e01681b10c0e17dc33486670cda2f7c0eb8239066a105452883a6866b0d8c33d423997ca20ac5f141d78a4210945878be8836319a45f2802d17be272c4e687b10cda32c45f140b197ba031c17b8061068500b60168be280df2d34058403b80de00ea060cbe1062e1d3c0608a1081372f840ec85d712261614038cbe10e9e0c5c0d88a10805b01c45f0802d0c121ff45ee40718cce0f22016c6670cda00b45f389b7148e0e9a016c071005a14843348be51056199c336809b17ba1d8453a891b0c3a04f451b8b49166a045c5218a4d1396246c53a8be91a0e1e5c39b867f0fce1f244a6843b0072)) (q (ReplayFast.packedGroup 6 0x6b618d850b136e2fa45b28363012e116a06fc1c5035a1942026c04d09f613e406a8be90c1e183401680df17be170c2e484ab093610cc1b180ab0d21037e5b18be2809b13ec27c80d517d223945b2860f0c1a1b1401689b703ee127424d84ab17d223945b286c5116e082424d84ab17d223945b288b701be2fa4255849b11ca2d9445b84fb09f21b145ef804d17c108264ae853d17c507de2e48be50b8607dc5ef82c909a6220c21240df97d22c3c3688974809b1ef417b80d5121201a4026849d09562fa447280df04be2f7453a8209128210ea2e4c3f509262eac680442796ce2a1c21345bb95760c4a2b1c8a911260b2226bc4b917750eb61d68e27069226bc6ff8dfd187e38a2256cbe117be076c3fa4209903e0822200c40117d112363008be887b726cc5f041ff83fe2f7a0b0c78902c107a66758be8802300440f440df99b2037a1dfc3db077d121e6138562828b19ac0a2445f8e06182222bc60717d111265c38d3687eb2eac4ab43999a1e2f821c8cd2d17c10d561aa8be086a32a24327432599622f92189cc9f17c90a761bd831284ff341c5f4427d81ae21da13dcc2d17cd09de5ab8ca716a109d61fa862284e302646a1425f87222152126c8ab14c5084e4de869a83d72f941328054833f12b465b418d803a0064127411786020a1a059c29d05421792045c8b51a6901164e68824806f24dc5ee403194862ef2013cbe1091a123c1cb8399014e2f8423f84871756011413387d517c600c4140827f035e02cc1c78f3b070617647938399072e01144578e8f1ca21c140188e6504e639e438684e90e4e2f840dd827f18621f5482b82671756385423f848d091e249c4688a79075a397452e8e7117ce3de4743854908e232d43208f471eba314c39880371bfe26bc70e8bf91cb239b47418c611e5e3d0c6598f811f363ebc5e689c31f1a233481684090816009c20186ef120e1ba43718c57065e0ee46c4808b1ae502ce6958be708ca2fa46ad8444814f2f9445788568117016c0a8814c806301145f1826717562f84018877d112500c61c78f3b070617647938399072e01144578e8f1ca21c1470a8be1011623441d68e5d0e1213a43938bab124e123c08b8a7514ba3de4238826717c600c45b38be88063174400187d520ae11fc246894d163a16042eb902d20162c044e189cd014e2f7c6ff8245135e268470e806900b600c45fc87dd1b12280c44b821d135623f4478832f037e02cc65a89dd18ae151c3768e65072a19041f886e3049a19247a38c610dd2266c7ae8f2f120e16ec7fd8f831095045e5ee830b1671022e1cc8397008a394438288af1d1e2f8c3ea826707060e3c2ec8f271e7638545f0848d091e022c5ef8dff117e26bc1d68e1d1cba2fe438489ab09d232d439386411e8e3d74396811708be097c08b8be101162f7c0ec8399072e01144578be30faa099c5d5838f08fe11dc243892714ea29745f38465031a067c62b832f077236246b980ad1126141c5e687711386111460586490c8618cc47e81eb08761f7421c899704761b1426b824309c6182a0cfc38f1e760e0c2ec8f2707320e5c02288af1d1e39443828e1517c2022c5ef88bf075a397438484e90e4e37fc4d78e1d17f226ac65a86411e8e3d74396811708be2eac4938a7514ba3de4629873117c6099c3ea9057091a0fc46308f2f1e8632cc7c08f9b1f5e067c324864504ee399473c86e30dd2241c3788fab0812102c0f58b55138640b47c68212833f2eac4938383071e29d452e8f790bb23cec7938399072e01144578e8f17c2022c5ef88bf1c2a37fc4d78e1d17f20fc46308f2f1e8632cc7c0848708fe1f545f18e51022e099c5f3846517d22d9c0cf82751cca1b8c1cc8397008a2f8c5f48b67124e121c246847f071e0e0c79387d51ca222bc747808b022e2eac133818d14ea29745f384651ef2117c79d85d90e0a38545f08bdf117e0eb472e870909d21c9c6ff89af1c3a2fe44d58cb50c823d1c7ae872d20ae39e414486e9014a241c18b902d18a63e6c7d786f11f5610243988ff907c22fa442083511aae302a12fcd8b065e315c1f88c611e5e3d0c6598c550e62097c5d589b71a25097e12f8b6717d1097e5f0845f17563de47c08f9b1f5e2c045f38bdd0616415c4e18f8d17a22334204840b205a2102109ccf7004d07ae5b38be8833f2eac22289c316aa2e1a0c6cbab14ea29745f3846504ce09ec13e844517d2356a08bc38f1e760e0c2ec8f2707320e5c02288af1d1e39443828e1517c2022c5ef88bf075a397438484e90e4e37fc4d78e1d17f226ac65a86411e8e3d743968e5903b22f8c3ea905704ce2eac23f848d090e123c493832504822fa47fc8b67031a29d43b08a5d17ce3de42a48c530e62045c180830b04e2362473c8e65065e39b462b8e830dc631843748f2f120e16ec7c186f11f363ec47d583e10812067c03484f30bae338a0cfc1a3086a10ea08bca7516ce2f840ec8bab06aa186458e8069130a045c5438b010896288c0c984ce831b2f845ee80ad061628440a08069150e2c045ab8a290c920f743ee408b87320e5c0228be3112222bc1338bab01161c0418e818c806f2eac5f1825b112200dc01c8be916ce2c020c6c25b17d22d9c58787d1006e2432053cbab13961ec434e408b808a099c1cc8397115e2eac5f1825b063e2fa4053808b05fe) (ReplayFast.packedGroup 6 0x2fa415988fb0a0a1e3c0ef8c768a0b13b43628be905662b8432480770a160c6c4e08cf4851f2f745388aeb15d21e3c29586550eaa21d436089c11471095e5f08bdd11f60e2c6238ae1171a00143248b810ce21414143828f11fe01a404189a10e9e03a45ef8b0704ad0ec672883b089cf1b1407280e30a162eb2087c8e90fd9033e5f48b7713e22f2c2b2402f805e1b1406780d90a162eb2067c58d005e1b1416182b3021e2eb428580cf17ba29c44938be9149e1e8c23c86bf146e1e3c43e887517462ea4273806904ee1c744e044e797ba29c45f489210c9a14144e089f513f62b143e487d7169619545b88385134623fa13bc9131589043e2c6802f021e249c3628be905860acc0718ac90a160c7c05c837116ce2e1c034827709ce1f2c26c484b9eba33b22fcc4b50bf117d632485f490832cdc148425d97c62f9c4db8b6b04b91d3660385e513b91a9e5f3846513e51a96352874d0d4d207e5f08465129a016c2ee824b13410ef63d883bc8feb1c5461247e7963a16823eacbdf0f621f1658787d112e11f0e5ee805b183d0eee5f081b50c3e253403541b780d206da0b0c6c707761d5403481610bd51ef638787528f5f092c1ed47a197c209144fb479797be1fbc3e2478d886e029a395c70f0e551df648d84d48d031b4c3404771975626dc525891b09951cde459839a8e5338545f08d73133e30da381c1cf0e051c960f7878d17c91c365f38099123d010e18b874f00862322385cc9112b11c0e0e9856e85bb0b7416946f1939627345f287b10fcd1b0e01685c88d7b2d9c5f446b78a422fa43c78a870d4111a60de81b505ee0c743d882ff086e11a2331cc810cc51a8e80a873d1a791a7664386868d370cbc1dc8d89007e35ca0f9c9b7162107965f081f300c20e62020c1e5070e010234cc2c304aa166a33cca871865164e2c986788cc727740018c07062d181e09a80350c0d19661c68598811b2f8411d8c1104790206040808d0511193e17f88f30d45167e33f81a911d2167c5ef463594ea246c5e6462b91d22c742d046238dee30ca142c8e9050918461f38b50813b2f8c1bf812f16ea2c2c25f4095812a0274348460980b60d0a302cb0f016d161e26286108a53256425ecc9112b911fe2e785dd17e911264ca843a884f19242248d490b0d0cde4ca88a484ef21f443c827683ff1b0c0fdc6db077504b609c8c210ef22f7c47487b10d8e07fa07ac4970c0902de07a8be8814f2e1c57f8c8b169d01be4e1806f149e152a03ccbe5115e2e4a037c0790c122f943378b8700de1b7c5f08bdd18ea2f8c2138be880f301e43048be514de19bc49288fb02f207ec4c68981132a0e3c053833702de16744748adf17c5029e03c8179138629bc4928609149e2f940fd80a70972038447d8981071e26344c7899502ee19bc5c38319025a086450481c117ce02dc62e412d825a281405784bd17c10cde47d89810bbe2f82096c1c5141207045f38759016f0f8c48740a791f626041c7898d131e26545f2866f170e2f7405b816f014e16744748adf17c502de18c82190e52071432840a79302177c5f04079816e18245f28a6f149e19bc5c3831b163a2f840f7807902ee05e42948337014e123c06b80e311621f84096850b04aa23a45f4847f17d22e1c1338b2f12fe22a462c87b70f1e26644cd867f039e2384503447f88722d9c5f140a78c12270c5f28be103de19bc23f8be50cde0c6c1cb80a688ff34c45c38be517c207bc5e0847f17c50cde3048a4f138601e45f28be103de19bc5c3831b066e03844308be308fe0e5c05345298c12293c4e1807917ca2f840f7866f170e0c6c5ee833701c221845f1847f072e029a23fcb1d116204b430786bd17d101e65f28be103de19bc47d8a6f00de05d436f896b17ba0384181807917c612443f088a911d2271c29440b7938629bc5278925147d01e65f2866f124a0e3c23f8989131601a436f8be1163a21ac5ee81ef10c20c0c03c80b68c432c5c3a5460997562f8c4158d5b17d1181e3f887ae811f2f7431e80ad0616155c0a1808f062d18060ad80c48bcf2ea453989e08ba72f7c3d886808b93175c27685a08b8710d43c787c28ae720ac449877c8a7b19141ca425d97ce292c449871b04ba1882212cb1b0849148e53a8d4e89a70e0c5f644ab8cc6082222dc70f1849109653f852285932f842eb894a84d7256c4af426991fa23ec605425180720942104c4b70c7d07de3158634835b269457d40d58e161c9432c40c784d209ac1c6409783b223aa00cc01f00322ca44db8c450e2501be48e87ca809b1b4c44c875c802706b427d860f09f200b40fb86c517d22d9400989b71756291c472827f09f613e40378b5b009a031c069861d17ba29ac5f18bab0ec214c458580d4809b2fa45b289b70c1e183402686b7012e0c1a026c04d002626dc52384fb09f20bdc3de891b121228ec4888be083ef2fcc5f241ad97be2d8c5f140d5912a292204bc36308b501360098bab124e255a009cbe911ca1b145b2827f09f6183c27c860d005a03544db81ad009a249c380831d06a20bfc4aa8bdf0b8613d40098ba717420c1c5f488e516ca09fc1b1809708662f8c1ac8a570f9207da026c9b7123601320fbc88d0e6d004e5b280ab16b6004c3488b8316fa0d8c5f18359086622342b941ad835a0c6c28584fb09f20354307860d060d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5f08bdf117e37fc4d78e1d17f2397c3848d89065e315c72d85db01ae35cc1f883c307f62f744cf80e301ca23d45f48a87058a0b0c15f82b3055a142c12a905707622bdc1e38b65136e08c4552416592361dc45f3844f08a61d7c4e483370b1e05921e3cbdf17c23e345f38f790a92113c229875f13923cec7a3872108e21cbc1e7902d078d0f3e5ef85b90aaa0a9c023846487133c9c3208388878b292c109c71b0eb90726295811683672f8c415840e82cb12fc5f1412b82d223ba02fc3c51b120cbc37f8349119e397c5ee851d01ae1ca472d85db1ae6017c6ff8e1517c22f7c45f83f10786267c1d88af700161c241fd80e50256038c285905704aa40b40178f8d058a059479d8f470e42123c1e786c517be14140d98b1d17d22d9452f8213175612ec62c87170dbe1e3c6918add169607244d241b397c22fa42698d1509b223a40d943cf97ce3de42a484710e5e0f1c2698b1d084a1b145f484bb0dba1b7c5d58a4f0c6a246c01c898b132626444a284e70eaa1edc5ae85c2878f3de47c68f270bb23cbc7ae8f4318a623da153c0e90e820a420d9c8e511cd059607280e30a162f845f486c5058a177c1c78d15181216dc0b282b305862f842ef87a1005e12d41f182a70076302c1e3837082cb2f9c109846c80bf0f145ee851d01ae04ac3628be9161e273c5d5891b142618d40b284f5139a06ca01dc3e3071e2f842ef84b5017206bc56481071816113c22984651392017c01d83ce8a0b224c5f144e7911e226c6248531074913665f4821309ea1ae214bc899052d12fe3d18ade88db2eac5b289b711ca33bc69144498a56139a1c4cff91e7617647a38727109508c64928d228367293c5f484a90f62226411887c70366095c62c83888033029400c44058bbe0dec5f6436d9756169c09d836c878b038428e43bb8c7a2e121d2c6c5163a14fc570429f8d8a06f42a28ada822f18f408b42878dce2f720e0c1c10e9d045e3268651015e045a09ec6bb12e904ae5f0891b050e04ac5f38a47136e28ea095c2870256246c5f18be917be1f444488b0f1756284c09e8a370ba6251c3658af2825704ac5f4829f16ce2f8a14fcbe317562fa4543882b043200bc1628bab162e0acc1e28804851f223439b428790c604aa10fc3530ee90866324863d16ad02360d7824101190706052828717c6192431e89f882570704095420191322f8c41487d10e1e19ea0e0c0d70a3906de0da8751040208ea0bdc71712e904ae28e812b163a03845ee84bb0dba05ec16282c30b1e03845ee81b70f02139c5f141b795be2f8a0cdcadf0f02139a0bdc0e117ba2c7425d86dd17d20b0c15f82b3124e2a7c4c581b50ea2263c14886d7147a2e645f18b6704ed04ae07080e5058a0b0c15f82b30b32168454f81b50ea20a44073823b0776080403681a1033500be01780e1051d00be095802f17d20b141618bdd14f606dc5438b87038222c41528405074a311c437886910ea086414f8a0f02f6087c0178be110c60b1416181c1116223ec5ee8a7b0dba12ea0bdca0702f613640e48d4c853f2fa45b38be2843306dc5c3821f005e2f84431812b17d20b1416181c111620a946238875150e2f744598869080a2b9c2c7842511f629ec4c584cf16c212fa0e0cbdd005e2f8410f886314f6035c09582c505860acc4938a9f063e06d451e81b9170e23ec5ee8a7b053e05c43c08a07184a1b7c0e084d904310a7e53d829f0dd906e636e8448836f2f740178be1043e218c53d812b058a0b0c15f82b3107a175c4938a9f0b4206e40db88e90dae28f4164820117be0e2c36988730d0e068c411846d00d22de210fca8d17b9086e0238245043503a607380e9043d139e44987f4882f293c2a5438b8d022f7a1b4c18313150a965438cc8839f17540e7429f9162047c493846c839f0e3c2cc412b8256073c01782c505860afc1598be1107a0b242eb82490b4223a414780e30e0206e436b8a3d04022f7c3698686851f29bc28e41cf85860b140178be915d605bc0b48b87150e266c20281cf0c56266213bcbe3105615ba12bc7d70d1d0926124881b17bd04ae5cd8be8805f00bc5f1411f80d22c741b840cf8cfe3214346407d946e329451a402f905600ba03bc7d1102900be273807d09f613e455d802f10fa2f7453889e0805f01f427d84f915762f7439580d309da139c01786c517d20b1416180cf149e01da067cac5023e04ac5ee8a7110ea204c5d48ba311262fa451089c1145a033c58e838b17d5033e2ce80cf11d220cc364878f021e1d544ac8beb16e20a7c47f412b97ba2fa40958a4f0a7504ae17f88f9144d047e5f48ac50e5629c46938c0f1381033e2ce8bef138e1b1c5ef407d8d8a2eb203bc4fb09f22aec5ee872b14e2034c0de84e7005e224c36282c505860acc3f98077138613b43eb8be90f9213ec27c8abb17ba034c44987f314e206f427386c505860afc1598a3910ea2e8c5d48257163a09dc015842b0a1501de1478b1d157216741b880690056142c03e807300ee17cc31b862d019e21d401a8a36819f23a458e8bdd17d22e743268ba317521e0c067810f190a2dc434688ff0a420a9420b841506d204ac08f8d1c851f13ec27c80d311262aec5ee87f309da06f43628be905661414034802b0a1601dc324828f15c223e449082fe8a0b13ec27c80d311262aec5ee87f314e2) (q (ReplayFast.packedGroup 6 0x10aa04ac095062d196655788df0bca15ea25ec435097a122a31fc5dd098a18fa32ac5dd0c7d0f0e24d83c28ca72f740338cac8c97133c0cb898a8c772fa456287c9157e1a2a31bc30105f6192a2b0cb770ac118d65f18a0314a918a65f48b67150e2b7c18c8c91158d0da61b489808bef1b4c3db45f3917e2f82216c91b13960d42105cbdd019610b410545e397c2019c2f184848bc302bc32845d58c5619fa2e2c69d0d11170e5678ad31315170646d82fe80e31c54254401f80ce143200dc1d90042007c00d85d700e1169e3338d0483f71b040fd459b9a2e32bc5ec45998cde27aa2c6c9010eb115de5f487c90f3d09d613a850a8adb2f7c09c8135161e1b2c2e9456987ae19cc1ae41e9870607a20a3cbdd0972051a2acc8e90b722fa45ef88a1108d15160b98b9883bf2f8403381de8a4b2f8c450856c87d722bc66f4235846a0dc202ec5910d4500f60a8805d0299004617b838d007a00421edcbe9150d0e761f589b70a8a302a179c9ab196902365f081d501190b0e3c38a6d0ca10ace2028c670739085e1798cbc836f0e0c2fb413d949e149207ec4c714ea320a06ac9cd01a903de481819a805f2f8c1628be9005e2d9c5f082c30bbe171c01782c505862fa4142813d0ab214842bb88e117c2246c52785df01ee2eac01782c505862fa4142813d0ab2148446d8be11236293c2ef82b301ae03cc07e890b0a4a30bc3ea84530ebe113c1ed40f790662b7c415889317c22fa416182bf055a0acc0b386af0e2a06fc5ef84e10dae03dc06981b7042d156648d803b12d209aa09ecbe917ce20445b288e5136a08dc09e453f811a14fa2a2c44f17cd14fe31e853e81070294041828c8a7f0f9c2ae4365811a2f82088c3530222302a10dc21b17bd00be01d802f01b229d45ee40b986ca2f82017c53f175600bc08386c517d20afc06e8abb0a1602e429d89f917c514fe5ee8a75007514ee3248b84805f00bc32486c50c062fa45d589f917c500be01782bf0a762e144f480b902222aea29dc03b14ea2f7229bc97b15ad00a629980288a4f30f45f44517950e075a282c2db0cb6170434244f58e421c8c5558f46881f2f9c19c840e89cf0f9c554881089b3177c32c44d38772178225fca6f13c112c60a780a30299122e21a85ed11ad12165f081bb142911b65f383451021103e010801d1a662f9a1fccbe911c22ba406743f195ea2654367870a879f0abc3ab43c79c3a2fe2067c0cf17d10f0e01387b8877b2d9c543821886db09944be430583c6038463f8be2856f14ac3aa4297865e08c66c583c883d319bc4b141d3923621b20d3ce711d0d05ee79d85d9197105960d3862881232eac515408381060244222413d97d21ea40f4412d89621134605405f8f9e26a201dc16517d2017c09e8ac30a2a2af401d8bab11ea2a1c096817b106a27346218b5a825b05945f4805f1586145455e812d17ce00ec5d58a87058a0afc5ee80dd01b2074c02f88f117d22bac01d8165158614545d588f50f62169c60d81ff0d5e0c620e9c135106a27341b68b5b169e14e41f38cfc82f72eac1de413d97d22a1c0b2813d08ae2f8a09ecb0f17d104b65d58d4e80772fa4543816500be325447e82c505860afc07280e301ae03845ee803b16ca0a5c1c1813d10f604b40bd8ad515862b4453288d50a420fe4285863b0b1e1a520bdc13d17422fa40b2805f01ae00ec44c88f50a2a05ec0708bdd01ae2fa454382970706226463e8425058a1e04157897511d22c1c34c81330a2d05ee35686c705fe1c44612412d827a2e8443a8be9150e059402f80e117ba035c01d82970706226463e82b3084a23c45f082c5057e26fc0bd8515134a1b7c09687850f7619340d1853704aa08c209ecbe9150e059402f80e117ba035c01d829707060acc16184251132038c07288f511e22f8416282bf049a04f44df87b1056e00ec15982bf05860b1402f8be102ca039407180d701c22fa409e89bf049a2a1c5ee82970706226463e8b65084a23d4478886f09ea2cec36f812d0c9a068c29b828704aa25d44cd89d1160e074c57c42b7953222cc0bd8515134a1b1c09686ad18e2142c3c383050ab2095e583853082f731f45f48b65150e06f45618ad1052229944e88b9913aa2764195817b16e62ac209ecbe9150e2f7414b8383113231f4478852704ae2fa45b28a8711ea1b7c27a8d2316b6142c568858f0a2a04f417f42578f0a095c43787bb0ca619340d185370b8a159c118425797ba2fa4543829707062d9447e8b0116b60fe42858abd14ca14842cd863b1a362e5a01dcbe900be0594070803b11322f7447a88f112360adc02f88fd005e2f9c242816517d2038448d8bab150e23d4478896507862eac5ee8a87015e1eec328887310de14ac2b4825705fe00e426587490d650f0e44f86490c7a27e45f142b788761b7c36e84f517c608e43578b670fa21c3c18c87030f622202118cbe90f9a1e3c3c38425150e266c324828d17321a4c40c853116ba2e8433e82b70d1500ee02f816517c223f401782c3057e0acc43185df1a4a08c45f3844f08a600ec42043b187c61e9a0b2c16501c22eac4f0404797be09140238554866f142c4314231896a122c605412b82ce04aa0b2cbe117be147406b8bdd00be325447e802f058a0b0c245848f090a302c0b2805f11fa1474245802f090a302c5d58e15075a) (ReplayFast.packedGroup 6 0x5e417f86ec88831c5c0e58252800f05e41bf870f0f2a1c5429c861b0ade149419f86d703961f3c003810d05fe306c4d488f502fe0da456e8755057a1f7a136c1db060211aa050c4c509662efa04fc0a104da027c3958be8813f1b141898893138e2fa433c89f90c920c040ea80690c322d9c5f3889306fe1c5c29283630dae1f243a18039179e119418d80a5067a22bc05d8441013d09b6050831308c20284189826d17d111860ea889317d20dfc38a8363149e1b145f3830100d2246c25e81690f9e15bc29c8415083214843af895d134211844b281bd0e0909b6449806909f613e41bf836308820104136830705ed110601d8abb0881027e020809f05ed16ee0ea8be708321144226875f1342117423f82d5008e1d0435344418ede2f72050c06906021c74050806906262de4189891b0b7604e433481d51126271c3f38be9150e1c5c3e788930e2e06cc3e487150e1e0bfc22081fb17ba0c644d48cc9037a192463685f08b77293c5f48b670e46224c25e87150d550286396831303aa2fa433c861911261c5c3e489cd183627344e58893138e0c4c5f3871703661b5c3e483630e861e44220803908ca2f3c5ee831b067a02842dd82f7115e1a42396cbe90e57293c48d872996ce224c0d982770e2a1f3c25e472382d205bc390c1730c511c7644987170fa22fa238bc27713cd144e1328b88829f2f74050814f0a25074e527803903a51b8e48c86e28e23270c03c470b936e2d6a382c4ed19122fa21e2c15707891bfe73686b280bb3e643988faf0e6a2b2c02e465b91ea0da22abc4c714ea29bc5308556849f2abc127445b9126116a2b1c28b17c10b762ef85a28427224c109418b8da2171208dc65b05b9020e1328bdd02360bf425c8082801f003c3b2818a80eb0d8c03a85630ea513362fb84cc80f3293c03c46f58dd21a242d846ed91ea284a1f4cc9b0e8d0a5e5f18b670fd215bc28d831882732fa40af813900720a5a10ec4970e8d02fe1f48bd4817b02fc05e821c8dcf294424b8a3a8613190c184467b8d5619ec4058c248dc7236c37a41f583ea2f82219ca5f086503267c680c88db3339464b460799c2181c367caab1e850dbe5ee80ad06dd0e865ee806307411b2e5278bb880932f840f7894f00922de2304c7d117d10e2e5ef8b0f071505465ee81510c111b065a882670ff91afe17082208d771b145ca43b98772304c70a84d2846b08d45f046b39ca215847328c968d5b225c674469b97d2238460646818d022f8234acbe100ce0c0c119469397ba36244cf8676803b12d400e834f07611a06229844f0f5d19f65358a43147d193e64b893d0a0919065ee830b13fd17e612282410bf1030e42f80c30241077e5f0830303bd188609a8c1b189517ce2a989aa8a7f134c64b439f80ce0e7a176c8e5148e257a174c92706f629bc1b442e3898e12e430e42df974e0ba417182df05da14c428b432f865e304c70a8ce481a303442854427884e2f9a264c4c9193217cc6fe442791ca2ddc5c7881085e71c14179416186020582193c53f17c1071e5c38426832f214c0e181c710b62fdc0cb832683cf1a3c0f346079ebe314a302cf5f18a917be7af872c8b333d7462a44f595ee13d22c9caf71e91161e32084f48ac33a1463043ad875a39722aac3ad1cbd002e1d6800a86930d2472e45538692397a2a2c349001514164b686e2899325b472d43b987721b6225bc3b90dfd0cbe19786d8894b309c33e404383aa010a1f5c59317d1003600683ea840304d4100449d9836193a215c26f08550fde2b08be685870b0c5ee43e5871e166200fc01f17c10e764e1839c860b19bc182436d86da2f921e1c3e3078500664e1801886130c242c3419396ea064a1b9c60517d10d4609b8606866b192419a41f98aa62f72011c0dd070e07e4011401b80362f821a5c4a50a090a5e48c8350829705a42a2414594ea00ea03cc91b12c1014603c882b00a205145d5834b11220c4c28387ef0296233c349832f1b161db43b988251a4d052e0288e8f1c2a0eb41f28e5f06e626ac65a4145852e014603c814b0706127470a83ad17c219bc06b8e650d0239440a28b2909262eac4db8a29145e2f9c3108599122a12dc5ee8d89065e233c2aa8e590bde39b47418e791cf6222402884c910ba147c68a8b1d0dd905161c1870717562fa45b38c330f262f7c3e88b0f0c0a1abc4cc892d1272221c0a2407982960e0c24e8be117ca19bc34a88cf065e1a6c6c483f700f10a5e378834a82970f2414b8bab17d2052c5878297149e1ab20a5cbdd02960d2a356cbe90fa222441968bab123620ac5b386d3155a00942f3813d14d21ec43f2807704462a1c2998b4a852f1ab414b88ce8d5b3a4470a83ad07ca397c1b989ab19691a8e53a803a8d3b38743448bf8869738541d6834b07ca3a3c1b9855519691a6625c8a1e8d2b3a4470a83ad07ca397c1b989ab19690bce38482f306e5155672f89aa8297246c5ef8c03029626dc689414b97be0b642dc804b03c627942aa82fd019602b40a580ad17ce129c17e80cb149e2ecc2c489ed1542040c5e746939b120cbc467468f865e1bfa1fbc3f70f71025e27680968d1332040c68b910e991a1601c86788d03002c3848e511cb90f960058e5f0e11087e1f2821e8b8b17145ef421984322a1a33ecb1d153e201a338c85717c110ae0de8be105f6))) (q (ReplayFast.packedGroup 6 0x2f7405181590966050a04fc42f0b49001e5f380070ebe000c0be817511262fa45b3809f160200e43e480bd068230ac35b40bd920a0d6204fc00317ce001c5f48b6702fa2a1c04f8225017a14841a0874f06421e3c4a9867e817b2f9c3af8301083a24142fe81b3179200140e0409f80062f9c003875f17d230d45438b6702fa027c29083410e9e0c843c789530cfd027e016841d0bf6171a004c1d50625001e001817d0daa05d45f3830100d207642dc89a1037a001c5f4867916ce2a1c01c831f0f922c2405e86ad0c6a0d8c35b841b0226104a003c00906c60c0403481d908ba2c7428c89a1037a16e400186d502ea224c09c8007100233a459a8b2d16662b5c4b78973149e28fa003c5b903b22fa45b3800680132fa4180806903b2117458e8519134206f42dc800302fa1b540ba889302721af45438cc3000e200405e8a030c6a042414b8a8f0bf625bc4b98b3d0b4e28ca003c89304a60bfc3878ce90c122112001c09f02f2000c5278009000e085448d8be916ce064c09382bb0556133c294409f9126000c04f8a4f000e2f9c18981570e2a20ec41f80ed0ebe106c290814117d2060c3148a8704b1050648d895c81db0754180806908ba2c7428c891b01da25744ac8c9117d103b621a89650a35000e449809f0012001c5f388930d7a000c12282410ebe056c5e7833d17d205040bc8127057605e420d852117d21af410a8b01150e00e40e586a10fbe03b20a0c31305420c040348a870bea029414688af057e0102001c0090d7a001c10a8be70602224c034814103b605e4439851908ba08f458e81bd160227343788039086e0c7c0e584390b720aec30c810917d2330c089841b0a421a843ef80ed000635320a0c009060201a418981d508ba2c7435e8519160208f40de800717ce2fa45438253198627e401c831b0db61b7c42c8bdd066a02b445782bf058205041c084d7098e1472093c9f916aa273437b40ed97ce106c1a0830100d22f3c2318321014a05ac3c780c50eaa1b74076814e82271144232829b0e86049c0ce81650c4d042620a86a7000606fc35b40f1857a28da004c711000e05cc0ec8007042a2f9c44980f102b614e40b6817900120d8c1f986d70ffe044a004c16d02f22f9c078815b0a721d7c120824517d216e40ec8007042a224c5e7841b054214840b581090e1e20ec004417383f614e40b94157949e0c04034846f0eba1d8c5ee815701960d0a0b9cbe91126293c48d81ff0e2a12f40b481730c5107fe101875d038612f20fdc893013e293c0ec8be7060201a420c84150ebe14844d0851908ba06f458e891b12ba25944b38931147d044e08987530eb629140bf8763038613441d480050dca1d3c18a80870f59044e0898120814309041228bdd0142023a004c79500121a82084c16b11260fcc3ad86d70ffe042405280c482db2f9c078815b0a722fa42dc8301112601a418981fb06c607fc0b641fb86262f9c078815b0ebe09041228be90b72001c4498bcf08360a84290816b02da20ec0fd41ff82fe1d8c2688bdd000a1d3c03f80870bd600ec1a141fb8a721d7c150816b042a002454386a080130c843c786dd17ba028c13884590eaa2efc00487de82db0fcc3ad86d70fa2269a0b5c7630c02028c5ee415b97ce1d7c00382150602224c0348419083a231c1b183410ea61d6c3a78a4502fe1d8c0e1815b00fe2f742f583430f5a00ec3d98313084205e41d440f183fe07ec0bc81d9060201a422e8b1d0a3226840de8be90b72001c5f3889301e214e40b587150e1e20ec3ca816d163a06f40bc87950a720764180889300d2330c5f3861908ca000c6a68b4a82db24142908ac71352060c36e8bdd0c7a02b448d8bc481e307ec0bc81d9060201a422e8b1d0a3226840de8be9000e2f9c20a84190a4203c438a870f107e1e546618ac70632000c30c86a681e305e40ec830100d211742e785dd112609b432b833f01e2076430c829908ca0c8c0b6846e84db0764180806908ba2c7428c89a1037a224c5b485b90ffe280c26283a30f7e330a0ffc893013d05ae0bc83f30dae1ffc3e484c5021a30940b5876307520f043fb84ac81e3085407882e10ea61d6c522817f0ec6070c3d683a908421eca0fdcbe9112607ec1b181d9060201a422e8b1d0a3226840de85b9150e330c27241fb97d20c0403489a1037a076428c8253062619a45f3834b08ba173c2ee8b1d04da001c44981ff0a72110438a870f1076306c54381fb067e0b54180889300d2330c2308973007631b416941fb920a148456389a903f61b7417f8bdd1a12196a220cbe70a720d2c2dc83f304061b5c3e88d611406043416a8c25067e05fc0e1841b13520e8c35d41ff88322fa42dc81d906262f9c1a5830100d211742e785dd067e0b546b089a1037a001c20a85bb088208e438a870f107e306c0ff44e596d2131636b87d1190a0434612817f09a10a6e10d829a88c30c0456e8d4d0c322312129ca8b158907fe29086b703fe094a220ca8b09c909b60ec850c813f293c180806906c611bc3ae80f302061d8c1a14007800e246c5f48a4f0e51001e449809f02f22fa400386790072072c38b4007813e2fa4449837f06c61c3c23080690602027c0bc826d17d2224c1bf870f06c616e40ed8be70ebe2684286845d037a2c742ee85cf000e104c290844088c3106429c856f0396) (q (ReplayFast.packedGroup 6 0x128c35941818756280a04ac695012905fe0b4872082fb05c4224417980d206f44d04175963a177c4c54173830617b20b6cbdd061622e2078ce6501e105ae5d8866f0d3d05961d2859c82c32fa45bb88dd0351057605681c682b71c0c0df831882b320ac5d58be90cf20ef400c4157807e09d20a7c1bf021d050e4158bab1ab505064158000824f0aec6374113871e0b7205ec0bd0ead040e659860481f72eac38840bd844e02f2079c0cf0a722832001ce650005028679780a081e3326437f40ed97561c9206dc525037e09641ef8318818b06040be8686817b2b9457382af1092064a055cbdd015a18643e1808e8143164c303408997d22c3c3e8825b09061e5446d868c80073944421800280bf1b4c3de8aa680071acc3448bd68003246c5d5800317be224c00088b511661dbc5f480890fa221cc1c5404d97d22a1c5298a450fbe14c4583868a800301a40018bdf00022eac5f4804d00fe2f7405686490cf2272c4e68b29112621cc2a887d100be032c01d82bf098e28742ab853b16da05845bf405f97d221cc5b38bdf0fa22f745d58301112622e42c48a53148a1abc02f8257133101365b38bab0de22c02000c0010006293c3b18bdf009a1c3c38a8bdf0da6224c3048be9161e15b43ea86870f2a236c0c08b52813b2d9c3f5877881132fa454386f1147e145c5298a450fbe14c4583845680032eac000407d8c561e6a02fc21504461a92000cbdd00be2f9c0018bdf0602224c03485d117d21f4452786d3161e15b41c585890d0e21cc0c083a90b5a22ec04e80010cce01f404440018446293c5f48be7000203c4297409d97ba16243698b2709061c3c665875281170e0c24b874a800317445ee8383092e0fa427c80010b8d022632086610cae2f741f38a7d08a21134125845d047a11fc0d7815d011d00065ee8c9b01b62d9c00082010905021e27685cc80bf292c38d800317be017c3b1804c80bf2f740018bdf0602224c034880d0da6017c1a180cd010e21c40458be8810f224c38d86d302ae0224043831281171f441c540878fde282a001c91b1756000a019c6390135000e00180330ede2972019c003149600cc38d8089075216b445d8bdd0b12224c034808717d20d1c1a24087947e0af40434089912605e436481570625021e2978ccb044e351a02fca4b11260f142cb403382fe05f4109400397ce000c5d58a4f1765000e48d800317561c42001cbe70006021c24d8a67093211ec24a847708e6017c034808917561d7c61a8241048a224c03487630ede2f3422d8755139605d436a83b118720bfc0198445063e0294055874f069a0bda044c3011171021e48d800314ce2f9c02f875f1756021c1de8be8810f01f451b84c70ede2a0202fc00317ce02244498a670936021c23d8473060201a40ec845d163a26840de851911721d8c36f8be9184a2d9c02f408980062fa45d580690602076428c89a1037a117458e8a670101021e0bf8bfa81032784263877d00d22a1c66585e713c2064c4b983cf15b9000e5d5800280f71b7c36e805e80131f3c5a54007885e3082001c00302ea05f400380090a72224c5808039152e2fa43e48b4b15d23532004c007000605d45f3889300121d7c20c8be906c60d643424009860201a4004823d037a146422e8b1d000e000c3698a4f02fa1b540ba889317d2064c5b38a870cf2049c01c82bb0f9201ec02f407f950e27e203dc6ad109e23a4097807b0d162b940cb400780fe224c0038087000605f40ba8be70a722fa41128b1d149e0c0403485d70bbe177448d8081123618f41128301082202243a7808b0aae13e45e38397146d0206040871500be1c0c18c843505de214405040818c7a2f9c30b861b07e60dfc3e48be70ebe090c12380810e9e2d642ab8a37147e27040cf4081814a0a8404080c480ff224c0038be9010e08945f3875f149e000c0be807f083210743a78339011718f40028363060201a448d8557146e199c01383e917ba1d8c612876b06fe1d945e44007810e2c740048003000e1b4c527817d0daa05d45f3830100d2146411e81bd011614e448d805f0b9e2fa430b861b0a72224c1f986ad04061b5c474857f0b02088446b817109c20b8407d847f0232245426a405f97d21c54387878f0f2a017c5a5408b860201a4004823d037a14640438003000e1b4c0be86d502ea2fa45b385dd00122f9c449808b0a42236c470841d082a114422683630d5a138c5c584e10dae1afa045cb1d0116246c00488930d5a23a413583db013a100416f408b8e2a1c3c3ca8ac7135101fe5f3845300fe1062043c30100d2002422e80bd0e9e00145f3808b0a72001c527889317d2064c3af8235000605f40da80ed0a420ce404340ed88362414270810301e60d0c3be863d0cce08240138915177d02f65f3808b0a72224c1808069001211745f4875f000602f4076852111c2106c48280990cf503b61908be902fa18f4052878f0212199c01380ec817b186c121824717ba02f45df81f70cc218fa084c1b113c103b62d186c50b3d022e4498007060201a4004845d17ce1d7c5278419083a148403f874f0672293c5f48193060201a411a81b516ce021e31e8be90aae246c4f08667004e168c5ff87470d8a09ac33f8bdd04fe2644573808a80ff0d8c18080690e1a01fc0438c250ec62f740a1891b0b1100260ed8008817b) (ReplayFast.packedGroup 6 0x824040867900fe28a45c1803309e60c0418582f5061a01a417287bb050e1c4c5a5844d08a2138c6b040818032126c12f802d01a101765d5852280b701745ee8be9175620ac12d83bd150e1f445b3842d02ae2a9c3d4822112362eac44880ad061620ac00c802d07861bc451982e301fa155c6a4805b062e02042b7415797561bc433c4081835e066202ecbe917be01ec00c882b17ba2f7c5f4817b039e3de47fc8a8716ce2eac11085491b161a3c6ff832f0aa622fc0b28c990bb615143848e8f196a0fec1de82a303b204c4185900b1f1a246c02e8bdf0032012c2dc8a8703b204c45ee80ad005a055c04387e7046a08f449c89430ebe280c58f405da0ae19e4078902d00ba3edc040861507ba28a40fb407b975620ac5f381f3005a26dc5438b670032246c3fd827b148e2394009807b0506009c3bc41f780d21f741aa417b9ff215246c5868f1bfe0cbc2a98bdf117e20ac0b28c990bb615143848e8f196a0fec5f482a3003204c479d8bdd20163e3479385d90b0e2ff45b7872f039e3de40c98f991f5e0f8439d81f720162fa415185491f1a00640988f3b1d1e362c3478dff065e154c5ef88bf175620ac0b28c990bb632d47938bfd0a8a1c241fd85870bb22dbc3978ff917ba073c7bc81931f323ebc1f0873b005a0f0c7db8acb0b22405481280f11e5e05ec4668ab31ffe4044810857d06520d74165902d081907de82b80f11e5e05ec816824a839f2eac0f9802d078601ea0c9cf271e761764634418187c6073c25a838f1a7e243a0bbcf2f02f505966c58e1519c9058e034846a82832e8c0c940bd97d21f445b38893161e15b43cb890c80bf2524481403387c612d46a983650ab90066019882b0b362f9c449850702822eac189801917d201fc33c8b8316fa20ac5d58be9077a2d9c5438893149e246c0c980bd16961f3c3e4803902ee1edc2c68435044e2edc21d8b1914ea298411a4033975600cc02f413d97ae19dc46f812984a63302044c1c30fb5017e5f487d1003212a4520891b03261c3c04484a90e1e2fa4587891b149e01c44498667010e0d4402f87950efe23d41158a29131233c421a408989fa179c5ee82af0112099c41b87fd169600941a8879481572f7405681b0806704a45d580191236293c4498033105600b42838087027a18f45f48a8716ce00b45ef85b907ce07642c48c9b14fa02b43af889f11fa02ac52d85e7167a02f45a5818102c904f65ee847914ea09140cd412990560972076cbe70e36293c5f4813d07ee07143c740ab8706169c27c821c8067006448d803308f21e8c53a84fd0cce021c21d898f0c5100ce2a48f8d0032176479d8d73096e385470e81f70aa62f7c45f8dff09a632642ed85450e123a3c65a83fb0e4e3c9c5fe8b6f0e5e0f9c48d8a4f03b2224c5ee8d8b0b1220ac0168507060200cc8058e6501e218f453e8f2f0caa11447a18cb304ae2fa47fc82a307c21cec81680ed1ef223342048591202a40942d7832906ba0b2c206902120223ffc55984031f6e1bbc01389b9181216c40b18d9f1b3a12640558129092503b64db8a1680670f9c5ed80328033224c00c8bab1056141c378862f04b620ac0768bab1a4a2f9c2548a4f14821c3c2f48035086e0f8c51f82510ece177c5ee806709860c2c119850d0c82014c2ae408f8952293c1a8870f0b82203a00cc5df11262f7c0ec808f175620ac283859b060205045f387a106ca11945f48679077a2ca42ae801909d61c4c263831717ba02bc00286510f021e0c314408f97be07642ef88930c7a354c5f4808f08f21e8c3c7813d07ce090c5d585730c520d942f2413d97d22f9c408871b027a245a047cbdd00ce130c1858233064e023c5948810851b2fa43ce856482fb05bc0be42579f1a095a13ac4b504be0e52138c67d0ec22fda136c4b506f22eea12bc6f304ae3e62135cf8d0e661cbc7cc85491eee028212bc5990d9e1812129cd9f0f4a367210dcbdf0ebe086c14d8aa308ca039c149405d89ea07fc238805c849724cc4668cba848f39e473d814b10ba0cca122c943087507fe79d8cff03fd090e05284530e25082624d83e30bf2091412085f50e1a082211ec41f1a5d08d621d8987098e32aa0f6c1bb17ba07b430a83fd0d8104fe09f8422844b22bc3fe422380c222ba110cb290c2108567988f4313dd084e2ec8c628413007418b420790560a3a0a5ce7b029639e2101c45f12a20dca0ffc5d919c107ee103817883f33fe47c6854919a907de67c83b883b70a9414b40c981922aca0c9ca4d0325074e47d82e882cb05943bc41cd805e1d120e5cc3b0e890706563878f086a1fb42ea8b1305dd00ee01d8744837f224458787d1034901de4488b0f00ed06ce316861281a30e3c08980d119a106a618c83cd0f3106965a582791a99067e4d686e082e72f7c6fe88c10db1021e0a080251056021c527854d0a6a249c2e488e902e6224c0348be9150e2d9c1fc87ed0e2a0dfc26881a5073207e20b6cbab007228d2043c54d010d05ae5c38bb4827b2fa4545857681031a645ee407b92360fd2012cbe9150e2d9c04086dd0dbe224c0a0882b004a05ac2a681d30736009c0e581cd06b2053c3f0807a810300945ee84b911260504415806902da0384283402590560504449851d149e246c5d58979027a222c0128a1901022fa20cbca4f175604f401287e28307)))) (q (q (ReplayFast.packedGroup 6 0x1c42eb8b671056001c3e8889102c607bc13281cb0b92253c474814f1046062a018c07f1582115c47485a0804f2eac5f48007004a023c0038091003209940138be910562eac1de8a8702c600945b38071000e1f440f7845f07ce184c35782390c2e186c01884a70b8e173c2ee8037028a01ec226803b162602dc29080808077177c53a8b1d17560cc43ee843b047a106c2e580af03221ada01bc26505f62f74065882d045e0462018c00717d2058c357802710562eac1de801904ca0f9c3098a87004a2d9c3e88891161e246c0a08adf06a22d2c1da86d115ca00c401d80368063061c2e285d30fde20744e6816d05be00c2048cb6317cd023e03f86790113272c4e687b1150e2d9c4158b0f0c760d4417f408193c6106a03ec983193a261a038c07d0bae009c5f4800702c600640f7891b0b8e2d9c3e88b0f0da601c452780d110662a4428a81a903ba2d2a03ecbab17d22d9c41580070fa222440b1801903de0094543807705f60ef404086af04721c3c04480070fe21fbc03e40898112163c5898381070e039c03e88af02be0c7c234815c8113061c549408197d2001c5b38025150e01dc48d80e70102058c0038bab17d230841c08019070e22bc41583bd05f6057c18f846908522212040c07d0276080203ecbe90dda0bfa03bc08f161e1b4c0388a410fda1fbc0c78076804f009c5f380071a49009e00c8163004e0e0c41e8163003201f406b80270706135c5dd84c717d2001c1f681ef150e163c22b880316ce1f4444880250d5e1f6c10788730c9901f65f48007105601f45768be680fb009c1c1801903de058c5f48007092e0f8c3a58bdd14ea04343c28a8716ce1f4444884250b1e02744018c170fbe0adc3f986cd1525009e00c8027000e2d8c5f38be9150e035c5b3882b02c6017448d8ca3037d009e5f48007161e2d9c41587d111222a1c03e81630226009c01b407d817a1c3c22d8089109d011e5f389b71021009e5f48a8716ce00640b181ef02fa05fc0138b1307f203dc295892908b61232013c17d02fe2fa45438b670032058c0f78a4f07e2122c64881c0800f20ac003816317be246c00c8be903de00ec2cd8be7008e29d406f81b9116601f41e48163003207bc1e18027107a163c01281a315bd01f60dc817d033605fc03e40478032058c0f7804704c6098426c403b82c6246c00c808704ca011c53a843b037200ec4c7817d0c51011e00c816303de073414284790335001e0b18bdf00322f7401b804701961d141318261000d011e00c816317be00dc5ee8be910562eac1de8047003207bc0b18bdf006e0a742dc87e717ba02b45f4882b17560ef448d808704ca2cac11e8613024a0204056830301c20ab4048821b17cd0206318821704ba0b6c226847f0b8d011e03f86790b362ca45f3808b008e131c4f0404797be16e45ee80ad060607bc2228081008e0ab41b74081815a0c0c23281c7035e0aa40748288806f2fa44158bab077a2f740b1891b0032020460186790b362ca45f383c3006e131c4f0403797ba0c0c05680cb02aa1d1407e8149006e111421f8153115e114427180ff0ef102065ee80ad17d220ac5d583bd150e2d9c4498a4f0b120fc40768221088a115404086290e2a1382076cbe701da351a0b2c7d1170a1da40de89d30b190106030804082af006416286690ce619e4594866f056a20ac2cd8be7058201fc0ab4163803219bc3348be90ce619e4594807f1056166c5f382c505820ad40ab415d885210ba0abc51d0792131c5ee836f02b9051e4db8aa4821b006417d81ef02c6009207ec5dd061100064e68bab183620ac4e689cb00721f9400080e78fe22a0a068c8911056293c0cb816d00020d42066c4c300ce12c2054c0a9073d01ee17882d680bb0f8c013890e80b70c3425540199756006419287ef11222fa43e8805d0ada2a1c5b3805b0072145c5608b4a80bb2fa400c805b1756076441583250fde1fc402e86c30c6e0834164405d807219e200cc05d07920064098805b0bae2f741858bab17be07645f48a8716ce20ac03d8221123602b432284850136162c0348321036210ec0bf843480bb2eac02e801901a22f9c5ef81d917d2016c066818101ce03f402d8bdf019a009c29640fd89da01fc53a8ad3159e12ea073c1d900b615cc0b140cd905601745f4805b005a01fc56080d1150e2d9c00c8b4b0dae033432e8be717be07640dd86450bae08241ab810d0b561ce2066c76101bd01760688be707c62f7c0ec805b0c8a00645ee805d061602b418880cd097209040aa81470d62054c228899d09c6039c08640d197562f7c00c8be911ca07645438b6700b619142eb882b0e162b045698acf0d42033c36b87c911d2043412081ed0c16331427884ef0a8606b413a831b0dbe14f426384ba80bb0f8c30a405b97d22a1c02e805b0fa22d9c2128b4b15ca2b9c4158bab065a1bc448d8270810323c44c78384801f13ec007405d80b620ac5d5876117d22d9c543814100ba2f9c2128a75123603445f4805b17be02041e440d18372037c016808701a210ec52c877c81bf246c53a842502822a1c5b38bab105619e403f844b099e10ec36f80390f922d2c5728ab5157a192a068cb67003200b404383c3087626444c78993099e04bc3bb86290a62037c19540818bbe2d9c4158a871756006402d805d17ce088410c814103b2) (q (ReplayFast.packedGroup 6 0x13b44158bab0f1628a400c8be900022f7c00986c508ce2f9c5b3864703de0bec0198b7900d21e1406f401380322f7c00080070022175c0f7830309da20ac5f48b670d8a2eac23386470f162f9c59489df0136006c2c580a3027e110c2a083708003004c0038011003213bc5ee882b0bae1b140f78bab0f1627344e580010fca2c2467d82230ff9004e003801109da20ac0098bab0f162ca4362846717ce2f7c5ee851d0046131c5ed401397ba12e45ef801100262f9c1f18bdb00470064003801117ba0c0c4158be916ce1b145d586470135004e003801109da20ac5f486c50d7100460088be71056001c2cd8013105600445f38be916d626dc44983610e36292c6a388e3030a11f40e283190f9e2112008c01117d22d9c41580070d8a2eac0148023087200bc33c4023803207bc013802300222fa401482fb028a117c41580070d8a2d9c5d5822109f613e430783d5023600ec16980310032024c17d8be9000e1b140f785df09820e340328681022a080a018ca7517d2246c0dc81be80532fa4008802308be20ac00386c516ce2eac1108027004a00641de802917ba0c0c05680bb019607bc27c860f07aa00dc16940298872022433c40239056001c3628be916ce2eac11080110fa200944488077077a00c453a8425007200a4011882b000e1b145f48b67175608840088027004a01dc1de803114ea00e421280190fa2224404587850086009c5f48025006220ac00386c516ce2eac110801100ee0ef453a801901161e1401c87d10c1e04e403089cd000228bc3d88b090f8210ec0de82590391010e21c8679009a00045178b090876096403840239056001c3628be916ce2eac008802500ee0ef40188a7500321a8c17d87d1112207bc30781390046294407a84d5139a000449387b10fca2c243e08165037a10ac08b829100ae142a011c0190062004435181ef05f6001c307882b0d8a2fa45b38bab0442009403b83bd14ea00e409c84fb084a010c3e8889100461e1403089cd00021ec458487c1037a10ac08b82910a1610bc02b4029887219e44e689cb00021ec458487c1040e18ec5668ad1009a2c1c586807d00521fcc2b840578a5609dc02b80b280e31fe40ad4061884a29d45f4882b17561f445b3889103ae013426580610e1e2112030cc1b16122b34568807d18ee036a021cbab17d21f4444881ab1a8e0a341268b7d16e500e600c82fb004e2fa40128b670022001c36281ef0bbe0dec58784c10b3a305c40185b50a561a0427585e10e2500c65f4882b17560ef400c82fb0022009c01280070d8a2d9c03b82210fa22f74056808b01760e4c01c860f00460eec52881bd00620e9a01cc01900c22f740568be910562eac1de82fb00221f440128b671122001c36284390cf22e0c4e689cb00021ec4584863b037a2b345688b0d051201f413b82590ad500c628a8000804702b4448882b0bf613e430785131576158c42282f906c62f3c01187d2805f27344e587b117d22d9c41589cf161e18ec01c402780320b0415a86690ce6004441580070d8a00945f48b67077a01fc33c89cd139600043d88b090c7606f42b38b0d160e14ec1618531040e2f72008c03117be20ac00386c5003207bc5d5859b00e20b64049802717d22d9c03f8011094e16e442f804b0242030c3af86d7016a067421781a10a0213fc1d9833d01322d2c1e883d9157a2ad448d8c5a80232eac01880071056009c5f4807f17062d9c362814100ea00640038bab105600c42cd807117d23c9c73286c516ce08841de809305f63de482b8dff135e15145ef88bf03de177c01783e51f6e40b403d801900e200c40ac802f0bbe2eac003882b0b362fa433c86c516ce088404982fb17be0b640f782c10cca197c2c182a700860d3c227839d025a0edc1e5861f0a1a004459f80f9081e048c1ba407b8e8a13047288261069200441c68709020e30242ce89e9025a16dc6c48a9b065e069c72c871f1cda31ec2c3847103f202843418c971c2a339203aca7501be246c44688b30372009421d8009025e0c3c1bf402780e2006404982fb17562f7c41580070d8a07bc5ee80ad17d22d9c1de82210176009c01f885f05ee1d7c0838442804f2eac0188019000e01c45f48dff135e362c19785f31cca20ac3628b6704420ef42a285530e1204c45ee80cb015a0bec2cd8f7920ae15247c68f2702ae0f0c38f8e511f6e40b472c83891cda31ec603802680e300c40388bab000e1b1452787a308f22fa407b8b6700fe19e40a0878f160a04cc4e689cb169616343e4882680e300640308bdd015a0bec5d580311056001c3628a4f17d22d9c1de82210176246c2c4889f06b6041c1af850309fd018601786528063001c30784f909f600b45ef80190062034c3a240318062006417d8bab000e183c27c84fb0c1a180c5ee8083157602b45b680268077006400384f909f6034c1328c670e8a2f7c5b140378126034c17d8bdd02a202c40568b6d00c21194080810b0416110c5b18b5880630064449863d04ca001c6338be9010e13ec3628a4f09ce11e43d18b6701da1e3c0878b4b0f9e0c64002803117be00640f785df005e090c2ce874f071a280c18386d500e900c653a891b001210ea013c91b149e28dc0848a7908c900265f4878f001210d2003c0270bae2eac5f4800702c600640f78a8700622fa40138a870032) (ReplayFast.packedGroup 6 0x99c5f28a87087219245c383e3048600745f18be1139217e404b40c19ae62f746c4899f0a0902e670a8be117ba267c08340ab917e14fa052cb6710562eac52789c301da188c2888b5513fa0112004cbe100122f8c07d8000810703ec000408196ce224c52f89b10e362bc441c8100801300245f1407b961e236c2bc4079997e020c07b807a80ab03b43c640399b162f740c680d4805702041518be8804335cc09e8182803711e45f48b670fda006c08c86ca803729ac53b84790e46293c5f48b6707f21fb429580bd0072163444e88a70d9214cc5a58021019d00265278be916ce006c48d83f1005603dc03c891b17d2293c1f8801b0dc629bc4e18be517c201ac5b38bc112fa22a420b8055091e0f6c56f88fb001205d45ff407997be22843e88b0f0bee2662015c9c300f1006e00d8be9005602945f280ab0cde3edc2ec8e911e4e35cc25b8be11c2a02442a9807109d202ec65a85871e762ff45b7891b01ee0a8c80580471ff2255c7bc8193205a0222055cbe9150e2d9c04b802b17ca2fa45f0806b150e0bec05280f70bbe02e4023839108ca19bc05581df037a130c0568a4f12362ecc5568269038e14da055cbe509ee2f7204bcbdf1142025a052cbe517c2006c5f48a8716ce0bec391806b149e0b3c454809712360fc4216805515be12f418c878f11d22c3c36a86c9000a2d2c5018b7b0f921d3c21c82ff014a1924387828b05421aaa02aca4f0e2a015462f8b7a812f293c5f48bdf0fa22c3c52085f70fb501b61e48bdc805700ac5f28be109ee1ff45ee402b97ca2f8417d8be900d6011c52782cf1152246c04b891b17ca2f8417d82cf178219145278b79059200ac3af81fd0f5602fc03683c901562ab204bcbdf0da61f4458784cd0d0e0924164406d97ca0bec1678bc1005a175c10281fd0b4a1ad454f406b83e20754089402d97ca095442b401b80362eac016405582ce05c46144049960a013a010c8db1099006e0168be300362d0c5a38b3117d21f3c5a5821110fe31e4354401b97c600845ef88a1005a2d0c5f48373161e1f444708a4f148217dc00d8318804300b45a2805500da01545f18be9004200b4336806b009101b6527854a809330145ee8a7b0cea2f940f18be112fe215c17d88a90092039407180970a1623ec0368719124e247410288b1021a1222035c02d0cda2f845f2810b10ad01565f18be9004200b43368be503c6015431e83e700d6293c1e4891b155a2f74263855705fa35240568a7d089a11445f281e316420b6c5f0828b08fe1614060406b97c600b43368c0517ba2fa45f281e317c225fc42b88a901ca038c285806a817b1c5405e410b81ca038c19b40ef823e2f92016cbe30216293c48d8481005a00045f0402d97d2042c0168bdf0da62f8c45081211236293c5878a5b167a03bc266402d97ca042c1e48bdd03c600b459082d505b6246c527848114b62ca44db858917ce2f840f183bb14fa06bc3da89df08c904860858be107921ff45ee410b97c6042c5f080fb0001042e5f1872317c62f845f2866b18ea2f744bf88a910ae0394071850b03de01ac5f440ef97be05bc0b4899b161e074204bc98f086a14ac3fa406d91f629ec17d802718b606d4252406b949e1fcc085404987de0394071850b17c207bc17d866b0bae0b245bc804911a603bc035861b00da0bac173820503fa025c3d58a9e80432f9c38d8020823f2aec18182cc823b3e342a488ca823700045f04119949e00e43c080350b1a1f24497892b163d043e0878aca822f185c0d941158e1e1d4a089c7c517bd043e2a48c4e80432f9c4db8020821b05e425d410b9236123c2c7802282132f9455d84da820f35cc6c480e70c9d010e2ee80428203061421840ff8966334a061cdfd1ae605cc06140e9895e03a207cc02f0b7903de33985fe80ff01fc2038f770a9201f2054cbdd0606036405440f581ba0e82079c34900e103b609b81350bd103a624a849281cf35cc34940df842a3e0206dcfff00ee034403283d712ee016a06ac8df1275022e4728b0f0a11021e1f1866f011501ee03d808681a73cec10940d180ea0a8a061c57b0a0902f63c08c2481032b2c205807b197e019481280810ad102ee2aa89aa816f0bdc05f811c816b0cbc11840b384623392044cf8d0a920222058c2310d1d02be1e48d8a8147016c2b440898e5e022204ec5a90ae902560148094812302441dc409b9cca17cc34e81a68133325c127864e812b2f9413289ba8023062400840898e6a0222014c02917d1021e0328086812324f41e34031865e24f401840838e7e020a044c8650111023e79d85d90e4d022639d8acb00ca3074043c35d204a0202041c065204a0f5c040c5af00b501fe2d98fad067501f67d5840280f72c5439e4077962a405a03ac5910e7901c62a287088017002c3844065a0ae1be2030d0570df9016e82b86fa80af036404a404d829e2f8a00cc5650031010e321805a8007000c5f1402188662f9a00ec021003900ee09b8620801b036400640399062035201bc377043d00c60f38bf8805f3c9c0bb4009932a0022014c0010285009e21d811f1315008e527848a80372f7c36887d8803303cc3454013824e0a7a008c1950d0d001e70a83af0b6239e473d814b0dd6217426f4001800e00440008be909da1b145b387d1169620ac21c8ac0800300041e480070022))) (q (q (ReplayFast.packedGroup 6 0x45c04f847f0b9e03fa042cbe3000e17ec05b808513e5030e05d8be316c62f9a05dcbe317c200045f28669000e2f7c0618383070202ec1e48bdc81872f8c5f0800117ca19a40f78bdf018613e427d80bb1a160f245ee40c397be001c5f18be100022f943348c2081772f941328c9b01dd02de0558b47169a249451940a58d9a0292055c13916f5002e1d6800a814b1e0c3ad40799f1a152403c40418082001a050c6890dd102665f2826f01b20b1a008cbdf00220314366869680af0d4c1a7805705ed00ce17e8032800b38546b98dfd09a600145f040798bb201e2041cf3b1926020a02fc00706e6017c314403997d21f44450868b0fb61e3c366858c805724ec01c802a81230f8c7328d7317ba36244cf8c5b01a602446518246812323c4134844f0cc5023e450867516460bfa045cf3b01bd02265f282fb01ca2b2445781b51792157a041c5d9020501162ec804480e315240384081812e2b2a03fc4b701222f8203ed02719e50186812806080f740946794065a05a019203ccb6f0e5d01c62f78730808b32cc7c1401786fa034a00ac8310089003e00b800e801b0054006406d87f6023a024c2f3011d01064a2893f0ea500c65f2866913ae2212017cb41106220bc5bd88dd093900b65f1800717ca2fa45b387d103de175c2e38a8705f622841c18d15005a2ffc3f5826710063534366855910460b22015c1290dd100863638808803b00c45f0400981ba0102003c00901f6001a004cbe3000e00045f0400780122f94132800680372f8470a80aa800b030c0028098800f2f9400380f7003619bc52784dc8037001c07b800917c6099c00d8b6b136e2c0200dc00917c6099c00e801b17d100760368be8803700245f28261000e0ac4131801b09ee2f745f382b90046402c5f088bf1f1a15247bc8e911ae612dc72883491c2a02444d58cb5032621942ec8f3b1e4e03cc274872708e21cbc3378fb71596102c72c8d8b17c60a8c732902d1cda01e401080f8800f00740038be30012099c1ed816a800f2f8c00e802b000e2fa2015c80d17bd001e5f088bf0036176479d8e911e4e35cc25b8e150122154c03884e90e4e2f940048e51135632d45fe8b6f1cb2098c1308be3003a2dac38d826701162a1c6ff84d303063cbc017826b04ae01ec0038be501fa075438080e1181226dc1168c2311aa204416d833f0c920f8c66340079f6e0f2448d81f3089600ac6c58ba5173e3994064843d000e0124176407b9e4e006c79d8e911ae612dc5f08e150122154c5f280091ca226ac65a8bfd117e396400e808b1bfe134c0c18f2f005e095c2ec807109d21c9c5b7826b205a075413182611f1a2f746c4899f079224ec38089b91f06340c7ca840b133e006c0458dff05462a1c7288be316d61c6c52f85d91e7600241338f271ae6246c0f98a75102e112c21c8ba51cca313417685c311d2402c3f08079048e01fa015cacb081640b406d8ff8803b007401589c314de293c48d8a3a805700245f1826700f640b45f3801b1ef23a446b984b717ca0024728834917c2385404889ab196a064c04b8e5903de15247c685d91e763c9c07984e90e4e11c4397826304c2310400e83c91b162f747db8be3117e008c805802b0b7a00bc0108e651cd901ee5f4806d97be2284369891b149e2d9c58787d10a4a1fa425040238c8a02b40f2858b016d007600e800917c6099c5f48b6700c5007600e8bdf00da2f9407081e3115a2f9c1f1800917c20c0c24882db04c2098c07e870101d230245fa833f004501de5ef8be1117e38545ee899f1b1237fc7488d731ca224ea036cbe91f1a3de400d8d7317ba267c00e8dff1b122f7c5f088bf1d2238541df802f1f023e545f3854917ca0024728893b13721bbc03e84b70772154c1b584c90bb632d40c988650bb23cec793807109d21c9c238872f023a102c5f1826716ce40b41ed84391ff23ffc03b80d100ca15a402d85af204a409c80f8d3b2021008e3198cc6803b2fa41ed800904ce2f8c5b388a10fa21fa4587891b004623b200dc01b17c600744068bde803b006c0368be3003a0024133808117d101b65f1801d00022f82019c0f517b9007600d8be300122f94132826717d2007400d8be911ca2f8c004826516d6098c130838d18822f840ea85df0cde0f6c5ff85271042006c4728be316d61c6c52f800904ce10e411b846d0b7e19240cf8032803b011c577801d00d9006e00d808317ca2fa45ef86d317c6224c527807b022a1f5200dc08900360284333866d097d028600d8009018e006c5f085df0012183c2d1408981062f8c5f2800117c1020e00d8265001101ae08d8be480c72a1c571401d89862f8c5b38a4f0012099c1308263015a0e3454384390c92227c1a988af1576018a00dcbe317d22d9c00e8a4f17ce00241338be10bbe020c5f2801b17c22f8c00e8be901062f9403585e3003a0f245ee401ba0162a1c21c826104c619245c3838d0036130c056889f06a622bc55d806280372f8c5f48e6517c235cc25b8e150122020c5f280091ca239647368f790aa601c47938e9109d202ec65a858708e2099c5b38a8708722e1c151806b1ff23edc5f38bdd0172006c2b08bff014240b407b8088812f3e342a48864810702940004063801231041d08be3015a018c0a681e10f12163200ecbe917c600740418be0803b2f8c5b38be70012) (ReplayFast.packedGroup 6 0x10ea018cbe317be2f84007802b03c6005c27d801b000e0e1c1e9842f124e2fa4002802d005f0c740008a6f17c6001c5b38143027201bc05589c30bf6153c17f86e700e61f2420a87e90d6d00b65ee800114de06e2015c01d17bd00860008a6f11f6246c1b4401d83c6001c00d834b001e13ec27c8265000229bc5f4800517c6050c09c806f0c1a07ac0848bdd17e219d417f87c90ce22f842438017013a177419f8084801f000453788fb17d22f8c0038b87001e22843048be103de00744938c510fce074c4c0806916f2008200ec01d17c207bc5f1800f0c12163c458877917c622840008a6f11f62fa45b38a8700de02ac0268d570fd20da451280388043000447d8be300de007e05581da803b003c1328001170e29bc47d8be917c6001c2dc81e3003a1f9c4938be11302168417d85d7004a2b640fd82ce801f09940008b8714de23ec5f48be3000e2f7c2dc81e30fce00744938381130201a45f08b7905f6009456c82cf02f207f40078031013e2f7200ecb95000d00165f18001000a19a43378673136e029c5c38b6b14962a5c5818a35106200d2002cbe917c6007400281ef17c100165f18be9005e00b4010871b1496007c01588a116ee18242af8d4703860012017c001000e249c1c18866805b001c5ef85b9000226b42ce823e805709940c288a911262c8200fcbe3003e00745f4401f97c620345258bdd17be078c00385b9000226b40db859d047d0076000806f13622dac5a4802f00c5006e0008be3084e2fa200bc8a911260db2004cc1d00ea0112002cbe30e362fa4543878f02c22d7a000cbe3002e001400d801d00122f8c002801b17be0f245f0800717d20bec3e88b67150e177c0f7800106f6228433784b504da0f8c24b8d1510c6010c5ff85b507d61a044018521120a04440528088803b2f745f0830303de007c2ef869500ce02a426180070066346432082f700a600dc23281108037002414a8bde800b2f8c002801797ca00045f04005803a152479d8d73096e39441a480091bfa0ee44d58bdf17c602647c680071cca2f8470a800109a63a440018cb5009233fc03c802d17ba362c043802b000a3edc805801717c600244068bde802f3de40ff80971596102c00d808b1f2a2adc00b401b97c6028400d402194960082016c02d0791005e06180f7002d00ae5f08007138a00aa022c07b00c2028a016c99f000e35cc25b8e51069200246fe83b913562f8c5f080011d22012479d8cb517be3854269800319fe007403c8e65114202643378087005a3624060900b0dea020c04b8045023a102c23c80bd0a8e1cec03283d700b601ec60e8ff8808b2f8c045880d1ef100ae0f28224803b002414a8bde8037362c7288be31ae600aa00bccbf0e7e019403e835c8013026400d80f71cca005c5f385491ef235cc25b8e5101e60d245f18f8d000e2fa47fc82a317c2385400088bf00fe2f9474889ab10861994337865f196a3edc27b872317ba362c0048045003a01b48058d210e6a1cec032835d00b601ec60e8acb10ca07fc0788bd70cee301c32c404597c20bec0468d5308ca177c0ec8007015a007c0ef8d190012130c05f8625088e0a0402b401d800e2714112401b97c601ac5f482a31ff2399400b8be70a923de46b984b71ca20d245f180991f1a001c5f08e15000222fc03f8e911356210c65a84050092348400e8087008a3edc80587350e7601941eb805b00f63074565886503fe03c45eb814b180e006a00ec0171ef23e345f3854917c62f840008e911ae612dc72883491c2a01fc4d58007080a01246908cb51cca210c45f8ff917ba039c05c86b303fe025c1f083c917ba2f84003840500023a4404c8be916ce2a1c1518ff903d2402c39d806507ae016c03d8c1d023a022c03b86e91cf239ec42e869b00bd006e32c80af0ced005e05d80f7000e005c2028be0802f292c5f1871b17d21dec00b8dff00422d7a00bc099003a0e4c7488d73096e39441a48e1500fe26ac65a80491cca210c023854917c222fc5f48a8705463fe405d80f7002e01148058b9f174a3edc79d8be316d63e3400d856119fe01e439a873b00ca0f5c02d807b183a2b2c43280830dd20f24472827f0ab6362c02785b0808f2fa44db881117c501165f282fd015a001c4b1850f070e0e044578c14803b02ec00e8be9002e001c5f18087008d00765d58be4802f005c5f28bab0175005e5ee83c9000e07a48058be1017603dc1c180b7080a22fc5f180010e362fa47fc82a3018a292c5d28b9f14621dec00b802116bd005e6b984b71ca203cc1a48d8917ba267c00e89ab1d2232d40368e65108602e42b08f3b19fe01e470a8be3013237fc03b80831926025c1f0873b00ca0f5c02d807b183a04740228017012204bc73d40c597d2011c5f140c3997e1cfc03283d700fb016c03e8ff9117902ee5f1809916d602ec5f0800117ca030c52589b7074d030e18289b7160102ee04c8be317ba2dac4db8147160224944918b7a816f001c2dc81d90fc1027e0f78d0b079102665f1809917c200041328be4813302dc0618be117c600045f2830303de19a404c886101ba142c59083e7000e326c31e80ad01fa045c1ff828b0c3603ac04f85a901fe147a05bcbdd17c602ec5f487d1150e2d9c58782790d162bac2958a40813f0f9c5f08be300022f940f78669000e326c31e80ad01fa)) (q (ReplayFast.packedGroup 5 0x239448d827d001219cc003400997d200a454388d906e62f7a001c1ef00522fa45b38a87000619bc06b8a9d00ba08b46988bdf1152220c587891b19460692001c00317ba0f22003c9b71951000e0018be9012a2d9c4e1801118022d22001ce1501960c0c0f7809500523a447c685490126003c0568e511f6e0eb40098f3b00060b6445f88a308ea24d4339865f04c2008c805800d1ef22fa47fc8b67077a2a1c15182211cca001c02884a7007e012c2dc842f115e0ecc2ec891b0162265c39383c71a4226ac4218735196a0024565809703fe2f5c73c8c0704e6016440f85cb004d001e79d800b075a3edc2a48f8d1e4e176405884e90e4e0f1c69089ab0e6a32d4003400d936e3442003c00903260202001c029012a001c01f800d201638547488bdf17d2004c1518ff9001e000c5b18f788007394400583ad17be37f44d7809b196a01b47db85491f1a348439a80091596025c0ff80b3016a000a003cdfd17be00a40098f3b1c2a394400583ad001e3edc04a8e911e4e176405980b509d226ac3938cb517fa2fa47fc8b670fa2000c5b18a870546230c7bc8b4b0206001c69d900b199e10e2009c0ad0126032c18181ef0bbe019c06684c30d2a34640ef803d062e05341c6834f06ce227c5428281020a0b42008cb6700c5003e33783c2801b27141124005800a19a4339800117c619bc4e180550c3a280400a400780e21cd4647810f001100160028be917c62d9c000806f00c61b8c5bd4005800a003c27d84f917c22fa45f18abb001900160028be317be182400786c517d22f740098b0f002e2f840f7800717d200145ef8b0f00262f740008a7100362f8c304800f09f613e427686c5092e0fbc6858025002200641b184a8802f2f8c4508be900022a4c3f48b1f0e2a1e045a3882f011e08a4592401397ba11e45f14005800a001c1598be08023000460c8aeb140d003e003800506f620145f0400d8002050c3078860800b003c00b801b000e00442ca800509f213ec084842f070e0f4c006836309510016003801117c2003c2ca84fb00360e1c1e9842f124e2f8c00b88a117d20014016802e80232f8c5f4801d002207d4089401197c6003c27d801109f204245f48143000100465f180171142182400f8b1d17fe2fa4007801d17c20bec58d8b1900222fa45f1800100de02ac5e1401197ba22840008a6f11f61b3409587830d0e1634008881d14a629143ef80130475007e5f18be9000223ec537800f09da005c304802117ba228401d800111f62f8c5c3801e802f003c27684fb09f209940008a6f00362f8c0038bdf0056249c1c3842f07a62f8400b8031182a003401283630082) (ReplayFast.packedGroup 1 0x17c6000c0028be501f60002001c00317ca00a45f0400397c2001c0148a9d00062f9c5ef8be90e0e127a003cbe900062f9c4db82fb148e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800800a000004040002400000000000810008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800800a000004040002400000000000810008000000090000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800800a000004040002400000000000810008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 100, 107, 154, 157, 174, 182, 205, 207, 219, 231, 234, 243] 0x804800800a000004040002400000000000810008000000090000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
