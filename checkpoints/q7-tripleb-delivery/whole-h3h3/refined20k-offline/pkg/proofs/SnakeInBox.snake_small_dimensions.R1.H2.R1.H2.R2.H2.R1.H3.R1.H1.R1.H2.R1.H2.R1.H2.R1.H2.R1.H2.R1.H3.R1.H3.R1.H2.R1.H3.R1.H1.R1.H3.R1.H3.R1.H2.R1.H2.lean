import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b435865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x1762744d88b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbd5732e4)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xd619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c6b8c7)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2022043e879) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x121812)) (leaf 0x10f1b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3746d8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023f4768bd)) (.fork (leaf 0x114197) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d439865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xb4561234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac3184b) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239454869)) (.fork (leaf 0x19226444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x123896)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11718d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e440879)) (.fork (leaf 0x15629451883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x72064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021e434859) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x114195) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x122894)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x10e1bd)) (.fork (leaf 0xce19431823) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c434851) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1622bc568ab)) (leaf 0x1131a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc8589310)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc70881)) (.fork (leaf 0x1b22844c889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb8569236)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c63857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2744680d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac32863)) (.fork (leaf 0x14227448821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5702e)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea39471865)) (.fork (leaf 0xee19c2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbf57723a)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220438841) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xce595242)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842c821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233464851)) (.fork (leaf 0xe21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc6d8623e)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca35462845)) (.fork (leaf 0xea1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1cc32835) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb6565234)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e638c69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc3384f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c62cc51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1a432863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb255d2b8)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c54869)) (.fork (leaf 0x13224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c336)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda1341680d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xca58d240)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1131c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ce39471863)) (.fork (leaf 0xf21dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba56d236)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c63857)) (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd95ab248)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742681d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d2394718c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x118a2f)) (.fork (leaf 0x1c61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439853) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ba36c6a8d3)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x108153) (leaf 0xcd593242)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45689d)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12e25449883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca29451825) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1422644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1101df)) (.fork (leaf 0xfa1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb5563234)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61ac2582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629c51883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da344668cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x79072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da39462865)) (.fork (leaf 0x1021e42c839) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432863) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x112a23)) (.fork (leaf 0x13e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb155b2b4)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3184b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1422741081d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd159b244)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2ec578ab)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f42e83d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120890)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae31c61847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e460881)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb956b236)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda19426845)) (.fork (leaf 0x1822844f891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131ed)) (.fork (leaf 0x15a2444688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf61cc35863)) (.fork (leaf 0x1101a1) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e43a859) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d239c728e3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c72869)) (.fork (leaf 0x12622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcf597242)) (leaf 0x17a2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de39c71867)) (.fork (leaf 0x10a17b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758730c)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b22644a889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11b806)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1be17c2781f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x10e1d9)) (.fork (leaf 0xde1ac3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb355f2bc)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1941a825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd2d9e33a)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa25449815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61d439853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da394668c5)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21e434867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x2022043f879) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1762744d893) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbc5712e0)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x114a27)) (.fork (leaf 0x13a2344580d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2744888d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b235c2c857)) (.fork (leaf 0x1422744c821) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1b62744d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c668cb)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2022043e841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x101153) (leaf 0x121892)) (leaf 0x1111b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842f859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13225c4a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10d1df)) (.fork (leaf 0xf21d439835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb4d62234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd618c2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd45a1246)) (leaf 0x16a2944a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12681c))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x15e2444788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x1da1b42682d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f44087d)) (.fork (leaf 0x16629451883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1181cb)) (.fork (leaf 0x1ce19c31847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x73066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e434839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x103163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x115195) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb0d5a2b2)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235462895)) (.fork (leaf 0xf61b435863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd0d9a244)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c434831) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2ec568ab)) (leaf 0x1161a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021f43d83d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x120810)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8d6a236)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x20230440841)) (.fork (leaf 0x14227c4c821) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19a2744680d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe21b43284d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1a433847) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x5d03a)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1be27c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x20220430841) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x1722d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e234466891)) (.fork (leaf 0xf21a433865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x17a2744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3a473867)) (.fork (leaf 0x104a07) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc758723e)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xd219422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6d66234)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da394668ad)) (.fork (leaf 0x19623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xea19431845) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x10ea1b)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15224444809) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd259d338)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcad8e240)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19231c62889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d81b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b435865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2744688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd9dac248)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1762744d81b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8bd)) (.fork (leaf 0xe619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746a89d)) (.fork (leaf 0xf61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c861) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xcdd94242)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb5d64234)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23646a859)) (.fork (leaf 0xe21bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1662ac51883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea39452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1c632c61883)) (.fork (leaf 0xd219431845) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea35462895)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x18628c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd1d9c244)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc9d8c240)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb9d6c236)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2781f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x11218d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c440871)) (.fork (leaf 0x14e29451883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x6d05a)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10f195) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e636c69893)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x122814)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c436851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c578a7)) (leaf 0x3482d0560a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021f43d875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc7d8830e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc78881)) (.fork (leaf 0x1722844c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d432835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb7d68236)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b235c63897)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3945686d)) (.fork (leaf 0x15626c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x10aa13) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca354628c3)) (.fork (leaf 0xca18c22825) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023f4768dd)) (.fork (leaf 0x110197) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x11a804)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239464869)) (.fork (leaf 0x15226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x123816)) (leaf 0x17a2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac33863) (leaf 0x128820))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3946a8c5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2022043f841) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (leaf 0x3642e85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1b62744d893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e639471863)) (.fork (leaf 0xfe1dc39837) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbcd722e2)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3282d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x236c14888de883b10745478529915e24ba293c397073a0c0a285cf1d1e590e161c28d748a0b0e146b944e3870a35c226ac3851add134e1c28d6c866f0cdc64644bd866e322a25dc337191112e619b8c86896b0cdc642418f831e31fa259c18f18f9124e0c78c7a891f063c63c4489831e31da19dc33b18c1120e19d8c5e88eb0cec62e446d8676316a235c33b18b111a60058c5088cf0f045fc446587822fda22cc3c117e911561e08bf288a706b45eb436786ce2f1a228c36717890dfe1bf8bb887870dfc5db433f97520f0c19f8b9a889f0f0c5cb444994fe1cba218ca7f0c9510a653f860c862329f4188419195020642213c941151d0c3e18788691521109604d8413023d108e1a384f088431a4c40444099512146c2918a9307cb1cdc3c543d18a360cac1c443cf9522218c4e4899e879b0c5c31d88bb0c610f1e6c4832d1b150e166b480011ad50d961088a888057047c015812486bb22e45464341979e2f4419ec64715190cee62a831b18ad063e6398c75031b063439d818f152506360c68a888673318c56d8c64866f32041918c82818b1a1c0628a8a821b310461f8c1315a904260848c2a8017002c61d8c2b0386002c1ad83c1187604345f48bf91816002c1e081ad1876043461e8c211846304c6038bf7078e2f9a0e1cbfd15a62ffa086cc2b17be2b1c5f0400b879a04341e08bfb06b62fb41c28bdd06ce2f340e1833906760cf41a0833700163cac7948b5c8017002c5b54337866e2de21a0c35d17050cf61a08b9086770cf45d0433986722ec20e1c365177d04361e0835b035a0d9c1bf8c0f18222ff45ff8bf917d22fac5ef8bd9178e2ee4086833f06762e645cd8b951712070c5c3410d97522e8c08643cd87820d6c0d68c25184e304c1e28c0b17f22fac1e3cbd7179e2b045e843c598262ff45678bfe87870f0c5c28313170d0f0e19d8b8887832fbc18e8bf086b706b41c28bda835b0f041e1835b067e0cec5d58bad174a2e645cd8b95171206b45c343c386fe2eea1e0c36717910e161c2837f06ca2ef21c2c36717950dfe5d9800317690d9e5e0831717850d9619c835b175d0ce619e8339173d0cf61a0833d171d0d061ae834117010d761ae83651e523c9c5ad436580162da21aec33716ed0d6e19c833f17390ce619e833917190cf61a0833d16fd0d061a0835b1e4e3c945ac435b80162d9a1a0c33716e90cfe19c833b17150ce619e833916f90cf619e833f1e4a3c8c5ab433f80162d9219ec33716e50cee19c8b7b06760cf47908f1f16a50cf60058b6086770cdc5b7433986720cec7918f2116a90cee0058b6286732dc419bca8116d9002e53e8b5e8013002458a800a866b0024589800a86670024588800a86630024587800a865f0024582800a800f0024579800a800b00145588006864700145578006863b00145568006800700145558006800300045548002863700045538002862f00045528002862700045518002860b2a0c53f8a9c86072a0453e8a9a860329fc5418a9885ff29f45408a9685fb002c53d800885f7002c53b800885f329a400542f794ce002a179ca6500150bc652c800a85df295c00542ed93fe002a168c96b00150af64b4800a8537221c0034297910a001a148c883000d0a3e43f8006850321ec003427b90ae000a13cc855000509de428800284b3213c00142579096002a123c8490015090e3a08006847f1c6400142398e26000a10fc711000508663878002841f19c4003420b8cda001a104c66b000d081e3168002840b18ac00142018c52000a0ffc627000507f6310800683f7187c00341f98be2000a0f1c5ed000507862f58002838f17a400141c38bce000a0d6c5e5000506ae00385e3000906a600385e10009069e00385df0009069600385dd0009068e00385db0009068600385d90009067e00185d70001067600185d50001066e00185d30001066600185d10001065e00185cf0001065600185cd000105be00485cb0015058600485c90015057e00485c30015057600485bf0015056e2dc800882b316d400441578b6600220aac5af0011054e2ca800882a3164c004414f8b2200220a5c58d001105262998008828f14ac0044135884a002208cc4210011042e1a0800482030cf400240ff8676001207ec339000903ee19b800481f30cd400240f786660012077c33100090396197800481c30c1400040dd85fe000206cc2fd0001035e17d800081a70be400040d185ee0002067c2f3001103361788008819306a400240b1834e0012057c1a5000902b60d180048157068400240a9833e0012053c19d000902960cd80048147066400240a1832e001204fc161000102060af800080ff0564000407d8162001203dc0ad000901e6055800480ef02a40024073814e0012038c0a5000901be051800480db0284002406b813e0012034c0810001019e03e800080cb01ec000406380f20002030c0770001017e039800480bb01c4002405b80de001202cc06d0009014e0358004808f01a4002404580ce001201fc065000900ae031800480530184002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a823bec77d174d116622c8c328cab195477847e78caa3bba3f2c45918690d061a08bd28ec71d8c5f147e184461e9c54446e384da09ac181830d0dc60dca3efc09b05ca09723eec24f15ba094a3ecc177019209423e9cddb073e37723e8ce2d121238ba20cc2df08321b6c09047cb951e251432b892b111a0c023e3ca8f1256096435e47c186d603ec1b647bf86a624aa3d6c7a504620c1400283028f57353c16f8d4c8f53348467e8d048f0b2444550478390721ff23c0c6930ff91dfe1a989288e230dcc55a836e8d3f2a3c2d486a48be724144808aa0893f2a4418684ad08f511a604d858904b9119654581bb056a0ab2175c521036613ca16fc2df05d620f454442df85be2a2a229ca8b05760aa21e2c55515290f060dd82a8875705ec16281ec86b72424546433b952210cc27e84768673127c54943378a4a1c420d6c3130be5063e45d88b7060104266ed83ab1bb90416547892d168a24a2005c3390efe0cdc0c7836718e20cec2328453001606b41ad83c118a230fc6298bfd078a04145ff8c4117a21a7a082cbd717d604245fe8c3f17be0412084cbf917ce2fdc6068c21021230da229c453180e11a40868c1c88cb11a40868465184230e40058c528eff070464d4339995a32ac3bf833919391dfe1b38c6d096612f4241c1c119310d9e241877f08b230e41b3846518451dfe6278459186630ac6268c4115ae30fa22cc367183e30741e2837f867e300a1b3c33f08a6302219fc4590efe1e041b3837f0efa0cfa3c0c34117a91dfe3b18be48efb2e8c02b8ba48ef3356c0038d5c8ee3365c0028d988edb36941a98da68ed3397c20a8e608a273b042898ec28cab1954776856b1dd5195632a8a948ecf3c3419a8f0e88cf3c540048f1688cb114c60684670ec60d6c5f4445388ca1d9c1a084528ecf1d8c5f341c1991e07046484765951a24fa3b1cbdf013a2f823afcc3f18821c2438183048eb717e43584619951e23e430c4759863a0c0a3a8c325069e0c1a3a1ca9511721bf23a0c86511c51cfe75284c31d4d1cf646086390c6112de75284b71d4d1cee54683bb168e23821ddc8d915190ec61dd83b106051cce2c487250e5f1a74393c09306051c960c186a28e3f38b4717891715191c7654a8a1f168e289238cc06b00de0932211c51b084515ae2b5856d8ada2a4238bc55b15291c5629383030092171a389c3e701ee0fb2388c32b09351c3e0278388837b06f43a88a8a8e1b22f4547456d947615b454a470b8dd20c12371c26904d609bc18183ad0dc62a7a37eca3712e6289a37dc4f70a062a7a37cca9f05ae09a413146f78a0e06dc27446f5836605cc10e81f28de709ac0b982528de300f408146e583120972371c4f7075e0dca370ca9109fe10d423b46df895a12bc18146dd817a02fc17f46d7889a112c17f46d3882a0e4a368c8a9115a0c12366ca8d10ce24ec45c86cb946e1af2364ca8d11be2cfc47046bf8a4e0db235ec8db15191abe4cd8a908d4b24bc54746a384d6099234ec25d04c6029434bc26d06051a5615b82cd0ffd1a3e382870715411a364e589c7138a272418286ff0e022a82343cea5139a3a9a33dc59307d219d64898919060919ce4998a8e8ce3244c4888919060a19be3cf8aa08cdb093455f82508cd70d4c27646698f062a22277c4ef15fe13a20baca91095e05d423e46678b0a157a295c52b09d1199631c86b084232a2430f85210bca0e2410880ef0cc7028c18145c9919e1722330ca8b0e9a1ee43ff461d8b4a187440c8a8a8cbf16945478a8b0d0a20643a4883d1001197644583008caf2a3c46686568cb73bcc2c58ef48cb31ce41804657911624aa326ca8b1032193232aceeb1dda28fc54646538f162c6c3c446519526146c276464d95161d2433b88391001085e56f82168c6f257431b464b99923372324cd1104e2344a323c6eb0dda17c2321c6bf0d961ada31fc43f0a36139a31ec8e315190aa61548a8a8c6f2104535462b914e18aa31ac4e7161213aa204c521081118ce76a83311dad18be39b83048c5b3a9475389d713b20c12315c6ed12e118a656181228c4f37fc70a46259cd60cbc736461b9dee186a311c2e10245188654586851005187e290838c8c3b169454586770e92172a2efc5df1e01186e2ef8efe8c332314497460d938e271455045f58cf21aca2f8ca4d14962a822f7c9bf152517b640c86770d6517ae54989bb16a226fa2f4c7af0e35179e5478685125d179654485210429178e3c887951541178675284b11d4d177e77d83331df9177628d8a928bb71eec3dc83008baf232c2eb45d9903219dc35845d791920c022eac78316621e122e9ca8b105a0aba2e8c20f060917362e68a948b9f20642e045958b2a2a322e6c5690ab90a9e1538a8a8b9720e440045c9919a0c022e3c39115f20e322cbc3330b2d171654582e1055d170e1578a8a8ab3156454a45c1928a1a1435845bf86920d1417f45bd952211dc23f80ad095a0c0a2dcca3d1441085610a8a888b6b26044c183008b672a543da8b390602260451345b1887e160c2aa45af92a6256455045939206164a2d4c93d126e2a822cac29111be164e48383048b231ce44c1871a8b1f2a243c68b2f0f0d1636096812f060514ee2c285548a732194299c9c9133914c62aa852f877e0ef417f452d84ce2b8c131452b887225fc5484291951a)) (q (ReplayFast.packedGroup 6 0x70465a47ab994232d2269c46d11c638ca236c46d11c2387a236c46d11be382a236c44f11ba37e2227c44f11b6378a227c3c70f5637321e3c3c7089e11b42698d7e878f0f1c6dc444f8f86113c46c8d448f871eb44688d2e8f5b1df44658d188efb1df44648d028efb1df44588cee8efb12d43be8cde8ecf159c2b186f8896b122425a8cca891307042448cb6838311ac0e08ca2805b003c0068313009e16fc016462b92920cbc3154731882a2582391c79d04521eb22f4c75312ee0c6c39c87230bd1184642286108cab27f4398463394aa1f0a2d5ca5d12c9107e52d891c8197107c06541938b56064a19fc33f12410f0e19f8c2f07861d9c623446b867e11ac3198c308a27144c32a47698ed2195248bc513122d26863b48916933f3a8c759499d9d423aca4cdcea31d6126667508eb092ff3a0474949799d023a424b8ce4f09c525be7158e3e92db38a471f496b9c5638f24b4ce291c79259e6ff8e1692bf375c6f6494b9bb237ba499c4b91b851dc63b88dc4870b34e41c249319a760e12497cd0f1a4524b66868d229257343c692492999ca33e2005c00b19ad24960058cd4924330bc235433f92420cfc60249219802306a233cf0508cd12f6781846689673c1478444839e063c2205dc0bb197d111605d8cbc801702ec0058cc086cf111465240bb9242120c25e84b301760d9c6374921888a32a248fc445194d119e78384668bbf3be42ef46559dd2195248bcee70ca91f9e77287e691df3b8c3f345139d7e144a3b4cebd0a251d8e75c87628a0b3adc28244e39cba138a26ace5b09a9189672c86250ed23992312c6251ce1238e70d88e19c0e237e6fa88dd9bbe236e6e487ab878e36d225ccd8509711dc66c384b88927360c249448f9b02123a3b6cd7d08d90f1e269876d0ee235ec1e38d8c8ee31dc46cd476d8eda36a21c2cd4b070911566a4845488a3351c22847799a86113a269c8d909a61de46a087ab1aa11de63bc8d5e91b334ac468cd15119733fc464cceb1163336c3beccc7096b32cc244c1c1193d11ae62283c283831d9c0e084b50912319c621846a838307046494767985a18ce6008c1686832e541a0450b97260d02233c50b08ce1d9c789446788ce3c6a285c50b0c661d9c788463388ce3c62289c6331da6144c76446338c663b723b1c7631da2144c76347638c663b6a282c5051d9e144c76245058c663b62271c4e30ed239a2271c6251ce9135626a87691ccd13563128e72897712ec3b48e628977189473744b9897212ec1e38d9489771dc46d144b98eda36c2249c49309720f1c6c944b98ee23682249c76d1b5d123e2478493078e3642249c7711b3d123e3b68dac88db11b424783c71b1d123e3b88d9c88db1db46d54385870a11b43d58d5888db1de46b344558a0a11543d58d5688ab1de46b2445189c611443d58d5488a31de46b1444f89aa113c3d58d52889f1de46b04445888a12ec05d8c6b092511160e08c9687870f0c25c848f08da31a21e1c1c119290d0622a8763068211441e1844f0ef910e62228a93087225e454848ad9d96148c76648a99caa394c2138a8c8cdf2414480866f0b2519c648b86708a632a542c08530914f2a542c2853081070c5c04a808282c70c6c0e2818502c5229615a817904a11e167168e2f0e3e1e1244ac317010e020a3c0ca8b10721e023a8c0010ea1224618b80b5012a020a39ec78115151bf618b873c8d470c5c04c80828d1f1bf454a468d83021a8a332c9c5138e1a3c34646378cfa1992004c0090c6d174e40c85d291130024535488795160adc1574591863616422d8c5b115290f3634c87b1079922161f88ac507d51ae63598b1f0d71220e547892b165624ca440c1ef15b207c2314c629024d20064008a8a81670c7405947878f0e2a223c6c78d151115762ae8a948aab155454a449b89362a4a3c4c78915111e2e3c58a8890b3000442c487f8662281243ec99d152121ee4dd8a9290f3270c5494877937a2a4a437c005111121b64dc8a928b6f27045494335866a16da401c80315151ffe3ff8a8a90d72384546486991ba2a320c8c18d03210c1e000830690af237c5464855865e25c2429c933151d21464958a8e909f24b4547447788ee2a42426c31b02c510ae197842a8e8b0c8c3a2484b862e020a424c31300591c6e4988a8e868700141a1447f88fe2a4223dc47b152111e623c8a9088fb11f4548449d893a2a4a252c4a51525128e2518a92894312845494535866214d2109c213151101d6001807485eb0c6c38d4007800e0bd2423c929151d210e4d08a909083268c548483f866a298a41eca25152920de0048a6a9063287c54a4805900a2a2a3fec99915211f965138a948c63288c54a45bb94422a522abc55715290aae1558a8a855b0ab45454475862e18c222cc80115150dfe3fe8a8a838700242dd40bb88ea02ec624810d187e310462586ef185630bc60c837f17fa03145ff40bb8fca116461581c30fca02ec1bf8c1b180211543b1834108a20f0c3be844f17262adc5ca41c3982630640e1837e81772ff405d8bfe905f0b6c158482d9a7e0b2469e482995161ffc59a8802904b2a2c40c866090470d3c1a882fe903b2a4c2c48a9303160cda403c8130c8a1ad23fbca8f12522d0c352479799861e5c66247f3886e0bfa3f8c0090b4616ea1f2ca890f1e0f923f4c90f122a) (ReplayFast.packedGroup 6 0x8c41814b838826026c1f3470b8dce1c2a054c1ed015207ba5c0c24b0156093a5bfc13102662a7a52ec83914b92df62d285ba96f70b7c1324469900a0b7c2344b799c96266426a89a116e2177c7468ad71d3a186c756876311dd172e34985ca95b70c8c1824ad5936e27ba4f6ca8d13da21a253cca8b0d0a20a2456c50b15a922a645688a915b637ac6fe8de514f10d9e2858cb11512327411183671972333253ac8ad14e91da6456876892e322a44b844bb95b622a425d4505915a1412312c8a90c49247e285891e8edb29fc3b643c78a1629fc1a083c71ba1123e53f848e8f5b142c1a087ad1a65124e53f8492926729fc49944458a1611125bbc50b06cd07061a0850b038102ee28580ba91b70d042858a7f11b51df628583410ef911b61a08a7f0a1611b2227c3410a1629fc2278df68f870d0428587c296eb0d0428587ad1a5912d62858341096912262858341091111ae285834108d504362858341021924a60058928934322b44d04513915a144a48bc8ad122d1d8e456876292ff2b6c4bf497995b625e226ac8a909a9138e4548e5109c52dce56d8e7c96e32b6c73f467d8cfa1a041804b6f831221325b6ca8b05b6221a194c32907cd2dae0f6805303e51e0e3c18a8a96d32a341808b5710b61af25b3c1cf03a20bfa5acc5f90bfa13fc5ac4b6589da2bb42784b638c92347a5b0c41512b60cac1f34b5f882604940918097009e0bfa5aecb1908562a7a5adc2bb16b306ec0f64b3b90d22cec42b4b57917e23041804b5581fa0c0a451c03d058a228a560c93f15812d4e688828d1a252d3e1fb83ff153d156e54a85850ab52d1e62086ef187d2cfe4b989db108524964db892506012cc616c82ac96573ab475786871d2e3a6a592c86506092c8e54582db01720aaa58fc93f0d06214258ec50703762c6e2748b0b09d52c661cc839b153d2c56136826b0e2a2c4e293832107252c46187833d0d79022e04586bc961f2234582c93b10a12c0e2838afd836613b257cc08904da094a579c7d31bd12bae3e98de495cf22b474f83c3133e245c3b18ae18bbe23bc30d8ad6898327342608a92924b2a4451b885f0d5d002e28589250016088c657400b888a002a56dce77087239e2285cc6302f631921a0c50b00820d0256bcf0b08cd2b561b380ba95a706ec28d84f2959f1e5c64e4acd95260cac564c51b09352b1e27f89e182f207b24efca19142a21b219bc33715251a464f089df0609046609a811907d906b6348861703591bb6027803180622122375c6eb0dda2a82562ca8d061e2b0632286bc93db2c7c31e42a79516072417082a68a0327b42808a9092a325445464abd806a21222eac5d515112ade2b0855e956b13fc2744ab181620c0a53ccdfb1c26389453c44f589ea2a7a557c78f06090f0e7568eaf0bc23a5474d433f8f2e32c43d5410d867e04341e14aad9bca2aae6dd8dce95533a944f08ea68447330c1118cc4954f38b42018e2e90ab162419583e716060fca337c66f10aa2a8219cca9306722be42514aa59d123a6a551ccc30f4a331254ec32d07e12a6e0bc824a953315a42af46759c5a19d47174a9782f211f2543c63d04161af2542c08f01651d2e661879d198912ae255874a94f325bc4d289711c9625e426a8a789507389471c4a819c72392a53fcd7714c635e253ec51b09e129ee16d82a694f3266473f8a751d1a29de74e8eac94eb26843b185df11de120c30d84bc8e9712a454f47478e8e1d2c1804a7399e23412121c6af04862102538ca8b054e2b9c15545f78bee06b2537c6030dd21ada536c1bb14d713fc2774a69951a219c52486bc94cf191441386b094b7052454f45739032296a2b6c5730ad929960c6886c8fbf16240c587de94c70c3c5464a618a0e00f41b54a5f84c22b7c1314a5d9022296e3a4880885df0bbc5504a59887228921e2ca950b0a0f1252bc75703760dfa2b5ca37152a15ac38b4a5586fe2ccc4014a538a0e05e452981bf03d9294e28381790616287c0f64a3f8bf606b251dc2c9056a200a51ac26b0302085a517c7550ea60c02512c9c31512288e3ab84e8943f06dc17f4a0f8cca276c30086b8940b1d3c3a6830094072a242c787950f2217c22ffc5ff0359061e0c3884c94030db457a837093ff09b4049826093fb2a3431d8a4913eb2a34433896493e71a4c49f86410dce206435a49f192ea25dc18049ef90ba21624f2c2cb153d27762c2858b1061276e4e489cb0609274e21c842d087e2a4451c85ba939f0b7c16c880284cf00ec440421784ca2b2413342159512085c10a49c389d22bac27847f3886a1fca41ac835101a20024e0ca950b0a15524dfc2df05b20dfa451c50f02f207ac57281ec843b087411083029143228445186ae937b00ec11081f093770b140b581ec8a5725cc29584fd152126e601981cb10911a2e3458474936f25ec4be83009283250454649ab84ee09ec43649a59c7638844d1ce031c192596546893b0d79258654587550d360dfa211c4fd085a108a2bdca93095615ec252494989fa0d1c2764921952616240c4849a923b3a1c74c44bb9cf6395c25d48e39c623912470ce091c45237e7048e1c91bb37846fb48db878e372a46ccdb71b951de66db8dd08edb1de43b648d19a2e34b2465cd171a6523266768d00916333b468344b5896a33720e0c1c1197521166508cba8f87))) (q (q (ReplayFast.packedGroup 6 0x1a144148163151128364288415165912fe25f89cd152509ee0b5827a93f7169429f854f13f605ac13dca1b1432283418d8b69151e2a2c342833b14c62a34560893f1622214435e824b04f618e4164830103f21ffa5b4c1b712e62dbc5494acb8d361a6418044d7836e2dba234c1b70d361a642da8b6f1525061e50d8a19141a03dc54785a5151614fc2a785490aa22b2c5478a8b030e1a645d081631511061e54784d70b6a2a4c0c3846915112b2e5658b69151e2a2c34c87f7105210545d7833d151a2cec23a809d11d60fb25b4cb69172e2c545d64b6986362a3c5458829175e0cf4546893b161e2da258ac33d12c92b2e0b18a8894b7047c5658120830f07140c3487992762a3226bca8b0d362c52234ca8f1516204441487490d3616d4549818908d1126e07f80c902a2149c2c683030e2a012401c840f14b601d2242c0cf153d03e60c48b6f15860ce424d84d7019203e42938485060521d6291851b1526293c43c45dd977e21d443985dc977f0cb44424b97951e1a6c18d869906022a3442f8a9102e22f025aac63910be0c02597c25b07d70fb457b83ea965b0d4c2f2466383e62dac3314a9d836e0b145e24a158f662efa504c873153927ee2a789fb1412141c0b581b7109a06340c483470b6e148c27649fb81ee15242a8854f142a153c50b8347036e05ac283884d16de06344fd4b15833206545e48a8a942b2a3c0db816b109a063458a88c5142a062443b832d11092c565148b8f0136104c1f649fb89da148c2db498580aa187a47bcb2d152119c620a8b148bd70cb4195817d952621e4597887682cf026c1f640f782d62a3c2d28a8b151a22e45e1893f0d4a059c0be85db163e0d4c50b8a1b01ee153c0b18a89036e21345b7818d02fe2a4c2db88770a4e27ec19686d282fb03dc0b38bc3151e2a3445c831b0b4a2a2c29f854f0a9215440b5893f10a21a943df81b7109a05f4426818d0bd623da0bec18d0dfa0c040fc81e30ffe0dfc40c88131042207c17c88f7049605f428385230a420cf45aa81f315121e24364879d0f4e19c247bc50709d917ae04e84150a46146c2f5832d11ee0f9a2f2ca89009614841c6805f0bc90c3e024862884cb2a4451b8973165903de5e185a50a7e153c2a480f7141a286c132807f02e22a444b98acc84cb2a2c1328a55061e02045cc430f951e2a3445c884d16de2a4c5a68a9109fa2a3423b847d01fa0c3c05389d913ae0c0c0018305123227b2132ca8b036e213413282c91052058c5444265951e2a34132893f0a0e2f140f680410309099654688b90496094419e80a516aa261435e893e830b204c32286b081ef059c5e185a50a7e153c2a48551172e0d1c5478a8d127e153c2d28a8f15162f0c132807f01022dbc549818d02ce2a3445c853f0a921544352841517a21eec50b8a0502fe06145448527179e03dc22c881897a3099403f854f17a216945e18a8b105220625e8c16315112e5e0db816b109a2f545478a8d117224fc352841510a20d4c0db884d031a2a2c5cb87b3142e176c5e981f9059205fc0c4818508b22a2429380f7179d2e5e5478a8d117224fc0db884d17a22f4c1648829172e2a225eac18915252f4e546824b04a202945aa8a37179a215c19e4b55952213fc5b58b5508ed2f460db884d15162e5c544882910252f162838bc48dc7280401c86e281ef284454587eb1066012418180fd01ee0cec5c189c5138e2f444c7883f0b5d2f3e1c683910a460cb4436426582d609945478a8d127d09965478a8d11722f0c35284150a9e21340e28a8909be09942938bc7071a03dc18180489793204450287fe978f1b4c352448580720dba0b3ca8f1786153c2428a8d178e06dc0b342658a9209ac132865e965b21f4596884082cf09dc1a98a8d10be2f245498bd3151a28dc42f8199033a26dc45c817b02e221f40b38bce97a721340c6817f030a2a245e885eb13f6141c2764bd1951a28dc45c8bcf951a27b45e6c91913b62f2e00183fd06052f2628d850709d92f1e54788b910a224fa5e2c03d03d912165e18a8f151a22e429f8bc7090a09ec428893e890b2a445478a8d117214fc2a78bc904ee13f40b8833b08fa03f45e280a7031a020418189490006148c24285ef152621b44eb89d914120c1448c89ec97932f0c5478a8d1172214449f4bc7952205c45e04bc58a9e06dc42646bf868e1afa5e1ca8f0b4a2a2c3424bc1861e0cea5dfc16704d619b252dc0cf14b52ef6024812697772a444358a6302e211da5dcc17104952ede0018304976b2a3442f8a370c792ece07e81010e212ec64398858975f20440b88b9e90eb21cc43a4ac384ca2b0c1304ba997522a3a5d6c16b17570b141254ba98d0a2e9e4a28850974b05c423b49ef911627ba43ac87509352e8e0de84ec97432a2c3d9881110512e7e166824a97330b7c5cc4b9d8e92172a5cdc3010b6a21cc44588589733026c12e4b9780fe058a1b2c2e506c92e561c783931575173e30385ce971f293c5c74b9392e6293c5144b8d85922e325c8c05b008e07c25c7cb6f15252e360b58b6a9717204440b81ee9713026c0904b7b95161a140be87b302ce058c135817f15120944426875716f60b2422c417d951606dc0b2884d014a05f45448829102620841284123824601b408f4b878d3617222ebca4f0bae28a229dc53b15292e166618cc50452) (ReplayFast.packedGroup 6 0x310461f813a95af2a447418e891d3e267c4d085df15ae186c4778b2b0ec52a76547871910a224fc5464a8180e62a72471ca43107d22f654084d48ec317843168a928773376c1dc8ddc876b37741da8dda833f238c25d4077951e14f40cf88bd00ee092c15a8760917b094415a87618d0a2a2a38cc8bd1519067e29e8547151e15440cf88bd1519067e3b08a8f0eca022419e807704a20b2435882b50e321ad40fd819e8ec314f4136824c8c67141c57b460f913e36ca0cfcb2710a2227c3b0885103c20d4c02084290c1e18443198893033e0674447419f90a20d4c447819f0042007c00c872f0f7a0b7c4014b2788b20b7c1314b05951e2ea432ec88d0cb92bde2768b030eae2a22560ce851d112afe02a8a88953b01ec126455d952a155c580855c950b07d455c81f294cb2a2c1bf8b271009286654984af03060ce2344c68917fe04346158b470172304c2354a1585b60492506c10106052826125807704a127ee6828d1a93bf2a3c3448ba692c300dc463c22103ed222651e8ac090f32b0454646978b1a2a122e5c26b0d2d13ee46188c7060100360e8800d069a00cc2e544f589f613d23f5c34707a11fa6547893b11722c3c32b83008eff2a4c4b989db0b6d1bee1c78af707191b8e527868e8bbb0b6c137857d0136098a2ebca8f11722c122e5c2ff0dba21222a7c9450c0e1aca264ca8f1172130e49f8850859b0b3415b84b18b962a2a24dc2bb03dd121627e86be88d313f4371427b941a1a92105c22b045e2a7a0a6c097109503e605a80b705fd03de07c8a9102e215442a4854f0a7e167c2cc85a515162a3c07b89fb041603e42ee814d08d21a6434d827b152213f419d847d061a12c426684c309922a34181858d152600e42da85d70a4e012435f8a3d00ea1014242866c85ef12c42658a930606275c5db427b952213f43d98a1502e20d1c293847d0cda1b8c26184c904d2096e2028a9e829b2a3c2ee8a9109fa2a2c12d87b3142a1bec0b8833b08fa19b418684c3099209a41818a9f007210141d9814d08560db420a877e84b72a3c2ee8a9109fa2a2c12d81711521096e19d847d061a12c42668a8d06062a4c00189d713a227644ea830502c62a244148817173e0cf455f882114aa206c406883b0fd216a45dd40f982d603e20c3cb711d1903e60c385510a7e03dc105827b13f60c6c54785a5151616642cf85490a9e058c54487eb170e1a6c34c89b706020d1c2eb87b3142e2854336852704de09a417b80f9139a21e40db884d031a096c1f5887310da148c27640f9868e2a4c28d8189093603e23f5c20b13f603dc2d285510a7e153c2a48889142e28744b081b70fd52586162882091132a3c5458829102e2e7c164833d151a22e44108a55101a206c41d888901022e62444cb6f152627144e3860d0d3e16a415e86c890f3146c0c4832b094d175e1a3831b1452175c549851b10f22e3c04080f91586126e24d833890f30cac44245d78bae216604d83ea8fd72a2c3a487b30cda09ec547884d16de096c54989c5138e1fac22c8833107621e442c89e9107e24f454648798d3e2a323f5ca8f0fd6203440d8a8d10b21a7c4fc888890b3105459648179022205c410c1b71789061e547816b030e22e454645dd91722a3226bc81513ce20fa0c3c5dd08d22a3c18d882108d2169454581870aa215242a7853f01ee1bec26b8a371519135e3fb84151452135c54981b7171e0cac1f848218602223443c885089af065420a831b0bae0fb404d41878a92153c41084d70a92153c10588211522061c54e482180fe20844b98acc904305c454844d792e6135c54945dd88d22a3c43c865688d32a3c43c8a8f0b4a2a2c34c831b0d360c0444585510a92153c29f80f7172e2e1c33985dd12f62a440b885a515162a3c2a784688bbb105442c85dd141201fc0408b6f15251bee5478a1b143a21e4251869b172e176c445867310b210542ee8a0903122a4a251ca8f0cae214444685da85ef13dc37d8b7f080a103c215427b946e2a32105c16b0a9e14fc54789fb0aa215242d280f705ee284450e8821142e09ec5bd8a190aa215242a785a5151603dc29f8a8f13f609ec17b8a17142228744b088210606000c25189df14c6082c4f649df93be06dc5b749df9516258418180030946141c0db8347109a13b40c681a715162584181800314c6148c436832d151a2a3c49f88e50b26277c2f34a19836e2a3c545868506361eec3e58527068e21345b7818d15262734283837306de25042f38415179e00a41818343070e13b24efc41507e125865318a8f0d0a039407d8a8d13da24fc2f387bf082a1b4c1f8852309be146c4738a651099128e34889db15262dbc0c484df09452086548817109fa0cec23e8a63061a2a344f684b1099a0c0c49f829b1526000c35e89d905f3190418242f785ee2a440b882f7151606dc17c8a188bfb14844a442f9909a2a4440988211032094405284ff08fa2e34265830285ef2a3c17b893f15190bde0b58a1902d62da45478a8b0d0a06dc426818d04f60c6c409880f1042207c40c825104960cf44b0818905f22a4c46285c90bfa199417b89de8bfb1adc2fe850703d925865d78a8f036e213418d89610b9228a45c78b2e975f058c54449df977e277a5b4ca3715192cb62d783ec85f32a3c54585e703120be4549860d12a62cba50cca8f1516)) (q (ReplayFast.packedGroup 6 0x24cc69a895f08aa189c5b989691ba601b46f489991bfa2fac53a476d96e21db2622cb7108a924c65b8893096732dc41c248db96e2236a227cb71089d28ae59c87e48dd728ac3754c438cf2251449a4adb95b60c0a61ec40d027e04aa61dc0a3014207ca61cc52f0ab130de21f84ec986b10b4619c4ff09d9019e033806907cd30c6052830280e30fc403883e6985f253430386b0985b375457945b9952a22e42dc4c29952a231441848098cee204c4044895877e025c44a4c27952205dc257847c984b1f4470c44c18ada28e412544bf897e13041814c239282214445c8a8c8d03185c3404b4d8a0e06ec27447fd8ffa2d345f94c218c92346a469c50714490cd62b383348ffb235446987fc97e7235446986ae90f72a4c4368b4d10f5121e74a84871d2d2e4e7528ea713b22fca53eca37172518fe53e8ae90c7d307e54784a30f722b2a406c80d10362a8260ec9411276298217cc2f91519306e3c887950b5d30660028304982f1ecc52e4c158112040a564c2db04c6029412e40eb95262b2428d80a70949039e07380eb06d5304628d84a6981f09ac1284c0d84a20934164833d0d61288e51184ee85f30be42ca4b2b81122caa5ecca8d12062f62605c507037613ba604c2db04b92b265648a9296d3023c5b44c0784de09a454f4c05811e04a2601c017002214ba600c26b03062b0a55dc39315760e3a405c80b106620123dac7b50f6e0c02368cddb0da237725fdc52500aa0e225fcc40704b52fde16d8a708e0b085c135872e8dff1bfc382862c96e334fc1648d3c81772dc405d8af1197102ee05d8cd095e3330c6628cb115e232ba5facdf31be21c345464bf39d4a0bdc75346818d0228fa396ca910e5a219c5f8c7fd169a1aba511c1bb14462a2a0fec1fd06092fbe29184e697db110c5b74b8d8a46146c2db4b3d911a17da53ec43f14f92c1e0df86ec90872a4443e8b3d108512765bc8b87171a02ca19bca93066e14941958b0709392fae7088ead1c4a3a7471c882d030d2fa664e8845199a333c1118caf0f552f9e546842710ad130e547818f09852f96547871909862a3253dca7b15152f8e5cb8be19c6a38dc3e88e1911bd1826304884897bf2a345eec8b9151d2f6e33286b897b321944f64b3f8c821b9c35b4b25952228dc4ed8b3f04ca1ca459246f5856a1bd25ebc4150fd50aa654582a915a20ab25eaca950ad21572495c92b19fa34224bfc6b304121ac2177c2f305dd25e620a832507cd25c64b8897e89c7138c4bf448f89c625e2228c451091d11162228cd096e302ec669497f96e225fa312cb711d1d12e63128e311c91124e2498a7f097237125e7c4931b812dce2498dbe8c4b18945b944d59c9a13522f2ca8d0cea1e8c3cf87848a23171c5e742118bca08420d1c1a30a211a5e010869695ab067456a4b3f967e2a42492c92515211bb605b86ec961f2c3c5474b1f963e2a3a5e9c7b10c761a2a41ac8351515288654a8a3712e628824dcc34d137114e629c8a9085ef133417b4b3b96762a3252aca55151510c619e84308623298c1884845923e21125e8ca8f127e19e43524bc9949e1f925e1c12715a204825e0ca3d0c611106220844305fd2efe3d985ba976f28dc54a4b5382f20922596c43f1525291e27e84e8905b392c26a4511905a2a4215cc51106690ace15c82b3153d24be06281b0915b181c304836a905b276c395887c8ee30b6c296454d948e20fa294c43b087a0bfa12bc2b5049d06c6547893f0a5101de06080c305fd01b64b8897880632bdc03b8a8f0e32151c72085511dc214f42a6806d193a05ac56c8179176e21443528353006206c45448caf178216940df8ce919b222b46718cf5193a00d428381ef15220d4c0df850709da146c54985230fa63ad45a98cd919d224a4497882d1a4e0e1420a8dc71d062e1c5c68b7917fe2a9c57b87191be62a347018bc91b66183c44c889d112e2cb419e80890d921af435886b718260af45218a4104ae11ac3d58ccf19c233c468587a91a6a1154249877112be189c5df895d17861baa5dfcc2b177e346c6988451091e37046e98de91bfa38444b5897112f22cbc4ac8bc30b5d2f2666c8b87171a2de45968e030e3237cc6e387d316a633a4494892f105a0e14499895f0c4e10547418a91154e2bdc19e80890d92304c23587ab199e33846788d0b0f5234d422a84931b7e374c6f48dfd1c2225ac4b8897911da2cba5e1c60d0f4e21fa5e0c07702d614ba5dfcaf719d222c425a8b2d0112304a0d8ca8f0e322edc42883530a9a1484581403196ee2ffc65c8845195e11ac609852f009e02dc0d88030915b32744568b7719a2334c1118caf19712cbe1f48b2f06560ee63438a92876b0ed41dc8a9e9777122425a864b044632ba5dbca8f0ec901b62d2806c975f24fc3524129824a2aec0944b8d80d601bc127406d8a8e01b45c64ba79c6a2e5e5b98e470c492e3e010801908b20b7c047869c971b2a2c01080190b96023c593881880db2a2c01080190a8e1d24544806d0b96297c038806b165901b654587491512151c03d806d14bd188e02a8622970f01e403e824e96f7096c5ae4b7980e601ec1274b698042006416d869c962f1ad458b86b6955f1e4c5574b2f9c5a3bcc70c83e91c4a0cac71c8e9516f12afe55f8418965b008400c85cb012602ca595c021003e00642e5869695ef) (ReplayFast.packedGroup 6 0xfb418f87269a6334c42284d2f810a212a696c0990d461c4c04283029a5700ec1ce836e9593026c5644d259c4a25bc4d2806d1a4720b44cc81871a433a747568ae18ec62b8268cc26d0b96149c18f83909a2f2a543da85b8828b051454f4059844201644404d158ade09bc4524d0f864a0c1a55cc5770ac61c5a556caad19750dc61b98ab906e12a662948a989a1b2a442b481790a1e14a423b45b78c5e16da53bca910a1e236253ac999030e29dc53a498f931e18f2683c09b19d9340e26584cd0605097e04d8c0705ae097a63ac867146e2a1a348cea50d223a9a4f2c2c113c92f8614d863c9373383c7108e0317c1013602680b7137100ce63a82fe805b00cc0164d018136296a073c0c50d2618a42c680e701510cd616584070669326e05c82b7105d2cf63098b3c974b2a442b48ba491bb20e43c18b3708b1236e46d87d311b9236664d8a90851f236446e4281851e0a0431e4ca999522a425dfca95147a2efa67fc5e30b1d33ee16f8668906f15bc58c427f9a2209fc6894341907620da0cfc34108da38643e8819e9497292c3f2484d82e22132300c6010dd21ae223dc47b152133e65458c63189533be2908a8899bb32bc66e8a8883f707ec35a4ced8e261a72556cdc71b661f4c5564ceb927e1ac266ec7c319b9339e2c986410d9133960ff8300995719146554ce3867a094a670caa70606337e71683fd1c5d29f64598a7c99bb192c56784ba95d7371c6de8dcf15d52f2e7168e2f154e2f2c33a416582fe059266dca9110ca210266cc8c9170a192a66bcca719ab2f6417c4cd38b1616143474cd18c2a0c12665c79d0f4a0c125f6c16b17d933262c585830fc9331e1648819192d0a2668882891a2533060b5884c995305e453f460b962e1adc30581ec956f15e455b402f805e32a265fc8db11b9275671683f91c5d27464e889d5154132f642f8878909300d4424838106dd31d6297875097fb037c53048ef91de186a5fac51f163115962b08565153d2eee2b68a4908ed2dc6457895b17a129fe2b68a3708ed196e16b82628a170b2415a87fe89a7336463a44bb99b22ff45dd434197ea2ff466c8b71097629fc1a0850b09a639121c2cbf50cb60e1256bc65b15ad2b9e32d8ae691532fd432d88a894eb196c53a48dd97ea23721e3ccd917fa2dc41e347ad97fa33643d6496797ea259a313cbf50c4d07065fe81c091b72ff466c88da8efb2ff466c877c88db2fd466c8bfd16e211b23e1cbfd0f852dd65fe8cd916e912d65fe8cd9096912265fe8488821b2ff4086464b99b2192a494ccd91251002e66c800b19ca33ea2efc65b0bbd186e32d861a99772fd46fd4cb799b2338a65accd919c132ce5fa8dfc92a332b44a88372995b253430586b099572534534448182f215a42404ca18c8a204c65081fb0d613286409880719421ae2654c043109131f61c086288cb319645a0495192a231f2653ca930e6e272c5a04ca5806a00b2651c08f02413286020895106d5327e0b6884c993705e42b48476993305fc426444f99b22fd45fe8dc7089d2b8632d891715c1325e0b98a85015e0942348c4bf063a1a4211cc239047e1aba64ac1891731324e53187109197232c2284c91831a19a2647ca9514722efa646c41512b60fa2645c50f03d9322608580c90605321e20881c298ff219c62f416582ca21325e0c50f06d12d8e54a88b917810a3654a883d107e17c2144c28d05120c0a57eca8d115e24fc42b4add8a0e270a511ccfd1a122d8a23fc43914450e7e6ed839f1bb911262248a8e88f711fc56e847a9393172c3ee48898a422bf23e7ce35111114ce01d86be889331b414b844903fe0eea224c29718da31fc54a84490b0a14ca3e2c1871d3914ce54a8433151a15a42ac870d13d911266368297077614cc63f8449152514ce14b8c7f18da2a4c11c8533152a15a421989ed0e3216142ac47bd9732302422c46558b5218f2224c1ab0a6631dc0bd87cf08921ef432a87c490832a444e48840990b2a2c16d80770555287e0df8a1e98ff31fc636829713d9320e468876c99030c0c01c848494e32a2c16d807714e131fe45c8a8c98fb01043584c7b868e2c6454f8517072531e605380c9042d31de54889c911ed14ce2998a9098eb2ff45c28af7177531ce674864919e227ea638c56904a10aee16d81bb057602e42d282b098d705e46354c6f886615a454b4c6d851e0a6c0be4c6b858a2be2634c41300aa2ffa62ec68518b92ffe29083470711058e0b8816296af2d5c546446b88d62ff65fe8bff018930866798d0518410a5e140829702f9302604d8c0898cf2dcc6e94a97952213fc54b4c6581320f9a631c7af0f620c025a2c43317a90a16293828516310eee54683bb168a21a25a3c5a518b111ae235810d168e30aa630c4330b4a29b262fca8d127618f262ec81908b1316e2d28a8a98b306ec62bc50709d52d5654689ed16aa1b225a0c5ef168216da62ac17b02f21aba1e0ca8b056a0f045454c53808e01741b74029808a00a41b74c518d6e1ad458b8041059207b256dc3fd12262b6a627c037007e07aa51fc683147d313619585891705312e54588131051312654587b310510ec66ed83b11bb9311e2288d1b1a612fae0bf82609457027c12e4889972e3a22157ca8b056a0aba418ca2b106111564448a8c88a32dc4228438596e224ac68583851a3e)))) (q (q (q (ReplayFast.packedGroup 6 0x24ec770889f0fa6051c741806d1a4a2cbc65d8dcf1b7a320c464864b09a6330c6628c2b045a2cfc5a78722828f026c2c2841515161a140bc84810ad2156401880a7172201245b584190592116431b8a2e82172a3c49d86850d4a2a4c6bd88ed0e721b2431c8b0481cf146c08583cb0b4a056c2cc84dd09a21c440a3803d151e307454584d90a46137c290837d07020de41cb8a8901ce1a9412d8d7b0b0a0634659425b8b0a21bc46e8a49007a1c4436a809b17a60fa4517885f0c7a3574200825b0a4d0b0e4708be284b7096c16180a890df161463285991a021bb404d82d700660fa412d8b4f02a62fac29343cb82b6166426e84d10e22051c530840509be21bc388803d058a02a40a3815b0a4e02241278537011e1d9a085c51b15261a1c74a85a515163ad454784d909a2137464e8c13127e1a1423588510d4a354c2908d2b151232bc3d5810b149233bc32285e9030a1ec40f087c70601042e3e98dc71b6632745bb80bb0016304c2358845196a33dc4958a231266257c2d28d271a6a2dcc6e98de912ce2a3c54586851dc233f47208ce918e634c46dd8dcf1976333c08586491dc21f444ad896b1856134c4648c831ae6383c7138e39105a25c44cc89a10966119c47787631d5a3a743128b971c6a380c470410b9c3216146928e251c063a0c4b789a51c1a12042b4882d1c4215644b8803113322684259846711de029c1e587631c5a3ab471a8e9d172e1892053c10b0b96029c181410b82160c7c1f44d81805e0bfa6b7c38707cd33be5458a8f0d0a312c6774d5b912a0b14376803302d62f126abc04900e934966678d249aa333a467888b11add09161628245178934de7138e389a0f330c1168cc498bf0c6c565461b9d52186a3becce90efa19246414b219276317c590886a94b7023c52d4cb3958621be1428d51180d0ece16b8225000d0a1660383b310dd0a0e142828316312dbe010808f0d392b8604d885485f3069c0d082f895af356c66141b5836a2dba4cfccc319963312498c62515ae3a742f08ead133e2b82006c011001e0032249c93109252ce659c8492926724c449945df967224ca259c5df0965120e2ef848292cf32cc4b34ccf9966384a65bccb31c2111162228cb6817702ec65b4c459a6e311265acccf19691bc616486f09957341c545486190c22a3255ccab91529237646e8a8a98eb31d454647fd8ffa2a42340c7550d01305e3498c168347069c0d1497992b625e234bc01f0d2d2b560cc8ad4911f0d4c447402d816e00b25b8cb71151d32966558a8c947f223451f4c6f98de2a4244ac0b5112926e64dc8a8c991301f464441b983723292697cb9711c238d2187c12f061d2d06043824a8bef184c2fb49d1810e224239ac9d11d4d0866548873515260c144ed83cf04322d0239aca9313961cd45a04b7586320c1a4a7c96b1c4e3602046c08d1a5d1db64a788e2898f2dd43b644c5898e13141814d23903e203c3064d039a063a92651c06d1c72348a528c13b19450d06528834092a325441b74c219a36232a45ece271179263667e8c2090df355c2e5465995261b244c686390cb11eb62c989db10de0c1212bc5930d92335419e86410ada095c18280050b9511463d684509b0b19fc3418300855b2a2c15a82ac953715a454d4d8392d238946c0c06d1c7220b453ace9515262a44741868714e935fe483886a9afb192c458498f8c2e19a24c6c98d131d35ee47d88f910f521c647888f310f521be438886510dd2ace0f98ab303e10d9e1b38cb497d32fa465a4d078cee23720a5c15502962a7a506ca0d07e11f9e6208141187d0e7e70c839f1151186e28985050bbe1f9c259861b08cd244e2098d0690c321844898c5e994b030c652414584160c0a0a1cc3f02860512468c8d10ed91d667528ea70c5a133426587589af329245484d778ebe34e446d4bc180762f0208fc2e5023d35d601a836e9acb189474e48d19a962342269cc13193a3594325800509a535ce6d98dc70fa60a3a0fdc1fb0d610bde4ec82f688a72a2c36e84529ae3373c65d42af85b60aba286ca9102f214342b884769adf192468d4d6d8a7e092a6b5ce2d1c5e0fe42008a9e991700f46454d6988d61bb46094d6786460c0a69acd351889099e6a7826719c112fe75284bf1d4d31c60bc8c708653160417f852f06512836038805f141933366668cb49acb304c64e864b09761d2c3af4d638ac6157a6b0cc07049d357e5e58ba69a0f0efc6834d5d8122100c1f44b6f82d62dba6adc723198931961df8c649977379465d449b807a126a6acc2e50849355e1d68c069aab01bc03e83ea83eb05cc0fa425b9632096a6a9ca8f082a0df4352894106e1096e12d837096db2a2c05c8b6c9aa310141b84d4f9c5a38bc670840107f2082a6a6c9191725341e04b83e691cb083c4724d039a063a9a629c56308021b2419e864515b3093456c824e9713192c679413d827a2a7a014c2df1072341c0148c531711352e32588c8814f029c1304d0785be341a56dce2d1c5e2a9c56d4d49905a192c71c8aa71709351e3f3861a9533161454c4d459b7a373a56dc91915b5324664882609a8723246414d419b9e34fe7108d3d9bca32ec70643a59bb60e946ee4aeb95d632ea542c2b5035e2a1269dc31f072e0e4269cccc3198a2e1418e8cca9a43061c7708d209a6700d40f6472787e2) (ReplayFast.packedGroup 6 0x8e45448a931116223431c83010e7221c211cce1919fa31cc6988bcf1ba6252c5798627196e38944b7806d04b6227411c425b85ea05ec1c28ee10a860f0204bc867085204d44b28a93111622341a98a890c720c0418d873904b606fc43884130a5e00cc04b81670cce16141fc8766885304d463f43c18a16092a1c2ce831d2a371c1cf8a751b9e20b46de8e3919062a9c66f8cd8863b3a0c64e8b77017632bc65c8c1308d61eac65a8cf719d233c468587a91b8e1a14005892b151224ec3e889071206329c4cf83050ebe1b443258a6f01ea35446158d27188a2ce4698877d12be2f3c6de82ad0c4e30b46678e0d129d0ab66e38dbd1b9e1f4c65d4219946e3b847418439193a2ddc05d8caf197232d467b8ce919e2342c3d48dc7001624ac46a8e2f1c060ab4544888b111a18e41808e0311aa38bc3208a371dc23a0c6748dc71276196465382190da2192455180f50c96349c6a88d351a622ce467e8bcf12be23246e9862719062bcc6de8cb71b9e25ac65d806d1c1a22f453a42ad9c3233f456a8c73092603d46938d31179e374c4a58af30c4e32dc6c1425b8a0e13a20f7caff01ce2a2c5a6838482cf16140b3415b951606ec1e08ad1055904d62b68a370ab900a60148a8e81eb0ad412d4029805203d4342893f10a103d654780e7005224fc42880c5078103b624184bc80532a3c2b5813509b600a452483530a0e191449f8429007a29843888bfd01da03d443c829103de02a442f8b0b1526136c1a985070a461484424815b0a4e2a2436b8839063a17a418b8ccb060228bc3cd4429927e15ac34280290c8a0d4c2838185194201040f084290c22224c3cc479b83c61e1a3ccca49111e217c35e456b826a113422580e714e10e16545844d089601dc1e041358052039c09a8a8f06a62d3456e8a8904ad0dc61bc8b8284af2a2c3d9881314f104d607383530a0e13a40df86f7114d00a6290802904ae152c2a9835309b60dc42838d2b0a3e145c2a18a8f08260e14163893f02690e162838d2b192e1c9c5c383030a4e0c7c1b78c65006a1b5a1b8c7990a3600a412b85231512152c5498a8f14fa1eec4378685127e06c451788ed1769096e03b882e84af3b8401484331d06136c28d8a930d0e3a5464e8b770176002c6748cf512560d4c75a8db301ce371c29087d3195e32e412b8e190ad61eac65a8cf11a161ea4499895f19fa19246398e030c4e0dc46938e4104b50dc66d98c9d16ee02ec67a8521195e32e426d856b0f5632d46788d0b0f5231145b98dd30b0a192470c87d31dc210cc74183711192232c6dd8dcf1c8222a212dcc9d16ee02ec6748cf519e2342c3d48d3516e6374c005892b1266257c31388a9070a373c5538cdf1b762e1412d43718a4232bc64e84db0ad61eac3258d070372147c28b844d0dae14bc04c855b1572159c5fa8a9f02320dc22b5c46b1ad2304c44a86d684af2a3c07383530a46146c01484db0a42380c67e8caf1512141c3e98dc71dc210cc21c8eb51b662b545b98dd31bd232dc2b587d10fa636cc64e8b770176002c6748cf5125619246848d1f1266257c701862712d6329c65c83531a563a0c15a8e4100da29d44168e391c4e383465d8dcf1b761e6c3d58cb518e6232c464864b154624fc12b456b9a4e1f443e98dc71b6632745bb80bb001633a467a892b0c9233f46848d1f1266257c0738e030c4e136c2908caf15aa2dcc6e98de9196e25ac5448ee108663a0c22684391d6a148c49f8b2f1c0632745bb8cb91c4e38342c28cbb1b9e36ec6988c73199a32d455187ab19ae35a4297856a965f38e42478a751c8220b256ac649193a2ddc05d8ce919ea33f46848d1f197234d46228d2718e60ad465a87ab0f371a24417402981ce0d4c37b850709d206fc56a852f0a361e6c56e8b4d15121e6451285231a5600cc2098585013200a46328713065a172c130818d14ca285c43d4ad5951e039c1a987990a36141c5128add0f36148c544858510df2a4c5278973127e1a142f3861912b2254c6bd817d031a348c3de479b81ce0d4c28384e9037e1bdc29783c48f33039c54581bb056a0aa226ec7990f362a82269c0570f11120608687aa8833374c1e5cde9196d096e698864b1aa108b654581af1661039e26884d901ce23620a2c40307f205120adc37d18f9051e5478a7d183e222c4398ad481cf039c2d28a8b028e1ecc67741478b4a2a2c2908a890a362a4c0738a8f127e145c34285510a7e15242cc815b045a128c53e8a790592051c42c422d8b4a2a2c0738a8f127e179c20a85170aa215242cc84d109ba056c69581350b4a2a2c290851b1526039c4b98a89151e24fc2f38685146e15242918a7d12b2254c3dc86191af623b443a818d1a462e64400875516a9051e51b86cd18fe0cf41fc8d60826b2e0c42c809b06f20c7c67683710b960b5c09a8c53153d039e07384d909be13746ad410b8dda225401940e7951e039c49d851b15261a1c74a8cfd0b4a349c5458eb51c82166426c852309a2137c0ad8c9d16ee02ec6098685175211ac6e386a5161e222c42285170a422a246578cf90f5633a465a8cf5144631cc69a8d31179e374c57981471516042a0a3ce03196e026c6938c9d16ee02ec6748cf5182611ac4228cb5144634d467e8c731a622f3c0058649125a124c6e9894b12ce3864712896f0b0a10544458a8b0d0a)) (q (ReplayFast.packedGroup 6 0x1484579805d08720714186845f08b62a5454788b9177e148446a85cb0cd9080e609881916e2132449f864d104a11ac3008e1911aa32c475a891f15b602ec65c8cf516b6288c6398d351a62124c5e78bdd1b66183c31b87e8819b0b6451a852111aa0334397830307360e642c3857d056628220e2ca95151e22e45488a370fca162c46a80fb81360b944e6869c819b148446a86fb0b960c0c028824d010a1fca02ecaf3152a148440e8a8f1172259402e8a8f15e62a5445c881d14c6148407d8bd114de23542e580cd106e2bd45d18bed042e080c2fe40cd8a422bcc54a8a8f117223545e88a6f0b96104c40e8a630df60e241ac80d117461e6c5f6860d146a0c0c39785fd09e2161c1ee81c5019a021434a405d80aa104c04d82e513de04844c2805d0b96271c5488a3514be0c0c2c3857d06b204dc03984f10d2a2c624e3ccd314bd259654a87b3115328f43d44837952222a4132469582ae1f7207dc0550a422bcc54a869511aa1ecc40e8a6301f61bec2e5835907360e645d1860d0da20b6424e46d18b9628d4181872f0112161c2be89e50fb91276547869305be0b9c16a8801059212742b888368c1b2a54547869311722a441328a37138e27143a18cd3149a297c0498527146a0b6441a85a90c191a56547869315e62a5445c881d0a421ea4510856d147a2a4457a830d17461a5424ec521111e23541f1c5cb093a0c0a1e9ca510da1033651a830d11aa1bec1c48d190e5e0c0c1cd83990afa0f8c0428a9f07a603343ee43d3813228d446a83891a32259418183d3010a02ca602ca4f0e392fd640c8bf497fb19b4126833d185d2fd633e87fe97db0b7c16c8bc48f372a545b2879a97d710542f34be3972e34fc71a4bdd9b7630b46ea8cb7129638944b3896f19452f4e0d98c348dc72a5445986e2979b2a7c60382c1049d2f1640c867710012e466aa830284e709cc58c4b87836630ca31aca8f12b61a4c3fb41cb837a18d20e2c1cb03890a2e4088b9e850f0a2c143830296b7088c6664a5b80aa0b94449437786ee296c2934b55826610aa598ceb50ec51bc604486f0941f283c3328641162d2cbe34d869904b50e3e5248ac481f7039407d838e893b022424e4af395e62c341a3852115a12ca6549858115992bce1a3852116052b761a3852116050f6e1ef83db07112b562c28558901b20343bd4ad18366315a538c81118c61ffa38dc93b0cba1c6a537c0e501f61b4a4fdccf113f634c2175c50705d50cd62818334867f2114666833f196927ce2c28c3893df039407d839493c304b4602488f84d6223a4e6c0e501f62aea449c4131a0118364e289c7151e1a4c352895512ba1834406889292cb1a344b2498f91aa1cba4b2c72f01fa1c9a4a7c9550d3d235602588bd873a1bea454c685103227cc30089da838b071417f489393d220fa447c1770cd91826028860890df10cc278484981fe172a3cdc7b310221e6a3f1c8b9151d1ea63188b510b751e6e3ff8b2910091e6640986ed8d0a1ffa374cd1b188913166208c3f02822bdc262814288332dcc20c46038c061ba435946d182820c0a1cfce211b7a0e7a32cc9db10f9192e6f489668c232a5421785810ab115ae43388d88a0313fc15a85008ab716945ee8a948aaf10cc535450b858a2f12280c17903e5135627f817916b50d261a48d74889f34e422744bd9b8e1f4c6b844b38b261e8c2f94483946e32a2233c2c513c1114654582b5055110a66dd8d40873f373c69e437d8966119a18ec5850a5e157a17ac029152210cc27f88d884733b842ab856914e9050e0a18c4082cf33f42284147943e13a2014c029151d05161fe8144821738d426a40298a4200a204bca891072263a014c0e70052025c28d810b15262bfc49d8867164229a43f181470896113426d831c828f051c0db82f4828f13bc53585090ff9042e08580970a362a4c01480e70472219c51b8b150a3e145c49d8c7518fe051c2a2841302cd08e6073809715fe08e4225844d09b60c7211cc2390a0e13ba1a1cbcf1ba5051e16286f312e628dc2c28867175a092c56c817b02f2315413688430a0227345e689db0006172c18f834306fa1c9c2a9852f037e13ba09ace3709a9042e28d8a93012e00a429180e702b62bfc0a3810b09b608e2085c8950dda1b5c0858135198231fc0c68870800f0b5c0034385880a301a0a3c93b028d0ca629788910651053622686d70a5e0532019c6d700650c76376889505fd0bd644a8033037e042a12dc9f113de0c020b3c5850136059c1fc876683df19046bf409783de00a404b8ba8847306fc0db88a6843306dc5f6409780523294014851f0a36145c0f78caf193a304c23587ab1d6a219c29180e7012e112c226843309b608e42198e8309b611342258439193a2ddc05d8caf1972304c23587ab196a33dc6748cf11a161ea428d8a930d0e3a546e383531c82002c49585230ada28dc770821904b6380c18e8e19082619242ad80f50a5e349c0278d35167233f46398d31179e374c4a58af30c4e32dc1cf8e251b9e25bc6de806d190629d469d8d491191096e6578c9d182611ac3d58e410896113421982191276219c435423998fe03d44b28c9d16ee02ec0058caf197232d467b892b19d233c468587a91a4e34d459c86491d0610e454986871b8e222c4468e410d0a2a24433833d0c7228bc1808e030e72) (ReplayFast.packedGroup 6 0x1c454780d315be14fc366833d175a0aca038c639160a26dc51488e905e622243988963083e087c038817913560f0412540718fee23a417882f3057a10541a9884317e60a6c4f1889b13ce246c17783fd101e2f6c03843c195120b2453c421f82f6087c1e048899516176c317850711122a22584ca8f0d0910062d28a8b17522a3c45c8a8c8567225410d4145918a2e6a075c401028901c6549807101d5086e41182b28303060410d4adf8b4a2c3456f4afb8a420d1c5814adf951e095c5448521068e2c0a22aca8d11721152075ca93065603aa569c75709d928d60d98a57151127962908b86939f1a5c13a827d153d18be3178a8a81a7034c54649318e7219723bfcd2302f918be517878080972a240d985210095034e00085510a7e15242d28a8b151e16642cf88b91262298c06880d306120c2c5488a37139e279435e8a87067a2b643bf89fd146a286c50b87b915962f1c2e585230006146c54984490c5d28d654788b91516179c369851b152629f45c1477f95122a2c4fe8a348c5f18bc3bf4abf8a422f1a51aca8f1172179c29086d293fb0a0c56c49e5951e24fa4eec833107617ca32ac5f30ca9273e4988a63151e22e422a49bf857e0942075ca9301d6146c1e88303008a2e524d5c521170d2636291851b0a4221b439c8a8892d3147458149318aa21d42472c2c50b960f8c0b9866c8dc32a440bc86e082b327a40ac405d80ba2a52456c8b9115a2a52471c80310522afa45dc58517050e2e57d838a90ef16945a6475188961d4241ac91f151232c465c8b5a8ef7063412e47358c8a24fc35a472d8b120fca038c32b00e11b46235891f197233344c646c3952a22e42dd46378c0e27ac3bd4609867a2cea300cbcb0f9d13e627c84ea8bb3190447286b4898f33f426345798e6a3a9208fc095023d13ce04389ee893b253431b4463952210b436f8a9688bb0e2c57f839087ab2a3445d89fc85db0b245a942e7859205e40f642d98b16026c38942218f662b6210aca95149e30a2025c2210096085216aca8b056e2c8a13bce9712622a4a0acc93d11c5055e2838ad2826f2d9c64d40ef943e141c2794051868e0142066c0cd152101762c1855880a31cb4028805d08720714547405d8e5a2a54028881d12ca22e454740518e5a2a542bc805d0a422a3c45c805100aa055c17282771612224c40c893f17d603bc4c2839d0b96026c0908a35131e149c1e9857d0b0e04dc03986b9163205643ee42778a422c0a0e5c177095e11e20dec41307a1055e062805100aa3562058ca95146e2792028c72d152a2a3c45c85790a4202c40de8749039609dc21c81570ff216742d189dd082601420abc2770e5a15e42168a930c9233a44948cfd125a3a54058874919623ad429081cb037a2ccc5478693152a22e47208edf00ba349c16a87bb12d236cc6e388d50fa6177c4af81570a422354584871108ae0e641cb86d105c9055e609860116e2104c23587591c32093448f85cb017632e467a8b5b144631cc69a8d3116e636ec61684bd12ce3494742846308ba334c128898f02ae0b9c02842d5951e1a4c39680b104ee10e454a88b91666273c4ee85210826263a13bc0b10af206f42fe40b1951e1a4c3968a95117215e429082d5087210b4584827701620b5421c872d151e1a4c54a88b90a4224ec3fb84a3082a26fc4ee898e81630b542bc8b0900ba1c4422b80b084ef132449f85e708262fb412688d50b9609dc0e48a35131e0c0c2c587e50ada13ac14a82a5049e0cf404285d90c121fca13bc8d5152a22e4209824d0b9625744aa8bed10321a4c41a8695178a1b0c4c782170d72162c0c685f90fca176c5198a2d04ee26ac55082ed10ed0b562908b0281630e741cc839701620b6436840b1893a1b42028c521049a23544c785cb15be0b5452f89ff01320c0c3f9805117fe0e3410a83d5163202c42b78596931f28d4126898e95e719746214add8c7230ba540c88f07c527be0bc8baa93cb26dc2dd49c7952a16d460248ad8e1a22e456a415982b222b24b4c7b90fd120de0b8866c8f3724ec32e88828edb35cc46f472d8af210cc0d985fc81df03bc4c246ed871a03be07783888d2b2064376460d881e18a22bcca910af22a5451b85210c1a10e454788b90fca104c2c588d5049a172c52f809a8c6b2a444328c768c1b2a442bc8a950a422a3c45c841311aa093440e85cb138e026a2dcc5db0b7515e62bc8b0d15b909361cb824c8af3148456844618c4e25a222fc9e90ed9116e31c8b1688af13dc1cd8710866b166419a441b95221c844bb86ae874f15e41d343dd882a04121d3c26f04c50e9632e885085070e5c1ce828286b3172c1d38c06843706cc10e821a85672c1c17f42ad915e18d2141c2870505093618f8392821332ec15683a502120a246414203915e29044828c7e81f715fc20d81c2819b292407d405d868e2bcc290805d0872033402a841313de2a3c0e282031522116c22f809b05ca048446a8a3515020c0a101ca8f152a22e451b87e50b16026c17288d50d39071654a87b30b7103ee54889eb0e59033602e843915e62a542908a8f11722efc0e280fb08b6117c18680cc81f72a3c54a88b9152228dc3f2858b11aa03ea0e2ccfd0c922bcc54a8a8f00ba10e445c8bbf19d224a449686931c823b7c2908d27038a10b422b84611d2a3a947428e030406))) (q (q (ReplayFast.packedGroup 6 0x2a2430a87930b1d18ae45587a30c55286619e8b5708e927f60d9850a93e70b6c68044fb89f609ea058ca95117e02c23f8c4170fe127a6291886c93cf0bfc3f98c9e8f83141c01e87c093c72a4c2c1842f1431270e5898302936f298c0f7496395160adc2e145ff8e9e17fa4abc0c50ff6170a382c72f18761c122eac5d50a4613b216aca8b05aa2bb45b649518656104c1f94921952a10cc2d28bd492371bfc2bc46b9856a0ac20fec6b912fe07f241fc94d1486279c40f883e8ad7298c2b5490b95260cac490480b8042006439947998656202a377c8b91519072e5488c2715ea072a368cbe714c60daa35dc60710321aea351c44d089603e42198a91146e2a3c45c85530dde1b4435146ef889a112c10d46d1867a27d232ac0770f3111162228cc301762ddc64e8aef1989031e06280c687a71954546423984722a521bdc6ef07a50dde1bd8376896b12d436843399526060c56180c906711e6e3cd8a8e91d32fd4545471b8e362a3a471c9f315290b6652782d885db204c17642e790320b9a13dc97504f5226e28e8bd28397072c5484457868e115a156c2ad151d222656a8a9490ff2f1454547998f322a2a175c34705d507be0f78a8c868327e41a042f983520be243dcc7f151916ee54a883d169616ea272c4e5151521d65138a94838f1d4c0e34751877a1d42101c2031519058e21b816288bf20ac22f485d86a22c1a1adc35b1c590cfe19f8be890972f2454a4843803a00645c248358046007c5c2480b8b120fa23ecc03d1375182e35a82c90c151ea65908a8c8a6711f429981f28eff202c5454045872601141c446eb89ce2ba427846cb89fa2d9234aca630d962a322a4c9e914621522315c9f710fd1746531808a8633247c41a8319197232bc2908ad08b7b20640fd45b994e22a2a2dbca310dd51176024845c8b2316e454a45518f522a522a4c82b107d08fe11f8ce4894b242c4ab862a89432a4c2528ae309410d6e1ad8e2e8a7f1ecc51c883c8a672dac55844e98c0e20ac3594251980e0942272c459166e0dfa109cae504250c8e50f8322883f1ecc379438b8a4a01541c58bfa87cf28dc36143b789fa10cc4e143af91722a321b0c413024109de76f82770c4a1b8c5608ae68693005c008852f0b0a0f9a191c50909d10c66666879717d10bbe0dd875715150af61ce8bc084f721745d841e7939a0e5c38841d78b960c0c33680a11585071e3dc859082332a44181830d0b7903de71b8b9681a72a2c54786930fee1b6c52a408d8136297a041cabb071a0124027830306320bfa038ca8b151e1a1441286950f761f2a035cc010e290186546806115be01ac6378b0d152213fc46c80ff14c614fc2d285990b3e01c4030806b161a2a4427f88d914c6169419e8a8f11722a2c342893f0f7e1af45088a7913562a22038cad913de172c0388a8f127e22e454586850d4a10543df8ad909be172c02489fd071901c65458a8f0d0a24fc45c8083142217645478a8b0d0a1efc0388019000613fc5088a1b142e13b402585230a362a4c22482f70b6d020e5458a8f0d0a01c64018a7905be09ea030cadf00d631bc5868a9109fe236407f81790a7e169454582c914121f641818083151e169454580d315be01ac54884ff02f20b246b68c6f161a236407f853f14121f641818a8d11720cf45318a1f09ca06cc26f806100c62a24342893f0d7a1a94508841514ae0bbc038408396d62062038c2df005501ae1a381d7151e01c42838adf0a7e16642cf8b0d010601ac56c8a8d11720a0c1b784ed01ce079c0f4824a80d7020c0eb85a515162a3c34280710a0e2b7c29f85490b32167c586833d151a22e451b893f10ae1a9414887c71a5601ac2d28a8b151e1a14546893f11721a9420a833d010601c428380d30aa215240118021072e03dc388834912a2261417f88191512018c014808c80d701ac1918173198e041c141866d02323142035c303011201ac03981c7103200a427641c795162e3c35888e3038e176a08cc1fb0ba1041e388895081072a3c04182851519020e56f853f0b32167c56c81db0a7e2b7c56c85a515162a3c34280d30aa215242cc859f023200ec01a836104da09a413785cb01ee039407e82ff151a2214041893f139a107428b845d020e2d72142c8b9146e24fc58841db84d60a1208cc0710a0e2a3454788b914c60db44a08a370b4a2a2c2f38a870c7a14fc56f8ad901a615442a485990b3e09b407b809b04d609b420a81db04d609b4001801d00921c541c6845d1526145c196897313b6301c43a811883b70c0c38989cd01ca239c47485230a36117443d804f0ef60bfc088808283af16945458a8f0d0a01c42838adf01a6154429f85490b32167c5868a1f09ca06cc26f8a890c660254299808d00c62b6413682bd03b6075c6b642bd850a0dbc1b68941151a22e42f389cd082a0c0c024838c850b09b414283af076e0c0a046c09513a22a3c046884b151a0cf445c8a37127e215c58885e71a562fac20f8a9312e62a4c15e8d2b0d0a149c696895111d2239c4ac877e8a6705cc135825105922c9a20fcc0108030c0c293832115750f0645c8bd085e3141c00c801b0a650bbe5458ad30f01087e1d08c0680bf017c22e4071951e100444685a51516222c2ed8b4306a62b7c2a8853f0a922c3454686cd117228dc433833d150e18f458487f7057a) (ReplayFast.packedGroup 6 0x304a1e7c31f0f82093420284070a3e31ea1bdc57d18f50dae5c28d39165631ac2018a91151a219439d4319951e233c3dd868b0daa1a920faca8b0bb618ba074c41300aa0a842358c13063e087404d812b01d207d42c642a7864a0a9a16cc33f08d6304c40c82d4854311ac6098baa81230a9419f8b77054203846578cb901223332078ca1f09d502466628cc304660d1c1a4846b1826217404888950dae287c5d840918a3e11ac6098d07012211ac609844d0565024616c85a50b32024426f84d115162e14409831f056626ec0788bad0ac614dc29e8a9f07ea221216cc46b18261bdc1594091812211ac60986a10b4a16642cf8a8b169e204c01882b301120fac29b8bac854f0d3c1c442a5951e06b415242a19032316c15042a5951e256c19f846b18261a8435686a485430cfc2358c1316ee206454580b9054e0a765448caf0f2e2db2149ca231a690a365d78a8e850b1a1467541ad915e2a32087c717161a1562070c83d161a2bea06cc2b5105d02fe219856a817b0d4c264409f946e2bbc5484025854a0094605406f99ba2322012c025152a112c226807680cf024c0378262804b2a3c5468439004a231c54883e70896113403b4025818a07cc14e8293118e0a845888415004a2a4c1e880bd0f661fbc5488347017e141c05580d9035a043c5098a070b1622fc2ed831308722a3449f80671522000c6958b6b14c605ec2ec865880cf1cbc18f828500ce038417f809f18110a16549841505b106b621c8a910a96154c2a18a1d14222a3449f802914c60a145cd85d904961e3c382410f918e2a440128a930e862a3206cc415093600f43ec86dd064a038406c836f06d62834611858b0a962a34493868e817f02f467e86890f6622fc2ed83d10a460d1c3e98025054a148418c8c73017236cc67e8689123e02ec00587b30c9224b46748cf51a12347c4998c4516e6252c3fc8a930fea0f9454488c715223ad421c83130fde3a540f98e191622304c2fc8dc71ba637a44b380bf12ba185c0d6878712461e542a485ed0bea191c2db8448817f192467e843915221a1c7418c2b0182390436b8edf1a4a2ab446588c919ba1d7c5908a8c817b231c54880c5017a1ee422340bd87a2231c5488a8f08721484544810f0e9227ac0128a9316220a4c062828d118e2a445478439017e02f436b83e715190a362e789451032181c2b9833d0a92153c4bf883b10660f3c06180c105a2199455786d70c6e05ec39484c1060a18ac146410f918e2a445478439021e02fc05e86d706f60f9c546437b818a1eec3dc87e91519043e54783d1099e0a8414e829301562bfc45f8b11082a03144a2810f013614c43f787f90bb628fc2fd80570d662f0c69d837a8a632a3c4638a910872030c06086d707ce2a32087ca8f118e2a440128a930186030436b810f0b161d0c546410f821e2c4429880e112f122fe5468001118e2a4451b88bf0a6210e42c5854b10e91e3e001817b0cb114c614e809b145601da273c34711a91246407881f1541111e5468a8f0fd218e436643d1854a0d1c62c4017802e004454a84470a61009601282a1054a0d1c28d84e6804b0f440f9832b16221054248806700490f461a3851b07a20a8415284e6895b1e3c028858e86432a4c19084ad0941252e4a58dc71ba50d26209809b064a0d223d5c46b0f552efe3428c4a9773141c2764bb18a0e13b25d5c12d012204aa1b2ca8903160d925d1c18f00512e7619689129737039407e83f0970f2bdc3f38d670ebd2db665c8ccc88b724fc33f845a869704346158678860f0d2c1834b5b973a2a2a1f0ca390b122a4c4b983e094bf297c6484b57867a1b32385ca4f116628a22fac70b0be90b4e16982dd153d2d4e5f88a909697148c62c4b498eae30d25a1c1bf18692cde54688af0c79110e6848d1e87db33746a1406f80de01f41f643d183e62a4c588841506561624033802588861104411802507a12c8e1a3839096232c4454a8b23089a112c03b4b33998633143d087a715412c8e1528c0a964328dc31a4b11818a1c945464b0b927a24dc2f14a85951e2a344a088b90d4902ae0558c3b042d218e1a38b46907b14841a38ad08e4b2a3c45c8bae87830f04547441188222a7a1e7ca9112e6218c1e7884102f613021f0c58b0b0a20f20f9c3e1054a302a057c88d035902ae05580af03e515fe6538a8889ef147c27b44fb8602197427d45038046007c0b9821d150913de2bf81c287c32c4454982a505420a74195858916160d1c64384eb09ee140c392880b0a4e0e4c1f0840b180e14b2589ca950f720852588c8c71522030c06086d70dc62a32427c84f16922142538ca8f128a29c256ac439152a08544628ad4961305e45b54b0782ee303a577c1791915231e4638435086e01da463c347118d2ba62b685690aa1231e15082a5148d00ee01d88c695cf15a45dc416982d23262572c5230dd52b8e4ed897310f92b7e10a8a9295ab274c5494ac19516234c3c04a2191722882328c43912e61942370ca9106161b82558c5070fe605e469945159526145425484a094e319744274a5782e215a45044a5590720b7c21245298a520bfc2978a318616343a0adca8b0b4a056a513c02100460d1c29383210a362aea437c4fd10dd22ae54a8973191d1e8e2b68569151a22e42a845ff832a19742ff461395121e4c30987888c2b)) (q (ReplayFast.packedGroup 6 0x26b421c81bf036e14bc54a81bf036e1f6c45781b30b060cfc3f8841504260bbc2cf8583144e1fec0478099092e1c5450f8ac3064e032210fc21f06b109d620a89b3135a1b4c1c480570cd20b7c296825d092e09d413e8b188193032460847fb8b061fec55d838d0932015c67d825c8ff7160c1cd83990ecd1fc647f841315c11f6e2978c4c8e1f208c38782fe8f1f0b5c13a808f04c5105e545875511b9070e20b81c28eeb09c43a241478a0e051a23cc47d15ea11e23b8ccfd0c921d3e68286e88317062c549474d91722a542b488ac821b04346668cb515e212022e2c211197232d414e8c9d090114fe26b8b89193a1e5c2e2429392520a4a1a5c5310a7e24ac511834a8a6f14dc54a41c184220702382cdeb196d1b966f58cce8d8b37ac4b346bb9bd2333a355cbcf129517fe5e78dd48bbf2dcc4a545c996e637522b9cd1d1a6111162228cf48a93111467b400b888a002a05dc0bb19e914fe05d8cf68a6302ec00544bb897622c2294c4bb1191135e25d8cf288d711ac42244d588d6247a086c10d1089130e0ca8a18896b16fc2944167896a059a22ac6ab1515110e04d877087cf06dc2984247848e2a2a1b3c87317390d761f38a94869b14fc54a4345868a28c2171c2e30fe1097e52284d682df2d1454a40b1833a02c20b0c1970bfd057e5108a94811b162c046415d82c205bc0af815d04bd07464188a94805f030c1a681d1005d043e54a8585077e043a19fc10f152909ee008854884f3213c54740d381a60d7454a82ba8403222c461827a81a7034c3428a8e81a7349c05c8db301a609e4615810d123e02ec10042799a4e080405d844516ee32c42218c9c84031b9419f40d388aa204c1b3881301a6080426a87af04f21ebc36d8a7084f311643a78a0504f2130c54644d58402204c3ff88030e9a1b6c53840d381a61ec43d78b0486cf0d9c65588290ea61d543d88a8f160a063c54644559856043448f8be914b60a72100c8130f62080440186c50d76251454744438e9232aa149c92b05250cfe59c833f1a690d7616a80b91b662f7c5478ba9113211521a5cd3516710a4e1498b38867f33dc511433799fa19244964211821a247a05cc21101722a3a108cd270bbe1c1405d844516ee247c6588c9d021a30ac32641c999fa192422140b985aa02e45bb80bb19fa1c1432489331a3e342467a8cf719d20cfc15d8813021a30ac54a87b304222a543d9810d18560d2c16d829d14ba0722108c367007a20e42b9835d08421354549875504222a420c5c18b066d08462e488aa839300941a381c904210d7628381bb068e2a5428d84ed06ba274a150c30d0e2102e61a38c9d0172247c05d800b0eea3274150805115191dd614e8cf71256288c499470599fa002c324892c8dcb002c67b892a854302e448f80bb001634a42ef864919fa24b205cc1bb0dca06ec54782bb152a043405c8c2b193a0a8460b8ce919fa1924494892d1266347c6848cf5088a32bc0288a8c85432a2417082119512015420982a104211bce2c681028dcb02e416d888686432a4c2168320844f15b42b48874844b353c11282271ad51ade45c8a8e8d571d4c3c145778aee358a350ca8f128a1a1442740f18a0e03c234ac75714d510f621e8ba48b532a3c2d485af0ce51a46064866c8d17287c4f346898d0a2a3a340c0551ab1199618f80fd07d1196607f847680870c0c2c680430c51191e0bd833d0fb62e7a317c06112c918460288a8c8bf7008400c82b70b9602243ee452581720b6c4f0436581720c3a109ca890a4a062c1b282e500aa084a2fac7fb094517b6303897e8bb3330c66288430d221e942e2c223151116de54a8569085e01722afc10f00c210fc2af41378b4a04da167c407059e0ae21b2ca8900aa14941b245738ea620222b5c63b05b11566545864d00a22a222a5ca950ad218422a4ca91002a0c2c68645378ca20f9a298c44d198113e616286f2899f1fcc53544c1965a2ca20c2c6850309071654a81c516a22d8a24bc499092e060c2938aba893707e40f1858e889738b44888e2e84733ad454a8ee10b6229d42198238888f0d1c31f40bf89fe02fa215cdc70fa6257a1f5c4ff02f2092c19e8c5087a308cc5a743cf8ad222221d1c51709f10e862c186e486f7274436b42d9951a0b6417a41c385d2070a18cc1730cd902460488c9d10320c6414e891f08d60b5460943198592024464e8775104e2064547831886d70e8c10f433393ca2a4218cca8b035e0aa41a3831902b62a5218cc3190826015454585a30b3a14844c282a70cf22a2c123807702d60ccc49f8a8c86670ccc19e828304a50cce35b86c70e4a2a3218cca8b05c206bc05c896285b3298c35e42a5951a1cec42b8a630905091e0d785c4825b223434040e986161a5454840af825a3052048c2d906ce0a9419f809116ee02bc209846b18260b2402a81b30a420a9c63482e501d2141c3ec80f8815f32bc65c8ccd07a2330c6628233048e341c54a8a8f08d6304c35586a10d5a1a9c409881f063202bc6628cc30f4e341c2098a95151e233432b86a50f7e25744aa8aa106660f3c1b540af87d602bc209846b182606ec64d85a30b3a177454f8b7f07420fd4202842a815f07d468384130eaa02bc1a3850701360dac18f87c1049a2ecc1f48405080e147c1bd43eb88d6304c35386ad10260daa1e8c46b05aa) (ReplayFast.packedGroup 6 0x104142434d952a25cc1a645059a8e3ad4282438b8656104c1c5457b9a52009469340fd81ca03f415045758b161a3439742bd9a560bb415e455f80322dba1e7c3cf1529016e01f805b0c5111ae54886df08d514560cb81990c7d14366578a89024a1f0c3ad44f599fa192446844e18da62a2a26cc35b1d11133e2b48a8089871bfc3b087070af112b641c8c2a884b1f4c1e544218c9227ea1f7c9f70f150f4668283958c92311a1b2c439085a2b7a1accdbd1b8e2bac6e78e0d0dca389c4b7848f1c7238ec1a8c7d11c323882009ca8b0d262372007c013001e06dc267432185be098a021c0b700850c4e6618cc51a0e0f445c242ef8a360d62176c35312822142171c5210dd50ade0128622855736ec2e440c980ae0322150c3e916020fba14bc4ff11b107c605180a103e10a562ba85630abd0a462948d4b15ee2b5a10bca8b0b862bb415541f78b0e0b8a0e6c1cd05de2a220e3c4ff16d5062e70c89b882ab02f4362414b82ea0a7464e413d82360e22095c09b12a1049665785c481971c1405ecdc71b9d01ee15a8b0880a7032c01285a30b3a0a7c1a38053073a104c04d80490bba30f437d812b0a2e04f2039c09b0055014e1a380cb0b4a2a342ad802712ca2a54547841300f6032c546855b00a6104c2d28a95004e2a3c4b2834709fa1a1439284c9127e0a7c14a8aed0b3a168c01287ef0fea1fe4034814b151a24fc1a3802700a22a240398057084a34ec36080bd139101ce256858f0f2601cc19e86410249052e280817903da0104675897f067a1f744e4836b000a0c7c69d8abf00ae2a24665858e80f715443d185a5152a01ec45284d9049a172a092cc19139101ce3ca87910f762a3449f86b519d60b442fc85db0b6a0964039873b041e2aba05ec33d162d014e0138a8f0196169454a8a8d0ab62594029834709fa1a1414f829515da009409c85fb15de04942e58303139201442b687a3067a021c54487f50ff2085c0c6817f0296109c49b893d02aa015c212800d0c2e02f417f415589fa0d1c2ea8a03087219f20a5c8510f8e176c18981e30fe6175205ec0010bb5014e02980270196169454a8a8d0ab62594547893b0bea1e8c14a8aed09fe05e44f780bd00962dac4b08037029620e43a481f70d26220c21082310fee1dbc2c781c70d9e130c32e40bd81961694546855b004e259454a8a8f127617d43d188a500a613cc2a8829f0b3a168c01285cb063e0dac03d84d909c21fcc5e3869302a901ee0bc84ff00f5014e01380cb0b4a2a54546855b12ca2a3c49d85f50f46154414a8aed0b3a168c34280bd00a60cf40bc824a80a7173c0c5850105ce13fc0bc88a500a6172c18f836b172a136403dc07b14fd062e6178cad158d055602784248297104c1b24139872e0a82092c5fb056e223c1f18527054103d6202820a81b306ec15a82b0819700940dd80d8818f06ec07a40b396320dba049c0930afa09f4131407b8ada28dc4528849152d01e61cb830d06dd01ce546829100e628cc2f8407398da0a5c435402795260cac21681f9004e1b7c28d841300920d1c1ce8394804f2a4c2c4818b1512146c190832b0032024c547802700e62a2c41c869300f61bbc1a38b491002237416489c900f21d9464686a480f7009c547807315161a4c0498a930b12062c544842d0a36242c54a807b06a60d442978b61020a2a3203dca9515162d2403d88dd006216da03dc5890b9901ce5498069885a146c1a386ca804f0d1c549851b004e0ba400c83210e65009e549858903162a3c0498a890a360cac216857b0a2a1fc4013807907ee01f427a84f116ca052c5458b4915161a1417640278fe2104c5478093152616240c58a890a360cac216857b12162b3428a879907e613f42788b6509da2a2c5a48b2b0d0a01cc5478a8b0d0a1c64034802705fe031c29780d701962a5454685ad127e06c42d388ed11f6120c286863d131621d2039c0b300e601ec09c8a9f02aa0bb2059ca8f15161a1438c8413012604940938255009e02cc297833d151a2a543b281b111da0a92176c2ed164d1fc654985890f1d1f6e53187a88eb72e2456784d688d30e642058392833b066c0ce87bb11d1076e0ed84688e1f0b7c16d845888d72a44216847a85cf13fc173421d951a063c3644047843a011c1814333887225cc1994047808e22020bac46b199a32d457887aa823305d408c46d38d12312233ec4fd0bf6089c447852705423202334cc83170a352a250cd7d0c92311a1adcb9706b638d224cc22319990ea64aa8939126909d61118d4a840b269c4d4878a83f32a4c28d84a081930154334409d92e62a54223851b019202744b98a9512ee25d421c820513e20c4c2c183a90b4a2a2c5478acb0b3e166454683470b06146c54789b3135a10e445781b115f62c7c0fc81e30cd209d416f849904b90ea63ed8413065606243cc8347008a30446448ac287432a3c32e86a0840f16041958912840b25cc54a80c9013a0c5c2d2820512ea25dc5478a8b159619f41bf82df07420ea410386d28967241426e84b28da723f41468a8c8753146c1d4467d868e25cc54a85a51516146c21c8632812f2a243aa80968c7f19f440c875a819303245474497804a0ac21d4c34906b30cac209870e819325cc54a8347019218fa10fc21f0752172a064c973151a0d1c28d843917722a544d889b3135e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ec25e8e0d1a6e1f4c3248e9515261e2c7528ea713ae27643af844e81972a24693888515222a4c27f8a8f068e0fb41d4847f130224146158e191c0633a4609814b19e2135405d8a230ee214c42498a8919fa34146578c9d0f560e5435586270a5236f4065871f0bfe3ad435a43a99c32380c6748c13029633c426a80bb14461dc42988493151233f46828caf193a1eac69383950d56189c5468eb5151e24fc1f688b9110a23fc6e385cd0e3e2a4c3c886851d2a3a14254848f07521d4c3f485e709461b5437e43a9951a22e454488391a4e380c674878109620ea43dd87b91c4219745798e0d09221b6433e858f09ea1e9c66143a9951220e434288b90f0212c43dd87b9101e207c32e8af307521b644ae85790b1e1d94225810a920b04b42ed878091ff38647018ce91826052c67884d50176288c3b8853109262a2467e8d05195e32743d58d27072a1aac3138c2b0a5236f4065871f0bfe3ad435a48cb90861f9c46d46b59c062a3472084bd0d690fb65448caf182632743d58eb519d2052c67884d50176288c3b88d2719fa34141ca8e030a62124c35586271b661f4c2f28dbb0b9217fc72083ec910b2a2c16d84648f2328b452543ed99fa386474a8a931c062a347428a9119d21ad465d877909ea19a44218aa30f210da64ec89d71ae61d7c1f64119952210bc2b48179056a0462148ccaf1512304c64e87ab05210bb6176836890071f4c65d42bd951a24fc6818b93136e0af2227c96b1d2a2a4c64e8e85152232bc5448779197638344428d371d4a3a9c40189d70996113c470449591962a8c27a44918d0a25741d48490891b123424a847c919733a43ac8843119519a66748aa719be18fc33448fd8fa6192a401ce8515223a545498803151923be6d98aad1b761ad208cca0902311ad674a8a931c323a1435a8a9091d3339c18242919a962b3c14848dd8c921ba23c8c7590f211c0e61584a10bf6310461f8af70e062b5a30dce191c42186a26cc6e31d2e1f445d382771aca3a0c4ce84d9104d23663a484ba895333a454187091c5a38bc5538e2112322b5c2548e0c8d6b1b2c7068e21100512ae33e8e0c895313d433e42bf8c5a05342bc8641128e1ad2128c4a909560afc12848b191c21cbc41688b10fa225ac5d388d8916338642f288df00da03dc74488b091b301b413b461b8e5e20b43f88c250c35200e036882d0f8a26743c587051d4a3a9c07684cd13b21bfc5e5880291a338b47178aa71a990abe1578a8a901320b4742896b174e123c404429198260a446a545298c9233f46748c1309ea320c148c74b0a520a440d4875e919b352c56785289197352c3248c8291931f0c27a48c3803e12fa45fca8b0376114245acead0d0e1362458c74f0f2718943c945fb872a17ec5678198915b061c4ce86871d2d0ee62f083b89157200c37f48099d0a2a44744874f07861d8c37f880906f9052e26a814a9133152451147619d360df47578760910f1bfc1be48278e0a221a237c47308dd186e3e28ead0ec625ac5d3806d1d12189474d861a8f0b38345498a910bc23a1474b88451c321f444b58d37104d0cc66b583310f09213e6d985c9109d0e661cc840506e911be237871089b33a5c75784d91d351cee742873b1521209e036882d1d0a2a445498e970bc2209a08cca910a1e0462427caad109d1e564b58d37091e1e523c9c7050f25221e3b0837c910b25ac69b878a8e771cec1e187630b0e20241be488184462db2439c58706f9213e70688458e3e3884036872f1089212671087d31a79070611181c0908b26644168d20906338343f84827830e348240ecead06fa1d8c2c348098a2626740c385e11d29200e5d387631d120f0a3fdce890e751fc638f8e2100da1c243cac999105a1c143e2879386fa3ab43b0479195061e2e036882d0ecb26643e287051d5a03b43b0c7630dfd12e671a84b88eb7247475546258c4a266a3a7c6251d3d061e0c3899a8e77061c74f472f9c4e38ea38fce2512d91c267128e3a8e0f24a449645318a6224aa005c00b12551c1676f89a08e033b7c48b46ff9dbe23ba377cee11341188e77089168b0f3b8447744d7867a11d2259c90109650dae3118a8c852f0a5c548436588660d9210fc36b043d12ee62e8a8a833b067454541c38b0e070a21ec43d152111e623c8a908333135c25d40b1833202c20b0c69b02c1135e0ba84d68383070466646e58c4e25aa36fc0950a5916e634980c513c1130e56585b8830b24fc0c2414d92361c04261402f805e0532369ca8d1172329219bc00b066d1b3e2068b548c532a3c36786df0dca2a4c3698a910dde18a2372c6cf152a1b7e549843f10391b4e01386cf81c22a543d981c5151909ce13985268d9738643654105882a0412365c9a5017a38922f2ce1912da389470185c8817b02f4372444b8e3e112c2f246c198821c2461f468d93b213345e545e589ba179233ecdbd09790a3e3e9828e8c7f344c1388d108763008c01083b08c77006400d83b08c532a543d988ab13a620720c5c18b172d097e4a1825e8b4f0d1c2d346238c7622d459d45fb9afa0e5224cccb9093117c63d98a9487a333f41e8418183020c0a2eaccbb0dc917361a184248b9336ec06543d197120f422e2cb891af9170e41682388b5b33c43a745a78a422b42065c5ff019510663e984188afb10cc55a4285807a) (ReplayFast.packedGroup 6 0x3a94753899d099a27643828bcb11560df205eca911512020c5458179151e25143428657152602f4096883903ea176c3108a351476233c3d182e70bce01040cb824a817b00ac0308caf18262a24041810b193a1eac7208e951526192426a8ce90176052c5118d271a6a0a4c7428a9119e230ac38186ab032a386475a8dc7068623f467e85291b7a2bac05e86cb0e3e123c41687c5133a1c141be86ff0ec63ab41e18ea51d4e3a244eb89d9099635dc0c54197867a190c26b41959512020c015810b00c2390474a8a931a4e3ad413b410b95162a3c342864d0e92209425d819d1076042a0a6c7d30795030e02785c6818302f40604083810601a454840c193461fc2041c02b0106169454a40839d6a00ac5468e41151e2bb4030894d1c062a446748c13029633c426a80bb144614c46578a89010632740bc84ff056a1eac0e381ed008203041e08b710cf2371c59f864900a633f43b88d291a0a124c62386ab0b9a0d0c313819709ea2b5c01086c713920cf430540c1810600ac5768a91056a05e40e38501193a39042ce85a300c2380c6748c131856192467e8291044a014c694814b19e233f46828c2109aa02ec51187711b8e173429884930d56189c74a8a931d0a2a446578a891906073c5758aa31c1a1d643ca408380562a342ad8195151e2bb4030894d15262a443038083078219e44aa86db0db21b1c15a83eb0d6613a422d856d0eba280c2da87e481072a243cb802b1c822a342ad859d15da168c0308e03152233a4609814b19e2135405d8a230a6232bc615864919fa1dc4682849309fe34540cd8a911a2a0b6c3248195151a25347018a9319d2371c2158627010608842bd8c470b9a2a4427f82db0442030406187f30fa239045478e9515263a145488c13018a277c49787cb0cd6256418e845b0a2e20ac0a6814303be1e520cdc0531a520abc62380c10186277c35587f31b8e189c33585cd0686145c0cb81431191020e52782b509fe05e416d8a8f151a066c18d8983138e212c58989570ada0abc20987bf0fee2c1c452824b14120304061821f067a1fcc04182a511ce2632110ca8f0ba60abc18e83a083bf1f0c70684f515d5073e6e387ab19fa3a1454884f515d638343ca8d371d4a1cfc40484c50751065e70c8e03151a3a545498e85152236f45758e0d0d961fc47108ea51d4e1a344044195951e065c0ca86830f9505163cb8d7d184233f46a540c78d06031a085ca8f103229c43f485cf0a9e25142f683a105a210c439885ab0c9d032e024814106c100ae015816f152100ae548842300562a345b8810a805700ac1a38a91019610cc2b481cf148d032e01580cb15122a2c40c8689028a286c41441459512032c5458819151e042c0158689151a0d1c3a4893f10020b7c5488a930d12293c04d85850c321dec4f4886e818f19fc2da40639b760af2015c02b018e2a42015c02b068e2a4427e8a8901962a4c0858a8d11662a2c54786850e9206744128819100220cc2958a4f10ea28cc27585170a3e3ad41138e031826135467480bb0296349c1498a231a6a10ac3138dc70c9233c467e8d05188e173441d8a7918561f443cb8caf02f2018c0bc8685127e1d2400185bd067a235c110824b0b9607a403c8b3d0289018e15f80631c1a2ab457586070b822ff427a833d04de1f0c12582c70285018e74a8e851c821e52015c0cb15162a34547893f15262a243a4819d00c616d428a833d152213f41a3843909e2145c28f810b1166206453c8a0b05f23ad47018c1309aa33a405d814b1a4e0a4c5118d350d0a10ac3138dc70c9233c467e8d05188e173440082df17d630ac3e88e950f2e3a14657817903ba00ac129856f0ae209b40a18b930f8613d45758e0d1c821e52031ca8b151a2a240658749151e042c45986851032200416f893f17d62a4c5278a91044e00ae54884fd068e05e437081df03ba287c1258b071412025419e80630056173c03c8302863b19fc56e42bd9b8e373c401410b82162a440298884839f2a4421981bf039e0c72085c0cb1516349c5468a8f15121d2475a8e031826135467480bb0296288c69a829319e233f46828649188e1aac31388b91522003c72080711b66371c2f2834311de15a42198557037e0c72065ca91019610b428d8a8d110a2f7c547893f0d0a1efc37540cb9522003c06380cb0ad210cc2ab81bf0639032e4428a9315222a2415e843913021a540858a8f0196241461540cb9a4e032c75a8e951526390413b40c7801e29b421a80c6821722140658a8d1166349c75a810b16e230aa15eca8d0196221415e8a93149e1c743dd87b9074109de7428e0319d2304c0a58cf109aa02ec51187710a62124c5448cfd1a0a32bc64e87ab072a1aac3138a8d0fa2371c2e6896b00da1924548852915d6383469b8795105a3a9475382770996275c4ec8ba71a721d7c1d4c8db11c10af66938a8d019622144598eb502162dc4615410b9c0633a4609814b19e2135405d8a230ee214c42498a8919fa34146578c9d0f560e543558627151a1f446d985c912d636ec3e986491d2a2a4c54884ff1d0a14a425e8e0d1a6e123c1d48e430d0a371c6b988e102161d9413b8ea51d4e0af425c84cb13ae2bdc69c846c87533a146748c13029633c426a80bb14461dc42988493151233f46828caf193a1eac1ca86ab0c4e36cc2e4896b0a52)) (q (ReplayFast.packedGroup 6 0x19e4441803106a6149c195851b178d04665478a8d127e2a440bc842f0a1e127c38c858302322a2c3428031051a214420a835300d50466548850f0ad210bc0bc847d04f616842cd8119036a09440248077027e1832061c5bf0185020e6578c13151200ac0318a95029a055430e8c9d0f56020c5488179151619dc3e98db309aa33a409a80bb0296288c4998d271a6a177c6e38c670c9615a46788b0d067639045468e03061a2dc475a8145094222240188b8482ab2a340a68d2719d2304c0a58cf119fa34143248c4700c6020c3e98db309aa04d405d8a23126634d42ef8dc718ce192c7208e030316020c0a68d2719d2304c0a58cf119fa34143248c47155a018c7018e0d151a39043e984d50176288c69a8db31b8e319c35d8c2b026a24cc2ef864b195e2a2474287d112d634dc247882d02aa05340318a95152215a40bc8a8d00562a3c49f833b161a1d3454586850d4a10541868c6f15121d2440c865f152a161404d8c7911122e3c34e852707be11720aacc9d0f5614a46b988e102a9062e75a814482ab3a1475a873b1c821f3a0a6c02b00c6169454a41459b663a142f2806d1c32371c6d98c671d2a2a4c7428a911b762ab442786cb1c1a3a94753882d1c42276426686010e75042e459884a817f3a1470c871f00da3a545498db3152236ec55686cb1c1a20b408587f080c7018c5488a8f0cf22a341e084c9082a0d4c0bc850f017e0cac216851b17ae127c0228733023502fe0158a8900c62a3405f80611d6a32bc609864d193a1eac6938b711c3239040418db309aa33a409a80bb0296288c49987d31b8e257c6788a931d2a380c67e8d051b8e34d4633864b029a0e540ca40bf9522014c69480691d6a018c546802b1c82020c3e98db31826135467481350176052c51189331b8e257c69a8c670c962dc470183cb0b4a33c405f863f188e33f46824135817614c2053c68510322c9a031ccfd1c0633a4609814b19e234145448a91010600ac09a80630fa6135405d8a230a6236cc4998d271a6a177c5468dc718ce192c72085e100c230ac7428caf0796051409a8a8d014e2a3c342872500c60d1c5448a9109fa10b428d8ad309760b7c338809b0a59051664e82910f5615cc5568e0d0a5235cc75a88b0828313f41a3830d072e0dca031ca8d02823a545498c1319d2052c0418db3026a349c015806119e239043248cfd1a0a311c75a8e0300c5050654687d11d2a2a4c60984d519d202ec0a58a230a62020c6d98933026a349c69a85df0056018461587d31d0a33c47208eb51b8e319c3258e03079625ac036864919fa34146238aad1c1a1e540cd8ea506d23a9a09ac0a700a62a42053ca91151601a40158a8b15da2a440538435086e01dc15740a781061f4c54580a71c06304c26a8ce90176288c6948d351b66371c63383cb0a6224cc2ef86270c922a340158e410b3a2bb42d18a9109fa0d1c0308c2b1d6a13b428b80bf188e04d468a8142826b33a4609814b19e232bc54487c30332051464e40bf9d2a2a4c70c8db31d0a2a446dd8aad0d96383471087f111a2202205ec0570f19029e5458a9100d200ac5458aed1522029c21a843700ee0aba053ca8b1d2a2a343e88cfd0bba380c742802b1516390460984d519d202ec0a58a230a62020c6d989331a5234d42ef864919e234146238dbb0bfe05543e983cb12d601b42ce8aed0b462a4427e834700c230ac75a84ed0a2e050c0378c830ef232ec7068d730335020e0418a8b014e19dc05f8e1915122a4401580bd152a2c342b48c1309aa33a405d814b1446349c69a82931d0a33c4657861d193a2a3c720817909fe31bc14b87ab128a03fc6e3842b151a33f432483cf021e34146018a9d1c0600c450f8c470c4e17345c2866b039e3ad427a8aeb1c1a009c243819d1089029e05f841318563864548802b01062a2c05e8a95161a304c26a8ce90176052c5118d271a6a0a4c7428cf1195e167c2cc8a8f1c821a145468c6f052e03fc67e8649079e161404d81411a0a0a4464180311c06029c6e3842b193a311c6de86270686232c57583590316383c46f88e10d963a2409a8eb50e7502fe01580bd152a2c3405f80bd152a020c0158a8b1522146c54789450d0a16dc38c80310d4a10540138a9115161a841a9856918de065c23140bf952602f454a808300562a2c5488a89151e1a844a28685111622340ef8a8d036222bc63780bf03de0f3c47c88fb11da00c443582f7047e05f20a0c1790d0a15a440c8c2f0a9e2ff419e821f0b962a6c024814103d2079403a41df81062a2c01580bd152a1a841a98a8f0d0a16642cf8a910ad22a2441482c910322c1c0bc84ff18de0a5c6388a0901fe087c299830309be012437d40bd952202f421680bd01062a245458bdf03be1eec3dc8b0483bf2f7c54880270a3616245458ae902f213fc2468b9914ca2b4c1a98ba8832f122c02241959d0a1c7c0368cfd152206547168e2f154e19a448c8aeb172620c20caccfd1d0a2a446748a83105a1f144ce81970e0a3a241be8ba70dfe38843b18e0d1d5a125457540639d0a304c26a8ce90176288c6938d3505261aac3138e191b8e173438f806d06862a446dd80630329073e4a686410dce182a0cecb930c5a2824164860283373a145488d3711c220b45d387c51d12065e4ce83c3104d06563658e0d105a186c085ce210f8a) (ReplayFast.packedGroup 6 0x7be75a876883d31b1438f41e58c4e1c7a0eec6c512d502f616f820d0179030606085fa814f029c5454199967606620e9c66d181905060a08c80828b16940a2418b8d0a062a05fc51b017d042e0858a9483831e4454a40c1818214fa0dcca1f177106d60e9853482c72a3449f88af0d0a07ec66a415797b2267a0a7c8e91519051621f815681872a3452488b7197901e662682070826149c061852e808b011403c8a8b0b4a22fc03cc04500f204ee549843f040e0d2428d890b05dd01e60228a93088e0114070804515261f4c67e8e03151a304c657814b066e22640da8a8f1c822dc434288af127e30ac20e88511b8e0d4c03c8a8f0d0a2a344578045127e214454982130276191452481850f8e07842d28cf8827701142d28045151a2a3c4578dc71826052c657889919d233c43b88cfd1a0a19246938c470686380c2e68337092610ac3138685127e21441a9841d03622dc46158e41036a2a4c10987d10b0610fc2cf851b0b32289c319867100d62bdc04780310f86233405385b71906327474183591d6a051203cca910056278c28788130c8a1cd40c28285113e183c03c89330e2a257c57b808f04fe04ec313850d0ee2341463383cb029e07cc50a414f9c062a346938c471d6a2ab43c241459b8e304c3d5864919d22a4c10987d319fa3a5c2948aeb1c1a34dc41681630f8a23844ce809b065605143968ea5096e17640a78143197d06d60308045951a06e40158a95152601140da8a8f118a1a140d88a3703ca2a5454788c50fa6304c34283471d6a00ac0d8851b0ce2077421c8969029613542838b651a4e0d2c67480bb039234d42158dc70c9233f46788d05188e0d0c325865112f62dc4615893f0fa2390425185db155a1aec4b581e91ae6320c0e0829083d31f447078d37105a138c26c8e0311c1079647d863083bb2a5454788c50d0a06c40158a3711f61f920ecc08f04da073e1908a5e838307740ec8ce30a2906e60da81b903822a543d98813151e29e41518045068e2b54549851b177107065498a8903822a4428e842d09fa06cc1a384ec83832a540da87b3008a2a4c51c85bb08720d1c4b441b9951e06d454a87b3008a2a4c56a834703722a540da8045068e1ecc56a8b4c8373095c544851d0dd506d60228a8d151e2a2c5498a9500d20d1c28d8a91036a25ec4be8d85036219c422141b5952601145468a2715160b6c54a8069152228dc1a388b3199230042af84130e290666368886882a717e453340c18382052a022c1b5152a0664022802b04ae2a3a022ca950332349c5458e03151a06d470c8e971526304c26a8a8f1c82073c12b8dc70716289c6d98ce908261f4c195851b068e052c05d804519e20a4c511828912be34d43138c6707961c7c75a8cfd004e34147418c47018101f616d809b0656104c28d83470f3206e436f815300fa09cc55d419985b62a4c2c48413068e289c405806a81832ab46dd8199118603020abc34702ad077e1318237042d06e61a3851b037211045dc41b595122a4c3ef41999c321b2c70680c1033238845548d5e8183386406041759516095c0ba4199905a066427183b91d0606d20e7c685128a2a5454686cd0bae073c31c897d0cb9073e54a88b90397128c1ae41c38a362d220dace890e9e1e4c45686870e0a3a5c3b041af8a3e070a0ceca95149e25cc51b88b310e900ee1d8803a83370cac0224199905a138c6b28792832f1914675419587060e1c276418b951603145fb41758c522a220b1cba71aca2674377837d0b0e1d8c756814d116905561a4820704320bba0a6c3b91d0505162a586ef1d061f1440e413f83ba327209ac0511939048e15a81f3105d02fe29185210afd01de545807714f5021602086b0807718ec14383b4805700ac548803b010a2a542178afa810b2a440158085151600ec5468a8f0d0a13241a9889a810b2a44034803a810716fc6c04047952213f4235403b8fa6304c26a8ce901762a3401d8a8b02462a440158a95151e2a4c023867909920d4c0e481351a4e34d4249842b1b8e192467e8559193a05d46788d05188e0d0c3258b7107821054290824d11aa172c49f88b91c8205e475a8e030b9a02fc44f84a30f46303201dca910056048c54a8a8f008e2a341e084150cf213241a98521049a05e415a850f035e00ec5818085152200ac5468051010502162818ab1060602144e4412381c200aa08fca950ad22c340b1810f104626aa084c269137d01666748c2b00b1011e0238a9500562a442198afa80b304346788d050c7e311a023c413152200ac609810903660d1c091813f1b6613f4720811f008e349c7018058827f05e427e81b3137a2a3c3428521068e0b9402a89450826187c376835f03020b9c52886b3113e0ebc5d4412380560144546411f80c20eda084ca9102c6148427e834715162d9421a80770d01016667e8ce9185632740868cf11a0a371c26a80bb03921dc463384250c92311c6dd8dcf026a24cc2ef88fd152213fc2908eb504460b9402a838d0dda01640c08aa715ee122413a84f50212383409f404782c614841728055118e047c15b86f502461bb4023411f80aa0d3c4118077023d04fe742896b00da3a54147819a823301842ab408395160ad457d8437086a01dc1234063836617f2015c06301062a445478a950ad210bc02e8719039600ac546893f0232))) (q (q (ReplayFast.packedGroup 6 0x5c2d28a8b0d0a390469385990b3e2c3470c84d5008a01643cb8a231032187432f87491a6a33f41a58829185612ec324809b05a220cc41d8e03074e09a401d80670ad213f43a68dc7085601e400b8a8f127e2c3401a87d504762b1423b407999d200ac539868708be311c19885cd08c22a0c41684e3002e16940308dc7161a0f3c1de8569021e380c7208d270b32167c70c8c1302aa287c74a89491332145c106814306fa1f0c2c384f5044235145f18d6480cf005c2d28a89151e0164545874910321a14168826b04d201847018585171e12ec41d88330c92349c609814b09aa0d2c67e8caf04ee288c69a8e410b32167c70c804515223a0c343845f0662019c6748a73188e1aac230806d1b8e1734541882d030e08341be858704421f1474a8c9500f1020e017824d0d39019e49f8a8b0d0a054c0618cf880b301640bc8569195e304c64e87ab04ee052c5448a8f002e169454586851c82349c03085990b3e2c3470c84d5008a33f4511834b079e19243a6810f1a6a0ef46e3842b1c06287c3e989490a2e146c17a8e9514c60c340338ce9005604240188a730d0e35ac5c28c4708c213d42e68d45150634f44168e2100ef138c5d386251aca08fa033ca8b0d0a312c3ea887880b30d1c0228a910d0e3a0c70c80170b4a349c609814b09aa0d2c6578277144634d421580611c06371c3248cfd151200d46748a73188e17340f28c9d0f5612a42478e41105a061c283820d06fa161c11087c51d2a146c61b8219037e14bc6264035802e2a3c49f85a515161a140618cf9100e204c0c281e117ca019a00bc017054a0d1c21985690cce0efc0a3402f809222f2012c685127e190428a8b17041e087200bc017068e14841774017951a304c65782770296288c04d85850c9233f40228a910d0e3a0c5478e1909aa005c01a8e030fa60d1c209834900b20094693834b1a6a00bc1df8e4100ee10fc36b8e95009e371c21580cb04da09ac2938391079238b4230806d13320834076858704421f144168a83079617346338c471b66020c53940cb95121d240534083819a33a203bc349005e0efc1a38146805f304c65782770296288c00b8035151e00946938d3509aa0d2c1a48059035e104c1a38e031512026c2c2864919fa3a0c70c87170e26159c03b82690482172c1418ce9009229cc62386ab1b8e1bec2e6851703ca35ac541802e80ef1d2404d80a6805f123c72085c2804b0d2402c8413068e026c2c282db004a098c01783bf16ce0ac411a855d089a1b5c041804f1a761a72017c09b0b0a0b6c131853b0e2e33b411e802e80b3026c2c28a8b05b6098c02c83bf16ce0aa403b8235089a157202cc5850a761c5c2268235190900d600b8a9108260d1c0228973151e24fc544809b0b0a062c44281f110321d2453c84bb014e2e3c3de845f142e20ec135818d141e149c2f58b8d0725005e547893f182632bc13b814b1446026c2c2864919fa011454886871d06386426a8c9d0a0e1eac02c8e030fa60d1c2098349002e03bc74a8d27069634d407b83bf0e1a39040a38a1f01e21b5c065844d05ea013c01a8abd19d203f45398311188e0c543558193032227fc561825d170a172c08a84f50fce30ac1098167079607a469e806d1c422664397827a81ef304c65782770296288c02c80ef1a4e34d426a834b035e104c1a38e03193a1eac4428a8f031624fc544809b0b0a3a0c70c85550e2e2164389856706260f443558e411b8e0d0c21281e500da08e44168a83095207d4409864503f62b6a02cca8f193a2a243248cfd152228dc35b812d185607c4693825700b2111c74a8e41008a2a443438e831c32304c65782770296288c69a8c9d0f562a2429482130fa6371c6a285d509aa0d2c35581e900da266467e8ce914e6380c2548d3d105a38843e28221046e03b42828ea9154a2e9c07b82c71c5a2a9c66f88df10c22e145c388da83e3221416d802501b104b65478caf182632743d582770296288c5448cfd09aa03bc6938257069634d4674842b14e62a3c54880ef088e3a543248d27188e095c3e98dc7110a062c49f80450d0e3a0c70c8e030b9a0794254848f1332390441687c5044208dc07685051d522a9416386cd025a195c0f841f58a0e006c024839d04ce136c37d41f18c7207d2077c2db03760bda00bc3470a3616c421f8017077e03ba0b2c7c5044104160b283028197287c1a3864501e2155c6bc82d880cf20a43d887af0b0a0c04517841703c211643de810505be22ec04d82d10196019c18f8c30832307c40c8434195061c24334839e829b0534742400b84ee002a19dc445001509de13b8548863b09d42a442f788a2009435c42ef85ca104c2c2898e85cf25641a042d18b0a026c59342c79b8e38646d9864919fa311c2148e19174e03dc334876c857f2a345248ca70b290af63418152856f194c54442a588760ef41a241dd83ba30940f442a3865a0a8214bcb33122a267a147c7c5133a08341be858704a20d6c5524289868e2ee211fc221047e21ca13dc20d105a09ec07642878b261e7c2594285921614ba13fc51907360e4a13dc7c50442161a060cce90181059e0b384c71b7a0f1a13bc4d51102052a13ac12504221262128ceaf1661091e7568700847f3ab431142379d5a144a110cead1661085e7458e9a842736f42ff420d9d6a1bba103ceb50e09) (ReplayFast.packedGroup 6 0x15842388457005202cc5bf8bb903720b5c0db80b516bd038e0b4816702d2003c27e8a8d068e051c0348a8b0c522a243d98a3d09c21a2403e870b06ca0b24437802514b2145c28f80fd143e28d432a809511220b7c0948ab7026604c40718b7f0aca0ae20c0c069151618a4544881109c22a540b48433079d05d62ef88991a6905a6546806915162a4452488af068e00f428386450d0a0664476828c82ab00f421982c502aa29da0b3ca95086627020aac9d114a5051e5498c4d004e2a4c0a38a95087e2a3428d834715221bac2cc859f0a0e00f45248a930b0610fc457834700d22a2c3228685127e289c57e841d071e242419c871508ae29841cc80f3139d054e693831d144634d41e58dc718cd051e0348a8b0c522a2412b412d950620b41478e210fa634f208aca8b10221d2441c869308b102ae70c80aa82170d1c56040b780d22a2c3148a89009e02dc52a4075846201d2078c523019101a616a806901e21ecc5478a8d00fa0aea034c1bb0a0e2a4c07882d50f662a3c5468069028a0d1c29b8a90821323cc70c41078e22298c54340fd89fa0d1c18580fd06f21c4207ec3bd06160c1a006c04f001903de01e850f02720c3417640f1952a0aea077ca8919961e1c2048cd081db0a6458d40cd87ea0c4a063c12f018d032e3898b90818f00e41ce8d568187289c38a40ab9c0617245558e0310921c22053c6170b1d024e28d832b1575021669b83510e5d01f654a88b9115101ee193821a80832a34547804100cf2a5451e80450016293c4578645056a18c4371810b0f9a1edc54885b5018e33ac0bc8b5880832a3c54483470b4a002c54688af127e19140dd8b4b02b60104033868503f501062d28a8d0c8a002c0dd88770afa2c7421c804080ef002c0dd812300ed01e615a81bb092e1192033c2c910260aa2020c2bf152100962198a46802f1fcc50f816880172a3400580170c5200ac17280ef151d005e0058a8b05c22a345478041002e2a540058a8d11720b8420980550a420d1c46a824d0302024c022833303ee26140e8883d0b161674012404181de00aa012c78f1631002e0058a89151a104c1a38017152a011404d8041151e24fc45c806700a620643a4868502ea198425d802b05be20ec4b98a37004a117c6698a0f0ef6098c2af808304d6148c28d85270bde0cb41408b23155e134a033c34715160b6c03c8045151a005c54a8a8f117200ac66980830a363a5428f85170a46026c131826915121dec3a18a4d12e60704020845f02be38646e387d31826052c26a8d290696257c7018caf04ee288c69a864919fa33a45398c470b9a07942ee893f0376221415a8e410b3a255c54f8d6b02860cbc54185e3105a138c0338ba71c4234f455580cd1b6601bc3668657185618e43a382b680f301045478a8d0196191400b8a95147a2a2c16d88b9127e026c02285510f6e1ed42d9858b03be03143e340419826052c6578277144633f40058a891c062a3420983470fa6371c00b8a951c3213540228c9d0f5601045458d27069634d44af807b19d200ac3248a7312e628dc62385cd00f20794547893f11721a14361887519a63904251882d058e25c40338e95037a289c0e189b500d6015c0ec407b80822a2400b8a9504ae2a3a020c00b09fa2a3400b8a95008a0b6c0dd8a8f127e22e4020802b147a19142a88179056a1f340f68957010901065468017152a002c0298a8f117206ec16d809b09fa104c022807b151a005c54a8a37008a25cc0058053151e22e40dd84fd02f20ad444282af03da2df4062804101d901ee68a807b110a168c2ce8cd304c61a74134831f07d20fd463d40799c060d0203bca8b056a06ec154400b951a005c54a8a8f117224fc5488a37008a25cc54483470136002c54586850d8621d43dc858b149a01dc31a88190e92117c0128aaf141e12ec05387bd04ca0b7c138818d10be020c2c885230c262c9418287730e8901de70c8dc70fa6304c0a584d50016349c1a5895f1c0632bc13b8a231a6a005c54a8a8f02ea192467e8ce914e6311c2e681e5151601145488973151a28dc3618685117224fc3438e83151232743d584a9091e3904251882d058e01da005cc13029632bc13b8a2319fa2a3400b8a95151e22e449f8a911d06002c32480ab018633a453986e9092610ac720864905b6026c5468017152a28dc02289730d0e380c1a387d31b8e38640dd81f10b4616745be8cd300fa098c0418e9504d2145c6b5846100da01e2061c0c3152102ae32482db1826052c6578277144633f45468017152a2a3c45c893f152228dc02289730d0e3a0c0058e03068e1f4c6e38e190a0e0ad40dd81f11c8202ac2d1859d16fa099c669895716d2149c0788a8d117224fc32286d3071e1f3408340f199d229cc37484930856118403680830a363a5403cc079105a2a0c2e683cb188e319c69485f51b65020e04d8413010503be290834711aa005c0228743082609342ba40c3951a011454a89730186032c68b40ed8f9a065a03cc7c5030e01e2066ca9511722aac6a28db31906072c69440778c4a01da065c93f057901e61108247110d019e6b2899d040e019c1be4077840e1fec1be82210dfd0026526800880cf1bfc02cc22104a20534552403b9d5205343ad40359c421cbc4168076802f005c01a8b0d15f500d65468c13195e09dc0a58a89151e)) (q (ReplayFast.packedGroup 6 0xf41cc412799b614e428483aa8233276c55783050e6e1dd203eca9100fa05dc23c41158b063002033c1a100cd03ae3248cfd19d2084405d81c901d5041654686cd03fe1e6a07ec5070fb102e66d987d30172257a075c10d0b59039e3a487570a15032e283803d03d502de486890f133d02b6092887f185502a62b484f280fb02b4348402b808200aa01dc21704a200ec0544067951a002c457893f008200ac031c1a70352053a020c06300ce2a2c2d282b5045a0102033ca8f00c603840208a89151a1a1449f8645030a002c45786a504f2078467c825911da21aa031ca8f00ce2a543d980b700fa2a24022800b149e0d345488ad500c501f603e8a8e816f0114033800b152a293c1a680531521019e5458a8d00ce2a3a052c2c5007a294a019c433151620e403086950e79003e0348a8b0c522a2400787490eae02940198069151618a4544800f10ba104c1a487530eaa1d5c04d858500262a44546893b031e219c52483d514d21ea4517833d016e096c4f8832d06ce068c1f48d5d0cf6086c36b83fd0006041205bc413152613040c480fc814b0b14577407d977e2a2a007c00f00d22a2c27286888067004c0348a8b0c522a24546893b115e01f4548843309fe02943a9874900660d4c445865d144a2b4c56583cd01ce1a9447587da806701a45458629151202943ab807d15222a3445780131276046442880330ce502960348a8b0c52004c007807d1522029454482e708662a34457893b09ca049c34c869b01d6222c32e8c6306361ce4402877f102a032c42e807d152210cc54688af016e004a075ca8d002601a45458629001e139454480a5127622bc03e8a910866049c339803390ba01f45488433151a22bc0098069151623b43d48a6310b6317c01940cb8be612cc1f740b78f52298c01940a580fa009c548407d814a004c54688af10ce1ea447688f107aa01a45458629151217a4597807c814b16145468013115e219c3d48909152610fc42e812b0a360a1203fc2e909ed01f6457871a801f01a4545862915120b7c41c807d01f6003c08a8a9109fe01a45458629151220e40098a8d05be224c02b8433115e24ec03e8127025223b40988853102a22742a6400f8b0a026c20980b7112601245cc8321014a032c1df852f0dae020403f831b00d22a2c3148a890b0a0c84065871910720b7c4498057166a004c09d84ff001e166429e80eb002601a45458161026503ae55980eb08fa32240ca82a08277004c5488ca481d72a3449d83d510ce19743d4885101d60a8c597413380262a3449d8069151604cc445885b10a216e4181831f07d20ff43d4413389862a2a094c0b70b0a04545488433151a22bc009806915161ea4531885b173200cc03f831b17762b2c1b58b0f060100ce29788e3025200ca098c8af12762a2441d8833166a277447a88ed096627dc1e6885312621e22094c8910ada1822093ca8d15161ecc0308689149e28f45148ba1068e2c3c2da856b0dd5045654688af002624ec03e8069151618a4544883b10662cd42f4820104be080c1ea8867149229a456584fb0cba2cdc1e985f70966164c4e287370e561d143eb87c9105103ee2cf851f01f501f603e813a81fb026c194407d80fa009c548407d9526146c21f8a930026104c04d80b7121614bc42a8a8d115e292443d4013951e01a4545862900262a545448256802701f40348a8b0c522a2401e850701fa2a3c1df83bd143e0454009874908cd045603e83bf077a2a34547871901fa01a454583470c522a245488a49022a2c3400981b90e92039c5318878822b01f41df83bd068e038c10d410b995e2a245b6815681fb141c01e834700fa01a454586291512217407e859f161a151c0858139077e0ef4297868b0372287c0b6817f0a2e205c08a874908cd04562c685230136045402b80490702073c1818a0104fa1e3c5fc41158136104c4498127018a1c3a085c07d10ba141c08583bf077a14bc50f87d882172a4403e80fd161a2a340348a8b0c522a3c38c8507068e2a241df83bd037224fc32f838f11260e0438840fd80fa21741a3852f01c7113437b40359a6e20b4271812d029a00d2069cd6501a502a60f780a881a7088455281ef1d5202a6282837c80fb01f45474099837e00b203ec147151a038c054807d152a10cc1e7407d868e01a4545862915121ecc45c862f0d1201f44378025146a16141528a1f05be20e404c80d3082a24fc35240d39ade224a054ca9101c6051c5468069151618a454480d301522a542c2833f01fa004c3ab824481fb01a4545862901a6045454440a980d22a2c3498629151220e452483470f6622e4270862f07c2305c03e837f02160b240d788590eae150c01e8507171602a4167864501d60662069c0fd01c62a542c2833f069204c407e8a9501c6051c04d8413189a3a5472085850e2601a45458629195e30ac18e8a910d0e3a0c70c87d31c06034c6d98a891a4e288c69a85df0252167c2cc815303ca01b44cc820d06fa161c11087c5105a2a0c11280c70cbe1a72098c9d1143e0912094c0fd152a21744e089d10dad03f60348a8b0c522a2412b40e382d213f40348a8b0c522a2401e818101c6004c3ab846681c701a45458147151a22bc4b28169030205540348a8b03022a340b48147115e038c4b284fd068e16642cf84330c5e00f42c282a5067e) (ReplayFast.packedGroup 6 0x5f2019c033151a2a3c49f8618806705f44e581630ebe0cf40378c831ae623845d380d31aca3a0c01d8025153604fc0cf4009951a00245448a8f00c20d1c02580330d460b8a019c00f02aa2a2c02882c503661a241a3852100c2142c28382eb02e6150c1f180a70f821c445378a84801305545458061001221741a388d30aa60dea004ca8f02aa2a2c3448009118a00cc4ad84b10d4a1ab2019c14f15260024527801112e601841a38335082601fc019801900360074024812f061e0e74021838d016a2c8c28886d70a2e06342c283d707be05742bb8b7a8067026c0088a8f00122a3451b88c500660ef42c283250ea20fcc53189090c7a0eec3544033829e2a4c5478009068e293c030807f001e0cd40a78a93002225cc2c288950066172c34e810706422b0c16b85430ac6063458c8511009e032417f808117dd00ce69d824d00ae148c28b81cf04d209bc60383f5025100265478033001e01841a4809b112a06bc209834700b6041400483490136104c0b0804902560e7444980f905be03ba0b0c54511760cb4209809b0b0a1c4c2a181551516053c5498689068e00444b9806119da172c16f8ac306fe063450b8ae510d9041608280090692026c209804902560e7444980f905be03ba082c107066a104c04d85850cca0c7c22b82a107ea0fec37c40ef829e2a4c0aa8a8b0d120dfc50b8347002225cc288818d07cd016e0088a8d146e1adc2c28a8f02aa2a2c0a78a9312e61a2403086cd0d4624ec433832318ea128c42086af04860c143ff837f0c8e000c16f854519d90026547815515160044344812702c21e0c08281551516053c549868902c21e0c0088973142e28442248585006601841a381670a8a150c00486eb06e100261a38a8f151620e409387830f762b942588a8d00b6141c01e82eb059a002449f871102f6298c0f58a8701de1baa0b3c34702aa2a2c547868902c21e0c508800f02d22a3428380a702cd05a60aa8a8b151e053c54986890f06284400782cd09620584019801117022e7c127817b04da149c0048a8c82cf24fc2e88710814f0e741cb810680b720e402887770ed61dbc053892480132a3c49f834715162a3c258800912e61a944aa85070e22298c43e8d2280672a3c0078155151600443448061086615a434a888f151a2f7c1a38a3700b600cc09384b1059a041427e8139150200641ce81410e222504531847301162e7a02dc011151e003c2b48bdf00b62d5c4f7405b801e15a44478155151600443448c6b068e13f409c81410a4e0c0c4a08a850e22031c546841514c611cc02d8a370116036c1254161943a1e0a00ac0d5049500460088a9100c20d1c01240118056004444a8a1e80232a44030801500220ef454c41578a4e1bea0aac06105b601e20a9c415068e0454061414f80c2111a007c00f008105364ea8d6b180e196a0a3c38503b505165858a86808f007c00d8a910616011a09dca8d12061d02099c00f0be104c634282d4825704bc5de403b933a00ea093c7b908a9041e2e582c506320f8a02fc1eb189e017a081c17b02f22b8a07ec51b033501ce16f883900e5033635e893e816f2a4427f81790cb22a5a04fc52109cd00a65468a3717b100165468005008a002c01586e30b4a01da002c2bb013e2a340028029151e2a540dd8a370e861f9454984390a360a2204fc22315121e5c0dd82b515de2a42014ca8f151a156c45c88af0e322a542c28a95157201e419f8567198a330c1198d07005220d442182dd0e4e0334169400584462a243cb81bb151a0ad4283803d068e2bbc1d58a9101fa088c544879703760ad45778347007a01a454688351086040c0028a8f04462a243cb850703760d1c15a858b151a341c6628cc3046600841cb8723016e15b404f8a950b4a1c5c38c810706c60bd443141078e222ecc07f81070a3e2d1a083c407080a162c5fc8c070b2d02de1cb8a8f080e101421381bb056a2bbc5488507068e02dc54a85a500f2041c4338a870e1a2ae416941078e222ecc53180e5150e22bc3868ab900520fc2081cd3902622a5409581270ada0f8a07eca93028a2a543288a370fc6040c07e88a114c21f045318d3910fa0a6c4f640fd951a0d1c3f1822315121e5c0dd82b515de2a4451b85070ca200f41d580fd04462a243cb81bb056a2bbc5488a8d146e0d1c2838cc5198600841cb80b70e4503f607e8d3882072a341a387e304462a243cb81bb056a2bbc5488a370a0e194401e83ab0e962a8c21380fd060a34e41cb80b681fb2a444328be110f902de3f18c75020d00161118a890f2e141c0dd8347056a2bbc548803d0756162c5468cc51986040c01087c10e4604cc1118a890f2e06ec2c583470206141c01e839706ea0c2454682b515de2a443e08867198a330c0108723000a341c11983350b4a2a3c49f88770d4604ec1118a890f2e06ec07e8453151e2a3415a8aef1522219c2c5856d14861c5c38c8a8f0d0a19043fb886b05e602da09dca87115e1c345cd8ab9005104ce54a8973146e1f8c4508c74816f02dc14b410384462a243cb81bb056a2bbc07e803d00d22a345c28d39011204c454a85a50256049c2b6871716f2040c60186dc82632a444b98a37024d04ae21c8876801327e40044129953e2fe41d686ce8053102c20840078a3e0cd428b8b7f058a00a409481d5153e301c00341298a0e)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc0e140779b8e2aac2558db3107e080c03b813d0d4a30ac4a98481166613d203bc895068e05741de80e30435018e547893f002a22bc04c8063001e192467e8caf19d2304c3d58dc7155612ac6d984f5190620fc1018797133e0a4459984a5185500366e38d448013169403b85a5112a003436b8009077a04da004c0090a75048e09185a505b601e2091c015151e003c6748d27038e04945b88c2a823f1f4c1e58dc718cd04060dd8122812f371c2e6404394c634aa01ccdb30831005600a815a806f012401b4015868e00540718038802b0404547804319fa003c67486490e0e16940b280bb0392349c69a84930b32167c7018a8d0b0a00547418e191c82145c08f8a8f09a2137c02185210a462a4c67e800f19d2192438385a502ca02ec0e48d271a6a124c5868a8d1c0600547418e191c8230ac41c8dc70856025c3a48615053a0f940e386750b9a04d204bc413013630ac54785210a46003c5468585001602641628039063633040b5818d15f2198c04b86651745047e06781c70d5604e4230806d025a20b45418dc70b9904061a38101161a047a09cc09b029904d623081d4823f0d240dc410180162252067c125026a0432021c2190073002c1a482b2802b2a3420980cf151e10cc00785690016223c0b7818901f6166400a8a8f001e05bc2cc84330e9a03ec1a485690312002c4478413019e225404c8867127600e45478684807300c41a3810100860c0c17f8049106e340410f8255071a137c426401589fa0d1c09c801506062a0459583f707fe0b041e48c7a802b0d1c27e8a8f001e15a4447809900320c3c01c839d0d7e11bc00a4101951e03ec04d8585001e104c005831f039e0fa408083fd07f62e54435851703a1033e547800f001615a40678749059a06440bc866d1412052438c8547023e0d1c547800f032216642cf800b0ad207ac0eb81470a2e00ba0a4c4330ad2062208fca8f0ad21a4c41c80cf031e2d6c005817905162a340c8881b0e92026443387f7162a25744aa86d91482009c08f8cfe819f002c44a80cf0692287a067c00b02f2142a04cca9103e2167c27e8a8f001e00ac19a8433151a07b42b488950132104c25a8a5702e22b9c21e807d08f219b419e8a63061a05442c68303018e05240678bf9153e05045ae83f912761d3443541f182de2a42042c085151907be7208e03058507b6162802a83cb0c3c2e5416596ee08440b28c9c835706ac394811882af0794162808709e6062c3ee857102ae147c0a340ad95121d246578275095a02b20f5c4fd027107a60bc80e6827b16941568a8a823b047409e41e58be231aa0f1ce1919c22a0a0f0cbb70101077e2e486e4834302240d041db858a264c4ca808b153504be05080a303d501d64848b2b0a4d00de01b812f00e907660f28c250dc9005606d801483ab01b4541882d0259074619e8bcc839f10341fa82a0839b3a0c416848f0259072e7018d3c82cb1934615412d9d2a2a4c5488e830d0e059201aca83006a20b469e8971076218ec09684cf1d05071e67e8420800b33f40028d4b0c9230820d9ca730365071620a895b061d070e04d807e8367311c6108d27000a352a0abc34702ad03d601e85070d7e03d418141a3858a05ac41041a184da09220b2c99902ca067a07bc39701ed0106020800f038901a6007806904ae2a520cfc1a3033e081a02dca8f128a0e92009c01300b503360668a8c80fb01f401540638342018a093ca8b024e2a520d7c8d91515026604c802a835315a43d18a9481f70ba407d413380d22e8454a404182660102030c061008903066578a890f8603020d1c1a306f901a603480408027004c02041a7808a1a1c01541a38dfe00242c3402980522a52081c103152900d60048034825b0024096419f8012083208fc009023d05be004816e821f0024087419d801216da0cdc009067d06665ab8a94832f2f7c54a4195950a2a520c9c72515290646004816e831f0024490418b883e2a52038c07115290176004805c8313002444441858012238a0c0c483152905fe0048ab882db29fc54a4169983e2a520b3c2651529058e5da8a9482c31fa454a415d80120f120acc981152905565058a94829f293454a413f8f762a52094c009114d042e45c8a94820f25cc54a410592fa2a52077c9831529034e3dc8a94819330042c6809b0b960c0c22186f1164d024604d832081032a543dd88c10aa101fe1ce869d00df0ba416b8b1880af2a240928c2b012212c2014c053151e2a4400489730d120d1c03088b902be1d0c0e08cd30ff21fbc3fa8a4d00a2056402b82fd05f600a434f841505b6026c04189f30ef603c202bca89149a2a444b98009038228dc0308a030bc6015c10288f710be164430b81e307ba27ca030c00b033a00aa02fc4ff006e017c0e38325143d016e3e98dc71b6619246238aab1a7a33a427a82c71ae61f44697404b81f21bca019c033080100ee20a86a48067006400e871480530bec4a74011839a1d245774009951e003c3248ce902aa2a2c720814f152600444b986870d12349c74a80610012304c00584d5068e1f4c52788c501762a347018067005228dc49f81b116e21f4453e85a7021633f40e48dc712a6256461584a3151232bc1498a731a6a257c6d9899f188e172455586e51a7a021441684e3133200cc5448a930016293c4b98d230c32) (ReplayFast.packedGroup 6 0x4c0708caf088a288c1738099107e019c19d80050406380c49d895b12a6306c615804f09ba3274143887b0d9203ac2b6833d092610ac04b800d02f209e444b889f0f5a092c0d282c903f9016e2b6819a8043005454788af002624ec352895b000d007600a8a8f05ce001404c8203127622bc3ce87a50f421f842c9887b0d92290c2d785a9112e1eb4104866e80272a3c3424005951e1a14547800f19d2008464e8b770176005402d895b1856033c5118cc51c06038465784810b8a23740098097072a00146934013802a2a3c02d895b000e016c547893b002a22bc04c80450402004c51786390d9223ac23a87ed04f2227c24e4013802a2a3c0078ce9004232745bb80bb0a62016c4ad8c2b019e288c0708caf090233142e288dd092610ac20a8e03068e0074547805b001e004c74a844700c6054a009c015151e3184693800f02f210cc2b48cc50042038402d895b009e304c6748c9d16ee02ec2988c2b019e288c65784810b8a2374249842b1c0607641a38dc71276390413c8cfd09ea227c32480fb0956074c042826f105a138c02c816f021e0a9400985990372145c0a1401d801a146c2238a270b32054c2c18031003a023c14a807f0719018e018819c80b72a3c00a86850361013e64e8b77195e2db4547800f19d2304c3d585c5072a00d603c8d2680432a3c00a88af0e9200845478099002a1d24457895b000e173c3428639103218dc390805a8043008415680068043026454785cf0d0a18e440c86370e421c6a006c1d9001900762c186710abe2b0c0c680bc80272a3c0078ce91c821df425588db058500367208e8300da04b4027882c8013109c49d8140800f2a3c007809910ba007400a88af017e001c2b489ef0152380c19e80f500121b244c88989021212d4478821902f900261a38a8f001e15a405480a70012146c10c807b1729002600e801505aa2a3c0078ce91856084405d80cf14460aec6938d3501c2026445780bf0ad227bc19e86c91206241c4cf8013012e240407a8997132229040f481db058a31c43e882930856118465783471c822a4c74a82e7006a00340048aaf0232000c26781eb0c56181440640099a4e30ac547800f19d2327424084f4800f007403188951c0600842c28a8f001e217436b8e8305aa007405f80e1068e33a461582110176033c51182bb1a4e34d41498015085622bc04c8e410026025c0ec806d025a20b40278c9d000e15b40cd818500120ef40db8cc1067a06e40c686c90a4621c2004ca8f001e2eb40c2400795260b5400e80bf002a0264547800701660024433820108362b2a031c2d5017e2a3c00a88af001e0264053856d000e03d443d84f900e900861a3851b043201ec5ca401d94b62a22009cd27151e003c67481c680132a3c00a8099115e040443d4007951e02fc0598507068e00544578099001e002400982c5018e038c07a85cb00c6094c03b844702f613c42778a9316a6298c0034013802a2a3c4578099017e04ec0048b8705f2267c61580791a4e380c60981a70025002600a8a8f115e026405f813b05f2267c34280b3185601e46938e03068e007401084bf01820e5c283834700121c440728a8f04d209bc1cb8685017e03ec1a38015115e1f045fc8517178d002604c801d004212fc4cf8a8f001e33a410880bb00f2349c1498a231a6a10ac7418e41182601146e38a270072076403680e1002604b43af86c1105a06ac64e8008818303c41cb80bf0a0e0d1c54788af001e0b1407a871104a6298c07280ff019a030459b40f198260114009875f0e6e047c59b86c910be18e42098585012234ec1268a2f01e103060bd8c550ffa10e40fc40bf951e24fa059ca8f002a22bc04c80b310f6227447686728167005454788af0166026409d8067133e1a140d38c13185601e46938e03068e004c5c3875f023e2cdc4c380bf08260932009ce831c82371c3e98a8f001e33a410880bb0a62033c5118db31266257c69a803903b201b40708caf01821f0c55585c51a7a02144168187033e088400987fa823f2a3c457810080f3169416d8078820323b435240b3802a2a3c45780fb0a0e0d1c19a803d0166031c0718063050609a42e58101002a2a3c457809910f62274476867282030db45fc851703cd02ce42e80b3112a1b5a059c3470dee21740944063951e003c45780f509f20d1c28380e3018e2c34162803d066a03ec04c8ad904a614f40b589d10436018c5318309166e0c0c484869680c72dd40598063060502ce1a3871101660c1c16b837681eb0d1c28380e3151e0b1401e833501f6026419e8089011627d453184570e2202cc5bf852704e60eca071ca8f001e02642b1826f014e2b6419e808b13ea324a063c0fb0a0e0d1c54788af001e0264063856304de2b6419e808b13ea010a063c0c7045e08ac1ce801d003600645478335115e026410580f517f2103c43d890916a901de42e8a8f001e0b1401e80fb0a0e0d1c36b808713a2150405388e51682093c1b6871104de09a45fc80ff0a2e06d41d140638d2e242443d40599aca267402c819e809f002408f8015009e349c2d28100809f2a3c00a8db3012e003c67482ad185604340e34009824602140048d2715262a3c49f86850fa634f400a82e7195e22bc04c800f19d2018c03b8335112a00541a38b0d0dae013c01684db0b0a104c69d83db0df6)) (q (ReplayFast.packedGroup 6 0x2c029802b0066021c5468027152603bc02e8acb068e008421c802d02f20b1427f80231512006c02f80090e92007c0058027152613fc54680250ada06a404580850085007e23b8a630076016c3c0837f05be007a01ac03900fa009c5498021087206a401a403980162a340128027152603bc02e8acb068e008421c8009060607ac05b807f035100ce0058a8d004e2a4c077805d15960d1c015802d058a27bc3ee856d04d6020403b85270071009e01980268077002c0bc82c5004a27bc0d08009011500ce1a3851b16861a14005802b005a2a340128041005602740198047002d00ce005802b005a146c5468025001200ec01940418082002435284150a3603f44e140418a3610b427f802b151a009400b8183095e0c9c253858b00da089c613403980162a3427e800d0e2100ae5468041004d008e546800b05ca00943ef8a93068e148402888a31522019c2c580828033002c42387f706a61f02006c00b1b8e00341b180b91b6639041ab8025016633a40268caf088a2a240f4802b068e1f4c701830b061a014c20980930072002c0268a89004a104c04d800d084e0c2c01580b3061a02a400c8023060601140e2812b0d261a9201ccd2700ae3a5470c81c714462aac69a8d3d007202ac71081d9105a138c02c8ba7154e005c0228303179600dc0178073081101260058130808b009c00580c503d202d40528075061603e40b8800d06c6036c57c800b061a0c0c0228839001a027c293803701b21b642c7404580160c34181809b001a101c1aa80d9005e105428f85170256051c06d80d50fb900d6005826b02ee003c33685710ade2a34009803109fa0d1c01a800106162b2c23d807718f201bc38840358056003c00b40198016104c00c808916560fdc4e483ff07b20f5c16082cb0abe0ba463d4007800e2a24006800b068e0b54283803d14c20dd4293868500d200b454880350062004c03b8a8c806b00840708a8c805b31ac005400d801600ac0068a91061a0c2c011802d001600345488007151200ac18582d503d2008c5468025016603d401e8c6b090a01c2016c1a3014a00f4162804b00ca2742011c00b05aa2a3401280b31522005e00584f9010e005c17f400d801600340108a6305aa2a34070801501f6004c0058a8d004a0b54283803d0d0a01dc35f8b2b080627b200fc04911250036005802114c6001c54482d50036007c011826b151a009405980e900ce0054669809103ae2b0c23880a10146039c0068035151a0094544807b0c6a08140a28aae8057002c0df802c800f002c00382d5068e14844e6804d152223542e5808d00da2a32003c02b008a001a026c00b0c22228a022c00b05aa01445464007801614841a382e500aa228c4fe81a30a0e00f41628a6102e62a441ba80e5072e149c2c6804b011e02bc20980dd000e0482015c00b13a201140158a8c808b0b54005402b8016104c02a804d0a42014415381a305fd002e015800b008a02a45464029800a2a24014864c81f700140f04081800a020207ac005005103be00280ee81e3001408140eb800a049a074c00503810396002819881c700140cb40e1800a0d7206cc0050329034e00281928163001405840cf800a057a066c00501d22a52063c005031503060028590817f001443a40bd800a212a038c00500e102ee0028214816700144b240a9800a1b8a053c0050aa102660028180812f00140b64085800a05a203fc00509462a5203dc00502cd01e6002816280ef00140b04075800a04ca036c0050e85019e002868e80c7001438e405d800a056202dc00502a900d6002814e8063001409f4025800a042a010c005020d00760028104802b00145db4013800a034a007c0050be1001e08981170711001600280e11511001607080211d2a004c0318c2b151e003c6748caf067600146d98445000e288c49983470fa6007400a80991c82192401885df0b0a026c0d68a8d1c06016c3e8893f0b922a2c69381df1b8e1a145558d3d010a20b4271812d00b210cc012894903de1a942918d731af6320c3bd8cfd0cbe0a42018c0351a6900860098347087e146c5dc40138042146c21f8347151e003c2098581065603ec04d846904fe111c2d28a8b0d0a004c3b3803100b900860028db3003a2a3c0078ce9195e111451181bb1a4e34d415587d31c82371c55585d5004220b40e580848043001c547800f003a00146d98dc715561f4c6748caf06761114609814b144624cc0dd8d2702ea34d415585d5004206dc0df8e4112e204b42b484330309016e00a8a8d1c061f446e3805a80c700545b88a8c80b700740028db303be390400e80051b662aac69e85c9010a20b4271818f0259001e16a8a8d151e001c3498015151e22bc4ad80bf0d4900860ee8a8c800f001c546401d803a30ac02d8c9d021a2a3c0078021195e12046748cfd0c9206ca010c01d1856016c64e810d151e003c67481c7002a349c01085a505c2036202dc05b00f22a2c0288a8c80b72a3c0078ce9003a30ac03c8d27024a071a027cdc70071008669481f31a4d007600a8b71151900160ad80051519004e1a381150185003616280ca800b2a3c49d8015115e004c352800d002a2a3c010804505ce026441f88af00260014101893b001e1a94223895309ba054c14385830062016c43d400d8042011400e8cc3151e003c6748015115e) (ReplayFast.packedGroup 4 0x4548802315120054069893f082a19c406185251656023c484852d10ae01e416f86a7145e2002002c0e30a360d1c513868500022a440118a890b12026c0178a8d0106172c49f8005082601842c4879904c2060c18184030d92058c31c86a7145e2c9c14f80ec8003009c54984ff151a009400d8009000210d4006893b010a029c05d80630132162c06880d7170500360058009086a0d3c000801b0056009c549802d02f20b1427f8a8d004a008c54481eb00220c2c04b8c1d1a5602fc06083030b96162c34d80530122214422c849b04521dac0654009801600ac0138a93005a2a3400f84ff002e00345468023004a009c549800901ea2a243a480708013002c0d18008801b00f41a38527001a0dba004c00b151a00ac012801b0042009c549802d003e005c00482c505fe03e404384f3012a1f742b681a9044e02f42c5841303ca0c7c1f483fd0c7a00a442d80848053002c5468025009203da010c00b0056009c5498a8d0046007c0128179058a2a24349834700a603ac0108a8d004600a2010c02105fe0c5c04384f300ee1f740d480f70196172c117803f000a055a010c1a30015007e005885c8037002c42e800b151a00940138a9301de01745658347005600b400d84150d4a3074004830b002d006e0138a93004210e4015802d006a))) (q (q (ReplayFast.packedGroup 3 0x4ba001c93f0e221a9453186d9011618f4063800308062caa001c00b0826026c28380151512149c06187111526298c6698a870cca0c0c001803701e2039c2c740078b12334c5494005951a380c005800d00022a4400480a9004a141c0118caf066e003c67484450392192467e8c2b04ea29cc37484931c82004c018868501a62c14003842b000a013c20a80df03b20c3c0f181cc801b002c0048001152201b42c5803d0a0e008c1628a8904d62b245618091025e06ba004c00b058a004c0188a9304320d1c0718b050012031c546833d010e03cc49f821b019a2982004ca8d0016141c549800501c6146c1a386850062) (ReplayFast.packedGroup 2 0xd1c01280011522000c054895b1526036400c851b05e20cac399811c8007002c0008a91004a001c70180050d26004c0188077007a141c1a3801500462a2441c82c51c82000c005809b1b8e02e46d9800f195e33a422281c9072e0e7434e85cb05b6046c5618d27037a34d402781d9039a02ac0f181c7015a)) (q (ReplayFast.packedGroup 1 0xd1c0678a930a3610e4319800b08260d1c28d8a270b120cac3f580fd010601ac13f811101920ba416b8b2b07fe2fe2001ca8d00620014349801300ee) (ReplayFast.packedGroup 0 0x547800b05aa2a340008a910006038400e80b11596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400000040000040000020000000000008000490a00000a4200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400000040000040000020000000000008000490a00000a4200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400000040000040000020000000000008000490a00000a4200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 50, 53, 55, 77, 79, 84, 87, 90, 107, 157, 182, 206, 234, 250] 0x4000400000040000040000020000000000008000490a00000a4200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j8.mp hpred)
