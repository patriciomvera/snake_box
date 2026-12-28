import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631461883)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21a432849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023f44087d)) (.fork (leaf 0x1131a7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc357f2fc)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d234464889)) (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15623445883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xd618c2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c66851)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13a2544681d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x11518f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e42c839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12589a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xee17c2c857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61b43582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1322240c809)) (.fork (leaf 0x114197) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc758723e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023fc78881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639471863)) (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10c147) (leaf 0xb6d66234)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0xde19c23827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x15629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd65a5348)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee15c1b817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be344678c7)) (.fork (leaf 0x1021842e859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x5d03a)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x102a03) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdd5b324a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14622c41803) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1b435863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345688d)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1e61dc39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f80e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b21642b819) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc778bf)) (.fork (leaf 0x10e18d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb4d62234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x620bc1682b)) (.fork (leaf 0x10e1a1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1131ed)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0xea1cc2a835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x121892)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4e01c)) (.fork (leaf 0x1a224447889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd219c32849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b124a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xb215c23817) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec578ab)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120810)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346584d)) (.fork (leaf 0xba1542681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e470881)) (.fork (leaf 0x10d18f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3582f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd85a9248)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0xc21642b855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2344580d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6785f)) (.fork (leaf 0xfa1b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c6384f)) (.fork (leaf 0xce19431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x79072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437851) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11e80c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac33863)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1021f42e83d) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b724c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x20220438861) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a432849) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a453889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6384f)) (.fork (leaf 0xe619431843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61d439863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc4581300)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642b849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744680d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11a804)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635469853)) (.fork (leaf 0xee1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e324638c3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca19422825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcbd9031e)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3746684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c6584b)) (.fork (leaf 0xc21742681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1722d41c835)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x124898)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x112a23)) (.fork (leaf 0x13a2344580d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10e1d1)) (.fork (leaf 0x1ce1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1942a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x73066)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x108a0f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d85d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12689c)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61b435863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2d44e895)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642a849) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x101147) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1141a1) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2444688b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcdd94242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021842f851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5602c)) (.fork (leaf 0x1a224446889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xde19c2782f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d88a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b452825) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdcdb224a)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ae1642b817) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac3184b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c470881)) (.fork (leaf 0x11218f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x114a27)) (.fork (leaf 0x1021e43a859) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232463889)) (.fork (leaf 0xf21642b855) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x116a2b)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1822844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c434831) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c440871)) (.fork (leaf 0x1101a7) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb824c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631461883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21a432829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc4087f)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1c61ac32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc3d802fe)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xc21642b819) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b43582d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844e821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10f1c5)) (.fork (leaf 0xee15c29847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19623445883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x118629450))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe1642b817) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c578a7)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15222414809)) (.fork (leaf 0x117197) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758730c)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc70881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15629c51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x102151) (leaf 0x124818)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19e31c61847)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x19a2744688b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239454869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c6388f)) (.fork (leaf 0x10218428821) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x72064)) (.fork (leaf 0x1a22c448889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10616f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc05792f0)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21c434867) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d875) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12681c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c634c61883)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3686b) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de33c5788f)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11f88e)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xc21642a849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10f18d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1b43284d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5563234)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1101a1) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2444688b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be36c678cb)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xcd593242)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4f01e)) (.fork (leaf 0x14224446889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d80a)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xd219c32829) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdc5b1360)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ae1642b847) (leaf 0x128820))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120890)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3346584d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e460881)) (.fork (leaf 0x11018f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x106a0b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd8daa248)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1ac3284d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc39857) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be33c6588f)) (.fork (leaf 0xce19431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2102202402803004)) (.fork (leaf 0x13a2644a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437831) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11e88c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61cc35863)) (.fork (leaf 0x10d1a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e634c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdf5b736c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba3344e88d)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e31c4784f)) (.fork (leaf 0xe619431823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11620c05803)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc4d82302)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e334658c3)) (.fork (leaf 0xf21642b819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4561234)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x10f1ed)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c668cb)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2744681d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x121812)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31461845)) (.fork (leaf 0xee1642b847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc8589310)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1742a84d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e478881)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce38c51863)) (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd7da8248)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1181f7)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43582d) (leaf 0x138840))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101d1)) (.fork (leaf 0xee1bc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6388f)) (.fork (leaf 0xd619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7506a)) (.fork (leaf 0x16625c49883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c437869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10ca17) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43d83d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdedb624c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe1642b847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61b43584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba3544e895)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12222408809)) (.fork (leaf 0x111197) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0x1b21642a849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x19e2444788b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1942682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0xb6565234)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c6b8d3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a472869)) (.fork (leaf 0xf21d42a835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xce595242)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021842f821) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5702e)) (.fork (leaf 0x16228448889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c63857)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb2362)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca35462845)) (.fork (leaf 0xee17c2b853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac3182b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da394668c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da344668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c460881)) (.fork (leaf 0x11318f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35462895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434839) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd9dac248)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b234464889)) (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846f8dd)) (.fork (leaf 0x1da1b435865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc357f23c)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x13583a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e440879)) (.fork (leaf 0x1111a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba15422815) (leaf 0xdfdb836e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc424844b986261e3c36f86d8896f28744ff44b382be098a258ca6f0dea1d7a257c43f08760c2a256c43d0b8610ba242c70f090912ae4ea89d7095307c453744a7801227445158a4c894b224459188948947281453c44a192a62554183449f945e29e224ec6af14d1126e49789351509126648e89151509125e3598a6889230dbc1824487814e0962242c6f512aa1b62241ca6f0ed22c4c3b1448182360474185447f8156096223ecad50f3911ee2e5859288f3164c23bc3e307c20c12239c263158e097a04cca6908b20264076447187be0f74182446f87620edc185446d9dea3c121afc35f1aa111ae1af8d4e889f0d7c6a6444986be352a223c35f1a910cb61968c66888b0cb46324443865a318a214c32d18c1109e1968c5e82df05bc62c442582de315a20fc16f18a910760b78c52883705bc628433b867630ea20ac33b18710ffe19d8c3687f70cec61a43f7867630ca1f9c00b18550d6e1ad8bdc87d70d6c5ed43e586b62f621e9c35b17ad0cfe19f8bbc86a70d4c5d643d186a62eaa1aac355173d0cd61aa8b9c865f2e3c197833517010efe1978b7c877b299c32b43bb94c6191a1a5ca65069505c65328170875b2424595890c875324a449c890c874b24a4499890c874329d4517883713150e4653580ad071311940864387945e27f21c1c8cd1266241a1bfca6f0ed22c2c3b3437d8de61d9a1b2ca73103226744b94363822229aa1b0cd651072359a1afcd450002351a1aec1ed14dd00ce535810d0066044a1abc08d010901961ca806507390d3e1ea843b067210ca1a6cbb501362eda19dcc2f062630c20b7cc4d189e05b60b686f702de29d20b6c16d14dd0cce61e8abf187d0cb662d831718b90cae60e8c1b17e62ae45fa400b8016302c60c400b86ba0d7c1ad8bdf06b22f441ab8bc106a62ecc1a7832d06660cec1a6832b00163c0c7808b428017002c5a8432b86562d7a1a6c34d16d10cee19d8b7686670ccc5c3432d865a2e5a1a7c34f17490d7e5f08bf086bb0d6c1ac833f180a301c5f98bf517c22fb45ee8bcf177a2ed45548bb6865f0cbc5b5830f16d90cbe1978b6e86b72f4c18a8bd486b30cfc1ab8bbe867f0d641ad833f066a0cbc5c88b9317162dfc5c08b7b16de07e45b6435b86aa2e821acc353175d0d5e1ab8355069e2e8a1abc35317610d565cc800317350d4e5d3831117510d3e196833f17290cb6199832d17090cce19d833316e90cee1a6833b16cd0d361a6834f1e023bfc5a0434f80162d3a1a6c32b16b90cfe196833517050cb6199832d16e50cce19d833316c90cee19d833f1dfe3bf459f433f80162d3219dc32b16b50cd6196832f16e10cb6199832d16c50cce19983351dfa3bec59e433580162d2a199c32b16b10cbe1968b61065e0ccc77c8ef716710cce0058b46865f0cac5aa432d865a0cbc77d8ef916750cbe0058b48865b2d5c195ca6516a5002e5308b4480130024581800a864f0024580800a864b002457f800a8643002457e800a86330024579800a800f002456c800a800b001454a8006862f00145498006862b00145488006800700145478006800300045468002862700045458002862300045448002861f00045438002861b299c5318a80861729945308a7e860f298c5338a7c860b29845328a7a8607292c00543019492002a17fca4700150bf64a0800a85f724fc00542f99076001a16ec80500050b6e401800285af1fec00542d58fee002a168c7f500150afe385800685731c1400342b38e06001a157c6d300050a7e368800285271b3c00142918d36001a147c699000d09ee33a800284e719cc003424f8ce2001a11ac66d000d08ce33580068443199400342138cc6001a108c6270005083631280028413188400141f98c3e000a0f5c0070c3a00120f3c0070c3600120f0c0070c3200120edc0070c2e00120e5c0070c2a00120e4c0070c2600120d6c0030c2200020d4c0030c1e00020d2c0030c1a00020cbc0030c1600020c5c0030c1200020c4c0030c0e00020c3c601001106162fe8008830717e400441818bc200220bfc57b001105f62bc800882f711c4004417988de00220bbc365000905ce1b0800482b30d7c002415586ba00120a9c35b000905461ac8004829b0d5c002414b86aa00120a3c353000904fe18c8000827b0c5c000413b8626000209cc311000104de187800082330c34000410786160002080c301001103a617e800881cb0bec00440e38312001206fc187000903760c280048187060400240c182fe001205fc17d000902f60bd8004817705e400240b982ee001205bc13f000102d609e8000816704ec00040b1826e000204fc0c30009021e0608004810702fc0024081817a001203fc0bb000901f605c800480f702dc0024079816a001203ac0b3000901ce058800480e3020c000406f80fe0002036c07b000101ae03a800480d301cc002406780e20012032c06f0009018e036800480bb01ac002403780d2001201ac067000900ce03280048063018c002402f806a0002016c033000100ae0188000805300b4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14ae2958a768a5314a453b46d986261b62184c007061114be2978a768e3725cc539471592ea29ca387c97714e51c2e1938a448e13281453c400980122932383c9fd14f11c163dc8a708e0725b45394701940e29e237fca0314f119e64ff8a78821f043c535410d821a29aa2cac59514f10a9e1538a7085530aa45384603862219e227ac7b514e113be3d88a7087ff002430143e589de13d4541435587fe0f94612832b184e302c6078bf917c20d521f2c3e50dfe1c041f28be106aa2fec5f183d30cea0d341e883350d220efc5bc8a9b16f51c061f28bf517f22f841aa46ff97e62fe45f083548def0b9415646ed94e21ecc58c87b68dcb29c43e685c086ef247c1d6437586ea0ddc18246d794de069c0b2835c8dab241c594890c8d3729dc34d852a8da729bc0af81fb03ed1b4664f877319411b3e00485ed0c05044e0898a6a8c530c3c42586530c510df6537876b06f91a463488b8c8d031a0476446cb8d023b1a1f2c3e518290d361a68bb88ceb19d45e346c984061df453746c5808e01ac1cb46c3815a0bbc12c46bf8ec229ba1dccdb7077236e235ece0511ea381a35cc2e908d2043a35bc9250b622424427830682a70e540a983968d671dec10e830d0d63001418546af9a560ba469446a399f2335c66f46a19b6e22846dc469f94d203b455980ea8d372154483456393ae158c53a4699868e138234bc06114d51a562b0852488bf117c26583ac83eb07d453745258a5a2b9c292449989322432349c0ad0c93174c12c43f394e2067415a82a886c715a40c9853085eb28fc32442e985d229ac17a87e714dd0ba61748a7086b30674152433f861e18a219dc8c3117e0c1a199ca6b06c62abc08b432d887a10e4541416f92162cb4483400b86661a4c196816f06a6312c19d800b17c20cfc5f483f306562ff2005c3f306560d646008c17001630b2349c1a318e90cce6448c870d260ccc63c469386a6311c2128445082b068c6394353882a1a4c1f28c1706a60d64601469398520f946058c1287cb0d4c5ff8be106ab0cbc5f24353865e0cfc5f5432f87ca1a4c34a835306aa1a441974695869a2eea349c67517911a465358b8900c22e2a347cd37000e34e2346cd73000a35d2344cd8110aa360a343ca6b1c6a11a471945539d32154c74d468194e63b142d58ec287d73b941938ee686b73bb40048eee86b30cfc5f7835b0cea0d645e6433f87d61a041a6833e8d0319d45e541a398d231ac0d18a7686c3359c1b08a750692359233ec4cb060e2144483416194de158433b84af02c207ec0fa467794de07fc02984a88ceb2f0c0578bc48ce7306c60e86c10d760c32338cdb11b8a371c6db8db91b562bac6d1466f811e0212282c3d50646102a0f8c8ef0a0907b653781ed017607c21c5c38f0716102a336c30d062a0c2a335ca791182189215cc6830f3909ce5378763057209cc186466994e625cc59089748ccf087c54142b994de177c15c876284ef0f3c1e2830a84e3098412c80a5061609dc1388a828ccb011c1e783968cc7174c32a865d8bf2195e052830a8cab058c2fe4651843a0732323c25f04b202f40b846438b5629ca31fc59914f118ee215814d086118b60ce854503a1067e0cf871b14e116ae50d85ab14f1189e133826904da0c2c1e0860d1505189650b8945140d188e0a5830a8c4314d42a08a828c3f29dc2a281990a4d18763588a688c372aac12446198326185e0a781fb03a91856134814f0495184e240830b008a03da308c5af04da091a307c16904b1183629a83c30739182e13481450495018632a806114dd182606680cf0609181e24a84930609181629b85431505180623783968bff25bc53945fd84d209822fcc25904be02f42fbc26b061517d615b82cf0f6517ce35e86bf150917c64cf899b1332267418686b70d722a122f1ce7b134239f22f0c245154a09222efc75f14dd177653b852d15d2149a2edc931126e2a122ebc5cb0b3d173e46c890684ff33ac13f8cec8b9b02ec18544cb91b2132a2e0ca710e2e1e4c3d945bf8bde29c43e687110fce1ed22dcc84d060d16de27f89948b63235c2d845b59d96176476645b1909a24222d6c8d91211169e3e687b28ad729bc255856b0b4b2b0c0f9459d994a32e22cdcceb04de33b208ac11514d5165e2b085728a67249429942a5854a29c22beca6f03ee2b14254457b931e2c8c4c945798ab22a0a2bbc7170aeb1b8436c45738a4a29da2b8cead06423aba2b6ca6b05ca045a2aec8351315156e424890e888338142208e068a9f045c535454d87ae165a2a5c3d70b3104465358aad022114fe6ed8dee8a7b38fc18c8e408a0f3b3c283453b95de166a16dca7510620b6c27e45398f6e29c2299c84912150c961928ed88a0f0c9476b4505919a2432281c99b13322a12280c70f0dea12e227fca2b144e2a1227ec99114e913de53a898d166e2642278c5a90b3113b63c486d889d716a42cc44e98e221f8c3b6876689cf29bc2b484a889cb1db43b88a84864b3b4c1928ed489c71e543c9830689bb235426e44cd9092133226ec8d3060d07de0fb8a6e89b720e453a44d3945228b4542427599d609d467644cf94d21f3425f42a3854629c2266c8cd12662442265c8d7060d131653882eb0555130e1558a708983165c53c44bf94d2249435544bd86da0da418244bb94de05ac2b0835c8923) (ReplayFast.packedGroup 6 0x123c2448a7310cf286433c486590261da2431c2e905c61cca430c1ff008e1d3242fcaab081121761308ab104c5169653785a5095116ae2d485ab0cf1205640a87688a5f149c566852e90b30c8c3974845868a1cba421c5a9011e100a278c4f114f121060fd81ff095d0b4e15d82d30e6520fe0b2872c907b07ec0ff830a8b5716ac539483b808e07fc0e94829858e209e0a481ce904b00fc0d78722903f25344a78306903b0524121481b94e21c443e28704902329c438f84ee81eb29a407a8aa701dd203e04980f0901b396c738480b9cb639b2224ce4f1c561122404ce091c31201e6f18dfa8f6f378c6fa47a59b7a374a1b0c3611b4d1e8e6c98da68d1f364c6d646898d1e1a223cbccf11a091e1e6788d0a884f109c66d4785998e336a3c1ccc719c1106e20d8cb88347068c64b478198fa325a3bfc1a31921111e63e8c90883b0f443d28dbe87a30d843d18da886c30d841e8841d088e356a1b0c3611b290f463bf83d10f2e34723bfc77f0f0e341a3bfc6fd0f0a33ca37ec4270f063372213c4270f023322213c41b0efe32ea20dc3f7084e329a1fbc1a30836324a1abc311002611c41ab41a387ee068c63f4039801e0034187805b097a00e2042c311019a023404246b3879e229445583c50cd91a063ba82150d6513b638e894906261bd437184ec8aef0c4c4a787930aed198649e86608cbf277432f465b94821bf22b8ca410cb511b652088b685ef28fc45a417585ee05d2197c32f0f6d0d361978c0f069a15c461143f7865e0fdc2368c108aa7154c34047b38aa61eca3d4c7a90f65201673c8e88900739dc74448019cf23a1a3ffce771d0d1ff672a8e668ff7395473247f99c4611aa3fbce031c291fd67008e148fe7380c70947ef9c02384a3f6cddb1be11fae6ee8dee8fd336cc6e447e79b6a37223f0cdb51b951f762218d9e8d1b1a346cf435f9a220d7a3eccd1306bd1e6e689879a8faf339c67d47cf99d233f23ddccc119a5002e0058cb28f73002c65847b7981e0fda197c7b7065e2f9a3dbcbe317f50d6e76e835a888b3b6c1ad44259dba3b8220acedb1dc10d4e1a98c9a877f0d4c64c400b86a6002c64e4355877e32021a9c7b7082a1114212835506a631223dbc3bf19091ed61df8c8286b73b7c1ad43259da20c92340cec10d011ece75f86808d973af436547b19d761b2a2a9ce970aa51ea674a85528d233a4c34846879d221a4233ace8f0ce911ae718846a889f38bc227453d9c5a14f43438e388a7b14f472247a59b4a1e8e1b08d9088873584221468d9ac6110a214cd5f0851107e6ae841e8d13356420e4361888e1a243468d5706c235a2346c68d1aed1a263448d8486bf34941af479b9a4e0d7a1fdcd2307f51abe69083fa87a7347c1e9468f9a360f42223c797088e1a3c68c86af1a591a3e3478d3a8f2f340c3c3ccef0f0b33643c1ccc50f0332dc3bfcca3084f323c20dc1a318f50fde610834c834715c40d184270836310460f83f68347068c6364571981a11b65f18bf6866b2dec19a43eb96f20cd21adc46d06b60fac775435b86b63bca236c46d0ae20fac774457186b63bc22a9c5711d56154c75045718ae23ad2348c6911d52154c74f46918ae23aca33ac6751d4e154c74e46758ae23ac2235c46b0d0e38f2235c53d1c91113e22786871c75113e29e8e46889311243438e36889314f47214443888611241b08d7088931a346bf44438d123632214c42908860d846b744438d1a35f2214c6891b15107e20f842906c235b2214c68d1af5107e3448d88883b107420f83611ad5107e3468d78883b1a246c3435f86be10743578d34883b1a3c6a143fb88d60fec3578d3287f71a3c6a043d3889e0f4c3578d3087a71a3c69f43d188920f443578d2e87a31a3c69e43bf877e110c1aa8c45083d0efe0d18c70869b0d34214841d07f6310a1a6c1a318dd0cd61e98675069a0f4419a83bf0d21123e2478a75129629ca3b9cea30ac63a923b8c94f0dc61e3c36c46279c4e116c714446988d229aa311c26b0c4d0c6e000839d00ca188c18d456b93aa15aa23cca790b9611e23b6c311014e02120a0c313034e05940a0476980022144418880c8ecf0c4404580848d3329d42e386988ecb0c4406380a70109186e3d88a708c2b09a40a7861b0c29194602386508aeb0c4c2ba4625862202ac04245fd8c4a29e22f9c15f0bf917c64cc899b0be617c21b9c37307051d8e17487e88ec329c415b82aa8ebf29e450c894d13fd121618984848a4b149453b475b88622b94219466f81a20c4405483d90cdd045e5358067006a045a3a8c435155e10ba3a6c1d11576074a088c111022914064aa850089d313a4537474b8f6a29c2062c3150189164e2c98a7889af135c53a47498eca29ba3a2c00110191d0619089e28e7f25c4539473d931a29d239dc99514e91ce64c78a748e6f262c53a45fb932629d2193c3270bf503c60788a688d571aac53446ad8d5a29a2399c7b714e11cc63d98a70894f24dc253417182da05c237cc16d14ce1be2397c00106351cb6189814088eb0c6423a470d862e1c32393c311010903ae0758a6881eb03d453440ed81da29a2077c0ef14d103ce0798a688e470c3c01c41f383e629ba1b3c00506cd136626c8a7489c3138453a44df89be29d22bfc3210afd07be0f78a6e80ef000c03b452d8a5a29da293c52714ed))) (q (ReplayFast.packedGroup 6 0x5241638242946f24944844a3588b2234a519c84d10f128862958198943f29c43c687c50dd9284e10b821b0659278e5388a130e661f1c4f189da859f0b3c1214a1b8796116450ac045072d28061748a0094070e4c2f285eb0b06280a509c2e9140229aa3e8c7d10f9a03ac0228a68941f27541d04a0d94e227ec26587190e6128160ae84ae940714dc0a4832d0582099c1264a01815a09624fec0b10281278e0218a6887270e4c2a247b980a616fe177835c872717bc2c1858d0b0e27f42f78a71072616fc3dc8199139516fe53883130b7e026c04b8a69097e1bb432086450e6229bc0ca89e293fb025c5348961095d133e5348641099d27a6408830693bf28bc4ef49e7828612ba4f2c945145e28224e5c2cb1395278e0ff874c93c31bb439982e903ed277e4c58a74939705244c345bf8f2a27ec04b86b714d10e4e2f785830b1a161c4e589df0a46145c42a83f507f217bc2c1858d0b0e278402385ef14e20e4c035803700d216fc3ea87b903a116fe4e889fb120e16fc3a649e192c212ba4efc09714d127760ab81d293b71f143e581d08b7f16942348a6b0b7e275e056810e93a314e437682e90951272e1fa83f9073a01940b9830b12c2025c534496194e227243c68145028209a40ae8a6f04921cb43908961059613d24e4ca710332050c39680bd02b629bc37687c70faa09224e0c9c1006618ec18544dd945e137450449c59b4637046e186a11b1e1e8a2a4c0490a920e524e0ca6b0236028c089447b88f629e210acc9f194208544dfc21d061526de23289b5815a10aa42fc3d50646217c28249b3839e03040e849b19092249448549ab8486030c12349a986520e724d3c11f02422a0a4d2c3d5068a21624d1c5ef0cf1265e020819b039d2586174826092770e4c573839a925b1004576840292570f5c477c5a908051fe622d846912211dfe18b830c8ee724ac4968a8488371dcc6458a6912762fd43bf8a6f0b3a256c20d43558ee632345378c7904060d5464a8ca887d70fac47746278c4e1fe2224c9610c4e112233ac3eb0ce914f6313853c8f6b1dcc3da468991f21a2220fc8f9083d10a647c84288fbb23e43ee43bf8ee60efa19ac77306a9068e19a877303450d4e3b9835287a31dcc47c833507a10d8619a877311f20d82213c773066a109a37ec773066a1bf220ec3350ee623e420e8dd2932b0cd43b9877e93271dcc19a841a87ef1dcc19a83f686571dcc19a832a8f77002c3dd47a987d61ea22a9c3eb0aa51ece1f587b28d230fac348468787d61a1a3fec9610ff91fee4b087fa889f189c227446b8c4e3894235499192c239424c7c9611ca52636496870a931705a4396476194e20b943b04987839e018c0ea47a1836606d4182479f8b3633da3cdc8ff0e01136e3d0879f06190d2653a830d10e220ac27e40f38692136a078c0f3152e03c20b3c56102ce0d720f7c1ef159a07da359cdb70d6636e2346c2e908e50fee47c862712c20fac66b859b0f0a33d43c38d0f07f61e6c214868d1b361fa46d7853f1b8a1fbc6ec87f91bd61fec6fe87ff1c1e1ea470f8325089e257c72985071cc21ec47398e830d0d166653c85cb0b31104e208841304b10cbe6ef8441065d261643889450af525fe4a288710e2925ee53881ab05c60aa24bcce831d0a178c7358e6e92ef29c417280cb054d25d62a2819d12e7149c57c8528876b0b1c07643b387660ed454149719266244a077ca6901de2a94079496f94ee15140c9852a92db05ac0fa496b864a1ec4283895e92d3211c425830689f7268427d8a7492cf15a453b47b98f9a025c534400b8ee61ee40058c8b0405002e1df800a92c329dc725848f1c991dce61e8157187d0fae3b98a76866b0fac026833492bf3b8c1ad495d94d2033c15d803d01d9256e3688c7892b327dc4f9873692af26cc4d8830c92a70d0421d875092a330740918c1a9297016c4a1c03d0e45014601d80510e450a8e53881ab05d60a8a4a0c0410e45245e2e98916927f02343b2434d8ed60c32197cde71bf2382a195c32f06560d3249ec093107924ee1f5804b066924e66cb8daa8407327c1018ca092533974737492394d602b40864921993e1dec650491d907210d248bc34509ad245605080c4920b327c3ba8ca09207120407746db8db61b62480c6d9060d23f66f588fb9bfa383a47ccd530662355247bc2e5054523d673088f39ce63a0a477c7a90d0e0c943d884150a0e1112475c2e514d523a66658cde8a5f14bc53b48e78cfe180a317c62f067d239653c88e38b52165245dc7cd117523862e9816b0d85223e5398871111d237e3e2889b0f79237648c89270a05236e2b185691119205e40b876891a71514024839491a30974561825e91930c1c44f833e918b1f1445dc7110f7922de2b1852891331e5444d889909c522d6390819d09dd22c653c85cb09e122b62778b170e6522a6319833e914f0b2c15a8732914709a40af885c91430194257489f8e3e1c74183489d8a5e29bc390852691230664182457b8af629d217cc2e3055909ce446889105f209ca44dc7190e2e0c1a44cc637067d06360a4818d0e59225613580a504b9224e18b84ae8aeb1c5c2ba488f94e61c3c38a88190dd20c3243fc9171246140a43ec94712920c1a43cc8130e8920564a388148417172c2ec8706840b081410584ae90e326744cf830c90d7) (q (ReplayFast.packedGroup 6 0x12416380ea94a716a42cf44df89ae054426f46bf94de1bcc4ea86bf16321d22467c8cb119e0c1a50ac1b5001a0dc401f8a1487cb00fc1ca411f823e04841f2848094a329d44a288710bf5293651785fc94930b9413685c3015a097a520c48b108928f6191839e942b0c1430487228e27194c3898a0d8c620cfa419c469006518a638986288d8b29a449286410d59188e460861d923e2422307c5d30c1d163651e89068a230e6456d839689e7144428584a88933085c10d8a8288ab02a43934393818e0324182406194e601840a4414382a61b1418540b588b6243203bc98f1cc101862c6814114de0e4c419814300c217bc2f285eb0b1e160c2c68587141a27e44fd8a4114e21e342f0826704da01dc24c80b50a22148c28c862308aa29c4189861c88ab29d426f84f309f22a0c1858455078e2852520c2c713cd283653886ed0f96025c1674635815a13a224cca710e221e342f0879506261cb44c5825514ea26644cd8a0d09ea1f8c3f2849908d228fc2184499921a126431a4a0d8f1a025c16747cb8f8a1f2c4f3c199026920ce1c980610b06163c41988c108b2025c20349cb8f9226e4385483393ce163c2c1806107260c4c50685ef14e2163c2c3858300c20e4c4e58832941b0c1c4278961121120ce36a8469075a24cc41c8431013620ca4f3c58f0b0601841c989610b61272e4fd891d12c3025c41c491d8b62242442784e28fab0ca4185463588b6025c2034393829216342c1814314d2163c2c385ef00c20e4c4fd891d0b1e161c2c685ef00c2160c0a189cb072627ec53986351316066231aca71062629d430ec81713ce138a26ecadb080d0e4e5398a7114d206644e5831302921cb4524861d08b6247c20589610726137230ec149148229a40a48a7103321cb40b683130f8e1f543e987cd0486026c5068169075a29d446684cb0c3a17c41808a4d14d51876534861d0c6a15140e74a0d941a0c4c40884cb075928360a08a6e87271f341c98a0d141129364178958949327b41d68a1714e2116c205896109ba1f34376814114dd2906376814114dd28ce53a856109ad277e53a856109bd13e627c89a114e9272e4e58148828716340a18149139729cc0cc8945131629d24e4c10d1566043a41cc45b1236101a419c0af0c0520be07987508aab21443a2882f10661d420a1c14314d20c4c51984cb00c2160c2c7891d028629a451980610bde29c42c1858d0b0e163c0a485550f9a29ac41c80b5033e280427a483994e21f34535872d13160e4c53a872d02da29c439c88390ea220d427186ed028229ba2aac1990e5a05b44e489f50aa927264e484dc923b0eb41bb845b08150e4e4fa83928aab05a42bd44e988622b8421744dd83321514194830b10c2272c520414389ba050c52680610b0e163c4998431015a29aa26eca4d14920c4c51984cb00c217bc53885e50bd6160c2c685870b1e05242aa84e90bc22944311872d131605b453a82550862277c26e8739123a138a311c0b50a46188c22d83ac94a30c4c2658a4f12360eb22aaca4f0626132c2aa83ac949f102c5538404949b0c4c51984cb08d21b54483890d10aa116c0a188d28c471cb4288839d00ca188a274c4e9143e1cb40d38a6e82871634526815d02861cb40cc4a4d862628cc26586d50662243422d890710aa29245268a49066205f2526c199009215140a9830b0d8a277439f40778f1a01da524c0610b06163c5248a1714e5292e0b28258923b20d448e4a4988b2025c20345a794e2226c2d34a3380c2161c2c7858d14650b0e0cb8189058629c2519c19902921cb40b68a33119a27cc0b48a750e7220e43a88a6a94670c4c4f34a2188b624220bec17d14e528160798347140729d439d8b130e71279e0c48a3f10a6241c23489db94d6219605684308fa3015408847b994e6285c4a2817c8c0302b453545f58f8e1a1435541358a8a04d22aac199123e29a4024854510510e4e376839289d3287c1c9c9fd14dd0b0e3e2889b0e6105fe3dc8a6e82fb1cfc588870e826b01240e740e986d6180203bc14504d21782030c0e90a32163450280e914060e4c00e801b0a2e146418985ef14e217942f5858300c214642f285eb00ee14642f785e50bd6161c5358a71026a1c4453782ef00a6156419689e7144104d61898a710f9a28342b1873109ea27e44fa82e9015a09640b6816902ca17ec5398a7514de13a43f288dd075901de0238a130e9901865348459008a276c09a871114660cb40be855502fe286c53a884914e6251453584810d3e1f4403b85f5141a01844328898826b29a4022845914de15641968135058603aa523c8350e8929162ac832c948728645044a05895e2814396814294831bb45374a3f870624cc51ec8530cf928ee2e7867c946729a409a82c301d5276e5388a13147207443c689db058a1bb4196855914dd288610281f693cf1c440b28a6e81d3280c1c985ef0bca17ac2c1858d0b0e288429180e8929b253451949e384c22ab412e41f394de07cc54f81f481d303a44f38a710f1a10ec3e389c90dda12bc537883d02ca278a4f3c9e7142629c43c689e314d2010c05881d314d629c43c68a1f147622b24f3c9e7140a1cb2074c1490e5a091412180bd01d20b2c257832d04361cb40b68a6b14e60f2c2bf8a3d13f227d44c58a75134215ea51ec5390dda28ee17486769473) (ReplayFast.packedGroup 6 0x338c3cf4b8b825e043a5c4c047076e1442074c04701d12e1e03b8e72970b214442983069707079c0ed887114e50f9622c83e4970329cc4ce870e912306844484b7f930e2df630a8b7696f71e5c344408581560f64042484f924a213c485471390a61c4a5bcc7b708912dde2fb830b012a092a5bac433156210d25b9c4af07ae10325b8ccc30b36332c52b4b6f85ca067415d80cb0bde0ab25b6c307119e1d125b5c5cb0d852da62fb826296bb2f845ae4b67999a337c586454b8b96152a57bc0ad15ed2d964ff8dae96c71f944e9800896c3172c1eb85a909822bec2784b5f8f121e2c183428388de0a0c1d94b5d98160caa5adc7cd09e92d660ce8b578a8a14a2592c4fd164a17ea2ffc1570bfd2d5653882b506b229c2096c12d078e11d25a9ca69023a2c824dac5d313692d461a385d3136d09de6db82771b712d3e0568aec969b0f4c67a8d088eff36dc3bf8db89697011c0e88b4980ce00d40874b4788b60eb25a2c3d506092d0e06e830a9683011c3a6803500ce2aba59fc0b704b12bb62158aed08590aae53882b505552c7658e8706967b011c56cca130e9923e625789530862028c18546af8806020420543d391f20f4a1afc8f90f9e33941af8cf70fba34343f486af0a7e27fc3f78daf079a37143ff8dd915b20faa344c8f90d112cee47c86ae8fb323e43ec4b3991f20d7a1e8c8f907a10d8647c8360883b23e420e4b33815a1d6c01984ae920729a44d98902963b2c743804b2d861612bc194840896530f54593c3390e5d2c8e05d80b903a924f62058407065224f22d0c5a10b462b7a26bca75068e1a6405f84d6864f168c1934b2194d2010c07a4b1794ee122429548f5817a0c2a03dc43500f610aa2eac5c70baa1c2217cc2b505f11fae6cb8db10ce21f846ec87eb1bd61fbc6fe83cd1c1e1ffc54c88f507d52c561ed83ac896f29e446084b6962329e446687068ecf0f8c054876689f7190c50c824289f313e427d830a891f123c53b46698a8e19a2587ca770a8a0674293427394de214c13948ab9b6e22ac6dc4b0d8b3633d244eca770a8a2272585c8530ca6223239eca750e6e2ccc39e4b09923621244884b059cfe3a042f18e5910152c0e16586aa9603116c48d88d295ff062c0c48a3e95fb0b9412f80bd04b12be627189e4922b024448a45dd94ee15140ce85dc95ef0b9412c4af594d60284172856d0106097a3b7c0a10edd28ce53a816b1465156e499855a95e705b44f14af184da099c541479184d2058c4f1478f8f1e1e441834aef87b61c1a575c85d04d2197247ccd17059634521a9c8f906a62b4c64a435386a632b2569cc9f194232345698c8a95cf373c1ed8dcc95cb207c48047038e062ccc2ff45818c861604384498b891a262a41cc91b08b620e40aa84028c5f213c31748e394f211c44714639834218e2571ca6908b2012434f435787260d5a570ca730e7e2c7c38a4adf840207f45414add861617dc04a807980fa29fc03c80c495b337ac7418dfd1ce6383c54c807695af31e43c08ca91956080c64584468c3b0cec30e48f791ee29c256ac4cb120d1af67058e0d0d7a37cc3db4acd8492296406e846e958b013419f4aab812e090a107c2491556092a103c207041e12ba560cceb051233b255fc4091556102a549c5b3064d0a9653882a5156e0aa23e7c7cf19ae338a531c5ef0c0e164a522ca73143217fa4c7c6ad051e1aaa3fec56714891fee1968a830b5e1012313c6270ff911ae23587fc883f11ac3fd43d387a6107a1dfc3bf195923e61a98cae8ffb263c3fe4443931e398a214c42911f2110c6d04a61885236724ffc4291b35113e710844e934b072c5494985930a29d24bfc97f14e5252e0678a608c7303244a543b58c6629a431c83b492eb25d453b4167834e059a40bc947102d227644e8a76929b29e450b894513fd20961b8882486af00341ab419180b20642456c36f091626923bfc8a504ee22ac3bf463791ae2532314c6370c5107be0f78a6e8dbf22b453846d98f121b7c38b86d8902b22fc40a48218662298c41047818f6a1e02407c80f14d12af653580a102252ae60b682e504c52ad65178700955f29ac08a8ab7021d2a361b58621064e2a3250eca1d0dfd2ab6245848d06092aa63c68678954b181c3974aa186262a2254dc4910e5d2a6670f844e95272a4c5394a958aa20c9a139c65304e52a4e43886e90e7d2a4637186d8951f0b8c0b28262951b0ecc1ce4a8b85ca11ca544c0d101a60c124a1ca6b02262a7c08a43cd8c4e1fea0c8c0c90322250a1e4c3c9079a2a0a543c3f7132616741018c8a9503247c486407980e601e412349919c1614f64c88e1b0a7926b64d68e7c825304a45354a7f8102027c123407d80fa020c123476f8042006417285f8869b1dbc1a649798ac229d248ac021003e00642fb891492bf307460d812914d520165398e571cba39d440287a9064a257c28387b112f21a1a1e6cdb7079a36e21e4cdb9079236da404cdb715d636e2224c809089129b653b854514d929f627a82e904bd29ee51b85b9909e16e2536c52b12de1c845374a6783ae2a740ea4a6582461aec5344a61946e29a252fcbe118160caa52eca6b05ca044a078c0f114d1296e0b9830a94b3090c03f824894af337c67a48f5931e23d213fc1ff03b109d613f82751505245624089148bef09a42fb4a5594d2)))) (q (q (ReplayFast.packedGroup 6 0x2e865348c49123e2422222ca75145e2e8220ac415088908b611681ce989f29c43c687c70dd922966c78c07175636dc6dc88a50f45313654486f6953b0ad45448a9c89d70f5c2754c4b8b3631e419a83531986333c66b8ce319ee325459d8b711726297c2234c4994ee2154623837714d1311e5a388d2988b0cac2234c439b5e31066e28ba6983330646f34c3f8b52025c1234c3d9cbe39bc74286870aa60c941ad8beb0cea3a0472b880a982f0f5c1968430974b2e7c1824b0992662c2208ac0a902291e0e6618ccb0f06305a50ac2c7047a04d249ecdff1c1d086664f82191941141e73f8506878f330c37e859b16f50f0657883c707810a0e141828107651f6601080a10bf11a063408c9e8c3b116449e4357802600541ab401183121872007c011001e2852214c7d908512ce659c84288fbb1f643ee442596721f72192c3250849105619284148fdb2e943f64ba9974a37b25d3cba51bd50efe1df8ba886a70d4c5d44b3b9a1e2cea5c9ccab174d2be64668af896c3212451b4a6394c629e22a6c54d14f128ce5198a7496b32e4c53c4b2996c229e24fecb5914ed26960f089a48ecf031c3b34797863e2ca20cdc0b713f9059e0b38a6e81c7027c0714039833600e2344c7970d111f46535811d0fa1022e0458764866f0c1419b872e98770b2c15d87308edb023c3b642f9831e0be261cc095018930de3e987c30a052f561e68e0f17a92e76535812917392f260a48a66946328c45e44c3585d20b942774c3399ea1e1a618ccd716cd0f061e085f68beb17d45344c2f8c2a16a456e4c2d8b962f1a615c20d060d0aa653882b5055130a64d380f4984f1fbc6fe83cd1c1e2a641f5ce6914ea29cc72b85e307d51e5e213859b0f2d3096343850696a70a6c12c48fd974a23f454c430996a612ba162c2c505c20c2254bc1d5152e074a1aac355174d2b5e56b8ba69757370c5d54c199b2e306203dc07b08691b2e60e812f1835141e2a98675064a1b2c212850706b518760d2861c8073034c01c4a9d85d60ab2098cc1b02622a72602cc0514d5300e6018688979f023422a43618ce60d824e4c9c914d52ed65e78a6a84f309e45da4c2394ea2674415873a939302b417789c8873301041cc41db83d6076c0f3834897a707f45e94c21888639ca60fc04d0d550ef634b83bc914b22941e28689175e300e5f78796960b241435948ab9b6e36e44558b04846708cc35549c598f229bc6468203180520265d58809138930666d58c0685570b941554c178b3633d260ac5830485304e01e830486bf16741af4c119a1a2cea607c45b0d3d01ee03d8a5b80d6296a606cca9174d30261d889a897ff0f8c5ff454d8b521532340c6811941301e6e08baa980b0bbc1c843c187822bc2601c4470b392446234891086bf33341af476194e2032c3b04c0187620d9a5ffc0a908552ff6095810e97f705943614245848a2aec1234bf98b3a33325fbc83d0e990d2e31d842b01e60d2a5f8c8d10c7617da5f7c59d0f092fb62578656871b0e3c1c681d097d71b2c2834be99b3236aa5f3c53d1b2e382c6d58df917cb37045d58de697c7261c1854be18de626125efc0410e992f7615a818f14cd2f6e1a18a88975f327c6508215062a2eba5eccdf91321195e21a8431067a195a1e9cd0907a52f5e0568afc97ab2a643ff80771ce63a0c343896a953b04cc54148f3873a2a741cd43eb8ffe01dc47983ea89f339ec27c8e7c94830f845204bd3858a07424a1c0a31285209602c80c910492f462b8864a979f02b44e447a594d611a44998113090201a40a5842c8c9b032c15b86f68c5f1934317436186c20ee43d24bcd8f461e925e5c9c914d52f263f28008978f228c32e4bc581420c2a5e0c53f17812f0e3078a8897831fbc1e64bb399162ecc5374233846612725dfc63b0bf12ef648f86aa976726545d94bbb8ca60cfa5dcc69112d52ede148830c976b09f41854bb38b3a256c5434775862a20f2374ca7303960784374897e8d7f29bc3ba86be97632bc442e4baf8eea1dec186498b8292262a583c2cb0f9a255a144cceb051233b220ecb07083a12725cfc03b173d2eb65448a6a960b22941864ac58ca62b12573ca751cd239bc58247b18f62141a3f5c2cb056a1cc22dacae70b6a1faa543ccb517c22a1a1afcae70b6a0d7a402c5b510090fee57385b507f5106e5f08cb508350fae2da83ea8f4b2b9c3d247ed95ce1fb229fcae70a7d068e5f081a286c32f8465a8360884f2f8465a84268dfb2f8465a86fc932b2f844ca499397c232d44c943f797c20fda195cbe10655167665a859c8f7732d43dd400b996a002c6608cd4864b16d419245078b6a141a5d5cae71bad2ea665a8cbe974f32d465e4ba595ce37625d1c2c103fa07525d0c8370e752e7e0278722964b29d4379899f164900e60208038973b0284087441d88b60e521e8ccb515ce2f841e887a5172210724b5c5b50f6625aa4abc14f14ce037412444f989f20c544ab4b9b8c86025c4964b99812e13ea519c5d314652e5e65a8be1132a167410147878f0e0f4a554ca7914322aa25cac69706b92e4e37f8b3515dd038e0bb80e3061501a6043806914b5118e23183fe943b29e44608a1c972320246d146a399ca1a8a103c205040e0cb2583c49d160e125a146ca790e121c2c27f4289851a0a241854b8f94ee15142974b8d99ae) (q (ReplayFast.packedGroup 6 0x25640b686f5140227a2071cafb0bde29c42c1858f184a005c19185eb0bca161c13d8a4f14de081c0c98a3510920c6c4f989f70e5e0d1459380f30f1a0c0457d85ef14e2160c2c78c25002e0c8c2f585e50b0e09ec5278a6f03260004593831b11b210fc21e889b14da142c20780430616038c53543018e6213bc3e287c90f7e0ba418082e9032610e42c385e50bd6158c2ac840f12b2010c0b68270860307d40b687370e720c04539850310fe1062422c1570dd6075220cc9311215103e2858bd30ff909ee18d88d90e5e29c4593878d000229a462785a704f629c43c68a690f8e1ccc1748c4f068a03cc2078419087221145348c4f14de29c43e3878d0c2e319a422c7fb095d09ee202840b0136116c04a827a8ff729bc0c98a6b0cee014c5fe87fc8c2f006c538873305d229b42b1855912b205b4138431b94e21cbc3c686170d5e102c20c831b0c2e025c201431b94d2313c3e383ad14de1ccc49282e90a8a0c6c0af82588c33064c45a8a6e8c2f116c1d6438594320a02162c78d060e207c3718900850323344f2413994e21e343e389d081c7064c41e852b152e15643fe80c3134e0b1200bc323184a163c2c38afb01c6005c1d688cd08760ce43a88a6a81c717bc53880e3012e29a404a809b0002163c2c38afb0c3204e43fd845b124a15141ca8065063601341c28a7105021e543c984e3170a194c464438594de064c1c2861705d217ca3fdc0f314d200041d689f711b227cc4fd85a7068a09ec3008cc88c33163c57d836f0e5d005e00b801508b62afc0a68a9a8c2f1b7c4538616870b27ec3ca8793147e1634234860117e10a0637682cb185d09ee537883d03261514430874d06160134581861881c730942c785830b0e17bc57d824504f6160c1228c250b1e161c2f785e50bd62bec071427b8646100c655840508b6005c00080150a8a124422c872f14d203cc0a683ad13ee23644f989fb0b4e22b420c8cc914de064c41e88610e9a0c2c0268b03135505ee53781930ad23222071c017000200542a284910646137465a872f080605340bd80f308b6116453480e3070a0eb413d89f713e627ec2d3884508323324537819317ed038e1918017002a124439780f3029a151400083ad04f627dc4f989fb0b4e211420c8cc914de064c430883d0616038c14087fb0ab215fa664ca7514e2275444f873709de0ba46584c258646309250fca710f1a1bb450f82cb1365331e2b0896e998b29ac05682ef192e2702660c6f5120132fe64b830a984b005c00a849111820ddc5348b0107592b9e7348e5f1cde2b9c7428c24997b230448d83ac997729bc2b4805f17a932e616587c715c532de2e589b6810f29dc2f78b0e81030204039843080eb021c03a843089bb13742024cb5813e13746554cb38f6a29bc6468c9518e132c60b68258995f007c00c80a3095e10c2656ca690d0a247c24e4cab813e01fc2024ca987aa0d143a84ca7887e028c08d80c4994b29ac051875b010e043a618cb5d0f6a32546068c30936b0d144da4ca39d0625ae343896a8f1729e446086788e8719044de87428c071e2c30146d794de228c2b486d702ca015c42e84af0bee0ca455f4c9d8a6e14a2159c2b30e7d250e535811b1285326e5358c0b12a22652345c68b0c0521e64188878801b00342388c99811e1c9a64bc15f0d85030605c80c103e5324e2ec80ad0c752c4653c8a2f162132461ed843b149d323e2188469111932260ff80570b49239653c85ef11c925de53882b712ed321e5348097058e2b8a37ecb5d0f6a325460684470b3a1e0c66186fd0b361e1a642c7a10c99320653c8a171901320e271820a8c9305ac3244c81903e19e263fc7cd0e6131f64a28a7498f7138c33c4c778a7e1fba63ac5f718e516f62de826d04bd0a0e1d883b7050518e60af830a850f18e41824283850e0a0a5eac2ef0dad2e760b6873c896f29e43c684b688c7174423140798bee01e4185412f94d62e740974a4d8f9a1cc24efca7502d6277a3fbc1590fed121e17784868fef051c26c46719b2e19c46d88ba70fc237f43f687f717a922f653c88bd14990a2e0d5870481bf0bbc25d40bf817e037c0f9428785160a1c1854c7382be0992638c2031819135e53a85c709ad2ed6535805f05de2ed24d6ce8d0d0d02464d68e7a80f3024403c4c6f82aa17da2e2c5c5150531b62e584c098d717142314b5783262d5a47ec3eb13fe23f252bc7c516be1cc2378cccb14ae0f4a1b1c54506c51b6e37886da976b29ac2328bb4944b1bfc59b867884c328943718a910d0a1f1c0b6847d04c131a6150873098cf1f1c3984c6599ea2cea631c14f0615318644f88a8988727fc62148fd9b5e23f25e8cbd10779317e562874c825f04bc18545638ac629da62ec6a11b1d316e2f788c114f10e6607984fc86db0db41cc455d94ee1244587435b94ea1c7c44f84a10ab90c96192835a826304c460e424d82920932454c6531151113e705844e98b30f5c47241418292050228dc51b12360eb262bca611b5d23f66e288fc98a3181c2cf4c47892a181c23b8454974313b41834901913e24024c5c19913152d562d48ab787ae175a432c5cb10c90aa6538819d16aa2adc154451b94ee311c28d8ba1009215144148c5098ab172c5fd4c5395fe2be2628c4910ece29aa623ca77188e2e8208aca6b018e0452624c2b51899) (ReplayFast.packedGroup 6 0x3042508c670102064c198858f0b0617942f58545065229cc50c80f1087e081c09c8559065a001c0718a6f14e21e3446b85a70321038e3b483ad01c60c1c493891914560a7c281873e81e314e41748a75105e137407884cb055e025408f895881e312843b485a7192e02540784233828e1d420c8c86118c62e8a08fc83d095503c6430830a81df23041bb40c18f8e064c3c688d911ce19fc0578545065229cc50c825f08fa055c375883b0bf10206537819301d6005c2c7858715f60164040831111b20c140308caf029211a43968545120e07940784081802e03ac53780590056163c2c3808110a603bc040801714de016401580050b1e160c2c388530c4629bc54f80530652325c060825e81df29a40138161060a10c4030846901fe042404980ef121503c642a852a81df116c07840c1861601fe03f8cb48103005c0758a6f00b200ac54f8115000a17bc2c785830b0e17942f58afb01de02040f28258810329c43e3878d18ce29d42508a6f00a6016434b81930662020446088d713e6132c2d38313055e0a7c182857b004e047c299854514da2e0c5398a4510aa0de41bd89991216129449389191386271c23688b3049e08d424b809b09ba081c06084ae8103064c1bb83ad08b61514194869b08d2020465f40c18182074a08fca6f00a611a4657863b192e0c2a077c01701d600ac2c7858714d2009c0b083050862018407f81090126116407840eb8bde29c457d80eb14de24cc466878d120e21546638a75070a29ca075ca6b119a17bc53883ad189e047c3c680ef1036064446685ef14e20eb422d8c4f14d201243c680ef1036005c2c38ab307260b4c075806113ce01fc05889e28323116c53480490a8a1e341698373116a054c481411f9266233436a40ef9266233436a85ef189e29a4024801714e229ac1748b1903220e4c46683ad08b603bc2f78a71189e29ac17488cd075a116c534878d023e29d41c28a72823f01242a280050bde29c43c685870bca17ac57d8a730caa0e14240811f028e054c28b84e0832329a446685ef14e21e342c38061075a046c050845b04be096403f80b101e21f2c63441598902005c030830b07262c8208ac27b0bde29c43c68115070a29ca08aca6b000a2bec53a855f0d32056426b83470322163c2c385e50bd6119408f8115014610fc21b411588ca005c030830b0466015408a427b8322005c2c7858714d611940138caf00c208ca040c43f0102101a119c375050d06462f78afb032229a2104c56906d625ba0c8cc4f14de15a41b5896e81c7286440f8a088057028c054827a800b00ac2f78005189e29a42c7858308b2038c049843f0819038e0308491004e29aa015c5ef000a313c5348a35109217bc0158a6b000a313c534858f0b06038c5278b01161224444324161804e10fc13d40e3802e17bc6278a69004e2244538878d0bca17ac21f843d00c20e4c182803d173e12bc3768a1f059614dc614402b8bde00146278a6914e21e3400b858f0b06161c2f285eb1182235c46c8a4f113e10fc21e8a6b00c2009c1c98891060a0c3c01e8b9f095e00ac500881b0e0a0b2c07a89b30a6e269a015c16d058a29ca002c005118200ac1bb8a6916020eb2015c00511822154535837714d2005c2c785870056038c1c98ab302de0e0c030846901022952071c02b000a230442a8a6b06ee29a4537858f0b0e325c17780ad01c6012449d87a502dd038e48d8b0912223312015c00511822d1a013c0a906ad001653781930bde005c2c785830b0e038c42a8517000a009c0158a710f1a1f1c39982e910aa0e0c537845b121629ac2348677195e325c185402b8d5e018441e81390056210c18240278bde161c2c1858f14de038c28b850f0326005c5348a4f108210fc030816113ee009c04b840282c329bc42a838314d60e4c04b84030ff23312013ca69154e29ac5348a71072607cc22a816d060a0c3c01384cb0db21d32002c191000a29c43c68c670f8e0e0c21d8a4f02c2254c535419194d210ec52740e394de17bc538878d0b1e160c071800503222bec66341918322163c2c1843b149d06465348c670f8e10ec0b040e38bde161c0c88a6914d6038c538878d0412325c537420994de17bc2c7858303261514020820911ae23642d38861081d08261d68b47124a0e520b0c4050816026c22d86ab046612741d6820913ee27cc4f684cb055e0a7c2bd879d057e2eda071cafb0bde17ac2f285870b1e005c53780e3032229a45358a710f1a1f1c29c82e918ce064c180831b0a6611a46578061060a02a45ff843101e610e40b087fb0c2e0c2a18dc19114d20c0446b85ef14e21e3446c85a70b06163c53781930a8a106407185ef14de0644534830111ae29c43c688d90b4e319c57d8a6d0ab2331c2a285eb0bca161c2c1858f002e29ac3e38193003e07ec030830506360d14228808f080a1154196861701e62ffc08489e105822c8a20cc861081f12bc185809508090d1620183950136307a18dc45b10850c062c1858f002e0eb422d86af00c2210c182419194de005c2c78583149e10fc0308a6b072606445e7830481c717bc538878d06022bec071430194ea0e14539427b80c20c1200bc323002e29d41b78a4081c729bc2b0896e802f0dbc57d85ef0b0e160c2c78c25002e0c8c538878d00021cbc07983450636236407189d514d6))) (q (q (ReplayFast.packedGroup 6 0x1e341618a5685c32fec54442d3942e1e2a160ca77034e125429242bf954a0c12046c08d0ec90a4e53c840908020f6c32182590bb2281a143c459008a2cb213dc6eb14321c52127c095048908ce370848483a7190c2d48708837b0ad430a41b988d2242a0c0cafd0615058660686d115ad05660ce872114e104e62d489aa823f204c52340d788b60e741cf892501ae29a208ac0f3106e10ba089c14b13510416535812108c2044a078c94514e503ae53a89d50e7902be23489330861027e057847d11a1020604d8097099d018605688d0809f1e34521402784d231ca00bc05d0062043a002ca73000a163c2c185ef14e217942f58545009e020401388550c46027c12284dd002e32d421d87cd160e2cf41854017809e17bc01388550c460dcc1b88517010229ac2a28005002e163c2c185870bca17ac12284dd196a10ec030830501d61bb44fd8b47120e24b4234833106f62ffc079843b14e21bb44fc874509c617dc3898ad881d729bc07582ef0ced027e047809500c21242013c04f01de03c42c18005004e091404f80810bde013c2c785e50bd62bec26e8403195611440c0845b075a151446b88d913f6169c376843b14de14ac0c8857881e3160c0028027013e02042f78a71009e15142c785e50bd62bec3e68b0701e21514460851b0a5503c626e8b3d095d009e04f80810bde013c53580270a8a005c2c785870bca17ac047809500c20c140208511072a116c1fa80f102961d4446683ac81e3010404a8a710a8a03a44f180f102021d343e68711015a29f2080c06b0b99027e040804f14d6009c2a280170b1e161c2f285eb0bde0cc404f808f15b602541fc8061060a01041cb80e913c603c4080830f14e21f3437286ed099627e42aa84e282031d3405d8142813f00142c185e50bd609140748583000a0914027858f013e011c2fb815501de1372078ca6f015a2342074c26901d103ae537830b107a02f40f9409f804e151428840818bde29c453580270a8a001400b85830b0e17942f58afb11220664291851914da029c040809f00da091407581bd03723052075c51101d309ac1e083c307960c2a04fc0a7001902060a7826904920b2c53e404f990e29aa01dc5450032006c074402b88b612bc26e840b012a1f52013c8490b0600140138a3714d20b1c04b89ab187e163c48489611072027c0ac8a6a804f29ac0138331119a163c0158925121611a401d843b10c900ee2c388c10b1e23340138331005624942f7890b08d232bc03088d913f6235c2d38005002e160c2f2803b05960b1c55d88a70dda0ba45378193107a013c537883d03260b0411184050ffa19dc075404f848a026c04786ab060a191402c84f303a500ee0138331005624944858469000a03c461785870b1e23346578061002e023c182830f112223642f789fb11ae169c4fb85e50bd600ec027808114262192040c1d70e9a055c11485370a1e1c8c0408a6f09e60b840828c1681e323044668027066200ac46c85ef14e227ec46b85870b1e24944858469195e00142c185e50bd630544d5892b080a055c1858a1301e2064c537889f116a28040b68c6115c903c62f785a7071903ae47a81f2810329c4579890080572304002858f0b0629a41638097187e32444d58cab02b1009e46688c113da27dc00280170b1e160c2c38a6b004e29ac4668005002e163c2c185870bde17ac2998469195e0184015808111b229c44fd88d70b4e2334376889f18c20b2c27780ad10ca0ba4500868d0b7a10e40b6826715ca18140ab80ea81032384537402b9cae03c42f78a710a6624c449b846911b227ec46b85a70d42368c6058a6b119a27b44f989f7002e163c2c385e502021c3c570857b0a8e055c0b6829309960c3c630802b14de10c40c98ba310821ff40f9402794d20b1c04b80810ece28e44d585ff11220c141c98547137a00f4013830904663242080ca750bc6233446084411be6377c0028cc306561ed41a98ccf11b217bc53889fb11ae169c56b8b8d0f761f3c67f8c1108521fa429f87ef1c2e0f3473487ff18f2005c61b899d133e1bb43398a6f191a271410187831d1a0f4c5308daf1b8a2e9c6fe8e0f153201dc7398e830d0e154c1928beb0cea39fc7378e5d0a7a0cbc6038dab1b320f1c5f98825023d03c653588cd13f627cc46c88d713ee163c2c385ef15f608245378b51136e02b40798cc881d7090c0478891060a01040e74081858e2aaa013ca69136603c2002c027000a29aa013ca6b004e23845374027804e0204535402794d600162f78c4f14d2012400283290a8a005c013889114e21e343768a1f059632e4049815881831bac522408194de064c0758115000a17bc538878d002e163c2c185870bca17ac04080c1061e0b0c429802b023e29a463387c70a721514077820d0202005c07580c1061e214c08f8a6901de163c2c18061087e025426e4101860a05841fc83f1087e081c09c89e10a2e1564196824f0d7204ac0808234849f03bc53a8533094a199464b8b2c82c3064c3a8882f0862051c23488db0272058426e4235964612ba0b0c0891079047e015858f0b06161c0138161060a10c403084690126242c0b7845b080d030653780170b0e03045348027104a0c140cd86c281e3120407a40e389420c1c2658768818317bc53880ef14ea161c00280eb14de1e343e3853905d2) (ReplayFast.packedGroup 6 0x181c53c8aab155a14ec539829907b61d4431e843d08722bdc0b680b709ee1cf409e8a89133204dc27f8007015a10ac2fc846709e52aae4608a808e77172c57b44c7891e158c263873a954f2e5c1fd4aa597122fb2551c4af06523002550c91909fd2a7e31e8bc6953b115c5784a5386d629da2dac5c714a50fae15083eb14f20f5c23d43eb953a29dc1f58a6f153e27542da836f10aa173c5858a6b154219f22dac2a1053a149c53b8544879f335c5b38b3b13fe36bc3f0859b1cd2395c5398ddf08822d5429f8eb70fde16d41e687870e4e1e146db8db919860f141e7878d14322a5c2fc4a9f94ee29d414c88ad13f2183c5448a6a9033267c37984f686cb29cc4a2881906ca2e040ab84fa953b0a842ee43eb85420a741f58a770ad2149254dcc5914f121661a18858952f17642e5870883eb057c0fd81f4948f09ac42e43eb87d629a40658a6a8e4f3adc48d872693c3173c07143eb94d62d7429d80ad01a2034c70b87b506a6002c7468da31be6395c53982a1053a0a6466b88e114ea278429980ef128a363c6ef85250882158c1f582a116a90fae75b8a470bb21cec39e899f0796330c2cd84b3199e1f5c3598ce319ee1f743f4853f0fde0f341f58a991c1e37f45d38dc51b5e27fc59d8b7119662c2c37a84ab15a9291e57b81650ab9278653c89e108f114ee54b8a79148e0a842e5853a952f0a845238a7706e62c3a536c04703fe074206ec0c301ba075252cc697097629da52bc4e30b1d00ee30a854500763024185455b924a156a52aca75128a308a526c9330a65292e2d98a94831b05940c648cf860e16e4467450f94b2143c1244a4794d629dc24780d301a2181c5568a7914ea290c5888795147d2916011801f029e20f45ee4a4394f21e4c5884a4192162cbc4844427884e166c3c34309952213b418444b384d212ca1d8c3b1076e2b7237ec2030df916062ec8580827b04f4017830489bb12bc26e4a3194de12bc1bc80530ace081c0f7452d8ac614b2512ca6b00a62e2a50fc4cb146d035e14a87a70f1a2074566809b01ae1aaa20ec7fb0839015e53781ff00ad09fe023827e940f18c402681ce8c370ba4171861a93f302b453549f7970a24cc4464969860e25a437749e98a8a0dac5c4431b81260c6a180c8d711b229c444d830093cb001441649e182ca2daa4e9ca1914e527461988a7310e2251439f44b982da0594182831111360c1c25084b8938f123c3b28a74928315140fd874c91fb39cc4008ca2915f23044a647cb80821f2c0a181d0835f29bc0d7805901bd1de66ef84410ce1117622e8454886f0f5c2578436855329c42f782a8834306841b8894089ab39a426a8e6a8af329e44a28aa884b722bc3bc857883eb29bc0fa8aa303ed020e041825a885f0d0421d842e813b027453c48cf919e047a393cb3b11f904e604b81388d330f5c33c409d903e286434c40898112027439349c380a60cca367c4670d9d26ee2ac856715051e0e0a5857e830317643c18caf0301264e3ad8e6892ef02b45b4496d94f22304640496590aa21244b0c5450092054a2c1c6430b061c224a3c64f067d246e66b8b669223055c5cc490390a618c43898b95067d23d60c58189147d03060608a7291d714f445ac4411c1522a60528c388ec329c44bb8acf0ec1223e44488830e7501d653585cb015a0bbc31d810f00ea0c2a43fc129018921e62ec85c70e7920ee49b89b090730ad4156482d94ee1584244852c90531e343e38862903706b40d2815715ca29ca407ca6f0ac225b23fec0f3106e2dd23fdc04d092d1fe62e5820b0fbf132c53c45c587a22de22ddc5bb0b891f562e586568f9701044d947c98dea03aa086c69711d60432242c18b09090fc60de83f0877f0efc64f8353066a31e45688ca0877701341dd42618f1209821bdc37b14dd1efe0c78a9c883b107453447a5932630c23c5ca4d14e110c63e6843084f709ec5394783945e324a3b2ccc714ed037e06f8a6e8e8b251c43c411f928e047a39ccbd514dd1cde63f8a708e4331b453c470b98ce29c2377c71f11511b765ab8a7686c70dac1b144eb89d629e2357c9d314611a6e2a28a768a7729e429d85928d3329e43848b310cf10dd61ba8a708d1b281c53c408d87be0232345c093194d08261048a7682c305846594095812a1372341cab514f119ee00e8019042919de011801f042919962e9842c8cab0124414464585d2096231ec32908762afa31cc8d911cd03b602580ec8c2f190c50c8097147117fe2658c828b9b17442e18ade8b2f21c4186882d1405163e33d868a856729d4539899f056617ea2c3ca73128a286444744d79376284426b4579939a1d022aaca7914ee289433c8a75091e165a29bc9451569146e63d8a788a1f07d41bc8b428a170b8c52544f38c420192270ca2514f1135e3ef870a895721545c7431d863a2c9a252c0970806101c4d5815500f1127637786dd1201121653a86f5198225942fd446d9cfe3adc5dc44558a862a4a121c08f048510c6165897a88330abc615440f82da29421f8c2b517122b721e5c78d14321c220b9c329135205cc55f43c796d203a44d443c38646100a02bc05709510f0608d880e871b1514288437b8b4a07d402b863886f307d401a835c86eb13d458d84ee86af1f1c356849d0c7a1a0c4384345812a0c6e21f8406861305b41ae430194e2)) (q (ReplayFast.packedGroup 6 0x332c66b88a30dae302c66f86b31b462a9a067ca8914d5018e23089ba80530fac0848a73091a25140038a7710620a8414e8299052a033c46c889b020200a4198813702fa09ec5348adb06520b842998a6f0626059433e8b85120618c419f8a6b0ace142434b835d03ee21744bb80e900c50b865448a6a805300a40658a6a84f729cc14a860901662e62014c10102120fac24680cf11b20f6c5398a7714de0a8414e8299052a29a429980290a8e14a42b385590a4e25143c9857502da21741ae8af101d211441ce4029891a29a42998d8f17e6042400383eb1062236444d83db0a7603342208ddf191a0efc0058a5f196633443e78a731d1a385c4a28a771056178c5378df31cae0a7414c827b1986166c5c687dd05c2149c37086db19ae00a438a867316e239a44f68b3b1d6e27fc33887870f0a302c5cb4527891a29a42998d8f17e6042400383eb1062226c29d80cd0882377c64683bf0016297c6598cd10f9e3a3470b8a77105629bc6f982a1053a0a6433e8b85061e18c44858a6b18160cfc22d80d110e6221c52c8abf0c0e36e46d183fb172e19cc365889285c329cc3c989f113d600a42bd817d0e2a208437388230cb61be2080c2a114de2e3a067c3eb14e612344a2800710620a84483885309c616ac067848d07d629cc4a280071062241c42984e304160c8c17040cf819e03342468b4714e6001c1f58831120e214c271894504161b544868a7714de03cc14c82e1114604fc535802b0202142403242e194de0b8453540cf94de12aa066c3eb021229cc2468945000e29dc4188a6f01e60a8414e8a17155605bc4608a6910aa214c06780cd09c6146c504860712fa149c3dc86690662055c41f8477057d0bde3038b548213042453782a1030d042664683bf001629bc1018c79066a32546068cd10f9e29ac0658bf316ba271466686a314e612341f5810912362cec214853b14d22aac2208ddf1c2e001c6f98e5705420a7414c82951b4626c46c789ff1b5e1f8429f87ef079a29dc4508e8d05ee0f6c48388e110da36e439342f79d6e110405689450bc603cc6f9880f105e2dd473485d901fa19c41e58c0b18360bda450c841109d225e0ff80470c5904265358a6f000e03cc29d829d05320a542e583d70ea2042421d8841087e1b4c18580470c5a29da427c5450c5a037402384ae901f29bc2e9880f1082045237ec32311a5192648f84ff8d0a1ad2246cb2914ed0fae14c829d000e03cc53b8a7514de28cc014ca6f0c9201bc55680290975001e53b800714ea0fac246848b151229aa1fdce57199a1a8c3ee87270fd22f021e2c0dd17c50d9e3e9898c830f061c53b40dd81ba2c8c42e42f7991a29bc63c86fc800f001c535420589fe2a145058a08830f15a41b586dc800f3a3453b83eb091e14ec6f98a7305420a7414c82950196034c0688a6917e6181c5568a79000e17641b3813b15120c4c05b818707d6001c5398a7701a603442ec8aad01d629cc1f580d314ee0344003848f0c0e29e41b3813b151202dc18980cb14d20a6458983fb09e629dc585833d12ee27a20c3ca6f040a158c28484c7030e15a439e899f1332267442e86f90a6613cc37d885305ee0d7448588db112e03a448c864f1165081653c8aab0882377c70b85331b1e08121b3ca7307d629dc06980d1155a001c2ec83c501d6032c5398a7701a60fac068860714f2001c14a8299054229a455683c506ce27f437a8b1314ee034c1f580d10c0e29e442a8ad514a62c2a3cfc46f075d13ce33e842b835217fa1b3c5d9091e280c4d080ad0ac6142428a81870e7a05b437a8ab9148e0fec134835d01d2144402384af06cd0fee31b884f0bfd0d9e185832906cd0f165398a7701a60fac06880070bb2032c5348aad05420a7414c829514de10ac2b185090a2a159c2ac873d02da14cc1ae83c5148e228c42e80e915e226a451883fb061510ae53b80d307d603443038a79000e032c5f9853b14d22aac2208ddf155a385c7468df305420a7414c85331b1e081409e89fc87f7118409643c58ab2159c2288bb086bb115c549420594e629e424785d90796330c5ae87b506a6333c6598b8d00161f3c3ee8c8d14de395c05b835d06f2017c07d8da31816306c5cb891b167627fc6d787e10a7e1fbc1e687271b6e36e41e28976800f29dc1f580070ac6032c53489d50a66040409d8a89016e2bda003cc0b07d6032c53484f3151204ec29980cb14d229dc06983eb01a2181c53c8aad091e14ec5398299040a1e3450c8aa90f8e2bdc1ed88d9015a05b43a88afd04be13dc257800304de21c415c86e3000e2e1448542059b1e032c5348a7701a60fac068860714f22aac75b8aad17e63a3429d8e5714e60a7414c820508b6001c4838af71492215405680b715fa2bb412f8a8908ce1184133813710be18844504205955611046ef8e17121a242c1ed88d90ea210f421d8439040a05b457b420596ba1ed41a9800b1986333c3e78e690bc637cc27b899f133a19cc66b81a3136e02b467181611b462bf421585f904be1e7c6658b850d66119c1338cdf0aee18841fd886117650406537853b05321b3c068829d02120d7425481ed016e04f45448101027e1d42080c43d087610e421f8205040e0404257862108ae018e03183968213040c0848aec89e702dc57b4007819629a448c892708b629dc06983eb01a2) (ReplayFast.packedGroup 6 0x40602a896714de00a453481010f2a1e4c4b4410180aa29cc2478a6b14ee034c06886070a7602b4284829d05320a5406e800708d20b4c5a584af02022a2409e80b304da16041c581ce805329dc00081a9035a123c0678a7514e60a54003816111ae092c40985b90c6e26f44a5802914f629a2125c05514ee2ba406788d714e629d440b8b47074623ca014c08504f62424014860712fa1e6a0b0c05514ee15a464583bf001629bc2848ae91d1a335c2b1848f14e6033c53a85e31cd2395c00384690a7637cc14e8295053231e406e824b14e6285c4638161000204f4535424b94be235c56b844719a22e343e7824b11ae00040d481ad052a0dec05989e714f629a21bdc60914f629a2125cd8f17121f74257824b1d6e15e46618b711896166c4ff837b1c2e1de43c387850b3a327c65086c90eee22144988b15126e106c49384f286f712bc5f68b7502c20cf43218adc849716443ea4161891e17642c4868c827b0a640568b3f1511015602a80d114d504b63e187d315090156096805502762a24535412d94ee0dac05b8055067a001c14e82990542217423185290a6a150457885f708d2114421c812d14d501a62ec8af680ab29ac70b824b0bb2123c2c48a730796166c66b8a5f0f6a0d4c6618ccf19c633dc3dd87d7019e29d4335853b156217442e18eb70bc639a472b800708d237cc14e829505320a840658a6917e6015455885d908d205b405b8a89027a04fc1a78b75087e0ff4537837b00be228c52d83ae80ab291c42e826904ce01a418980b30a06015402f80fb095e322c60d8c0b086632545d983db04da058448d87850d1a1e5459d87870c8613ec53d842914c20fbc1f48d8f0ef211bc7458475151901a642e826908d22a2409e813f069e2dd45b4805500d22aba281c00708d211bc52983ae80d301a41d743fd910a03aa125c53b14d62bdc4db80b7027e2a22124c43b095e2bac2fb80b904920ff412544f394ea140c2db40cf819e0a741508a7706d6157c2b940cf819e29aa275c83516d9106e6058a6b14d2254420d4327906e2754585404f928a013a15ec2bd0bce154419344ad87be210a24ec7e10fce2e446d7448d96ba111a21aca770a8a20b2073c0e70665104653b85450a550fee49989b087d729bc0b585be87a72c341e943e58be20d5a1e7c14702aa10d21aecc9518190c860c581a5035a1e4c24e42e786de1cba170c94516210b761b883e485b328642e98a75128a2a5a136c5d907b6162c5ac42338046007455141c5977a29a20bec2d905ce2a0a084c48f128a11ea083c70314e5040653c834307aa11944db8b7514e6176425783cb037903f66718cf6819f034c0688aad14ed001e00382a114f2172c27540cd993e32843bb877d150901be3798a50800f001c53480cb14d501b650b8b9a805329cc38d89110e1d001e53b8a6b053202b40378aab0052001c14e829500da1e543c980cd00da1e543c9878d0f5e1eac014829d05320a5433e87130ca6213c45086150906087425740cd90622e1433e890b0ca6116c464885f0a8a281c0a48a8880df29d430788ad151101b6539853b015a03440698aab0052001c07982a1053a0a6414a806f0bb2262457b8afd04be2bb4232846708c203f46d18c0b183614cc6c7806d14be1ed41a9800b01962fcc0d1816119a21f3c5c687dd14e625142f1853b015a385c6f982a105320f545448165016e3a345d983ce80db12b43a884af04ce18841ae8af100da0c8445d82330e261f8c265890d124e2a82037ca73128a02b455580f300c612b403780ad01e629cc03184ad019a119c2088afd04be12bc21c894504ce18841ae806d04661c4c26582f70e0d03365398945015a03cc57685cb079629cc4a285d10c2a1514257835d1426213c11987130ff101be41784330ba616042e585d1152e082c23083cb05ba236444f89d5090a1fe45c287131216255c22d8ac500562a5424c862c80db284c427406387b60f5c5ac402f86ca0c32014c10100c6123401488551216116c084800707d620c42e7889b005e0334539894514ee29bc14e82990f9a0dbc0838a7306261e4c2ba83050f7a05b4037806d019e1912083cad50c620cfc535869715121ce40b2851503ee20fc0e2410194d2032c53540cf8b0224b2031c029020e018c1898a8914d5018e2468063021200a40838331000e0fac41888550b9e226c53b8a6f053a0a644f08631067e29ac34b8a890e72059428a81f7107e0712031ca69019629aa014c17d0052033c01482a1161e018c0658a6a819f0424539848d000e0fac4c0857712fa251453b82a114d6034c0688101000e0fac4158a73133e19cc5378c8d181629ac0658bf3172e12342998d8f021226042bb89830a7603342208ddf077e002c52f8cb319a21f3c7468e17106237cc150858d113619f45c283db0c620cfc43988871b72368c29380ce82fb29a40658a6a820306243ca88d909e62824383864307ae3142067cb5507f5018e5f9848d019a0c8c56d800707d620ac539899f0ce6260c734897d1d1a297c659894514ee178c29d8df31cae0a64067848d06520c8c539800714ee29bc079853b05420a7414c82950c8628645358a8902ca02cc28784fb049214241f783f904ce09b41ae806316e9033e06785331b1e11046ef8c8d077e002c66887cf1c2e29bc24a8eb70e020f2c1ed8cc3171a))))) (q (q (q (ReplayFast.packedGroup 6 0x10f400282ef0b960ffc0568b55095a009c3038785095e016403286db02561882012c0250b520f5c24480050bad0096012800516a902ee61b874a804b29ac01281a9035a28fa012ca73092a00040cb81ad0f0a132c1f48815102e02ec5a384ad060a00941ca8544817729cc0d68197092a00043c284cb14de16242c8881507d2205c05687810b0a02ec22d87868177102c21d8439087a28ec234834b06a205d405d873b17ae05c205dc0e50a6a05b405c80bb0c8e13e417482f305be27d431086ed0dbe13bc165815903a914d600d85f713c5039623480ad095e05c4032883313c614d42a082f301ca305a3c3c1ad032e132c1d64785891229d45398815092a12440d681970996205c1d6845b09591e060d481ad170913e641880ea88c713e4231477f87b22d123bdc48f128a14944bc8a768d0319145f7895f0d011de64338a78854f29c42618acf054d0bb62e882ec83632f145b441598362056453746bd8326151443043479cf626bc73e42498c6e092463c426b868e174c2328b4e849f09ac12746b199161af21c8cc410d622e446d5403394d602b4019405b94d6016c1c8476d833a0ad41564745833a3122397c0ab07b23262393c6eb14e51c6e3ca878a8e2b29ac08e89c28c6f18dc6068b9315a61232381c643143218fa370c46b0a7a1b820f6ca6f00be0bac0f646ef981a080a370c44310091b6e53582ef13ad0f161eb83c48b93196c5c643c58b920f1236bc48d17dd0a36233828c8d9f0cec1bb438980be0e22364ccd70b36337c63246bd865632545c9824918f2311220dcc790da2106a104c7bb0411167632b865b0f9e2e342ce430992920c22102c945040906065178180890b06b424241a38656068a358cdc7174d1a6e6e38ba88d17371c3f6449d94c21272338ca611b6119ae4ff849c877f0efc6674669877e3342005c3bf00150d4e1a98cce8cb70d4c668465786a6002a322ca870f0919065438ccc8c6f2d743c0463196ba1ed21abc35714d1109e3d28426851706c4145462f8316206a293c7110fc61f043de41a792aa149a0a2c1a702890a3e1478a768bcf02b454543ab875629ba125c8cd049509ee13d8a708a6f14dc53c42e185c229e2169c2d314f117864f28a7687970f2c53c45dd903229d21e0c3c114d10bb617686ce88bb288c4e5445585921152166c2cd08b9173e5078a748b7f22bc53c40618bb201821f1cb1d14f106d60698371036a2e7a09fca790b960f8c09f45b9827e29e215ec457057908ce19e82328643253c19045b7908e1d122dac84b0ddd047e42688cb023d162e42489708adf32341df83550ade33fc59c858b182108263e782088b3b304459c420984122ce22c5ccd11719161e66b859b0fad0cae19587b48ae709ac34540fd99ae166c07e40938236024c07b456f801633443e7456d87aa21622a8c48101ed0e3e1c78d8e8a8f2a5c2e98c7c8027005c5a481cc801b004c00645278dea283a287c0890615142637a85768a07257c36586b10ce50ffe2b383fe89f3201c35e429d80460a72279ca6b00be301226bca6b015a0b945eb89c0899f08042d244c585d20b8c36f4145828a056c24a872c88eb37cc19744639bbe201c45a444794e628644a28587061a2c7c4d2419f833e14a221bcc9f194219ec27c877b0837080c53743fd9012301a1f7c26b087e22a21f4c84911ae1d120f9ca6f15be064c0f943e794d6032c240856c878b16a409f80050912167a1dbc5ef19090bc66038bab17221e8a017c2f1005d0ebe15a862c8757017c27343a38c56251a1c5ca79096e2cdc50e437d812e18421bdc08d0c0d0d96068876c869b307460d895f14ca1dfa17ec3d70b69020e5358abd0142020a14ec01d067a10da14cc07711f90a3e2ab8c9c851b0bcc1ff414f829e178213dc18f0989092e1ed843b16e909265378c8b0da20d72104cb8d182107d662d837682c329bc0c781f4827f18fc57d84c0826f29dc0c38afb0411040649285ac81af11a45e540cf895e2fb42ec813e805300a415085dc812b12bc04a830a80e32ecc3c24029805229e453b8493092a2a24535402f8ade31aa014c295053200a401780cf14e60b6403840cf84d2217405c820e80e32f5c535405583ea29ba017c071005e0edc02a800708d229dc57485090a2201740188a6b015a2aba038c53b00520154539800708d212bc1d589f900e22dd2059c9e914ed01c61368aec805300bc014800708d214ec14e829505321e342718a53061e040434d80dd019e02cc2ec8b8904922a9432e813d00e2302418283e907ce2072067c0dd0b12164455240b38a76001c14e8a73019e00bc02a856314a6040434d8299052a037409b8a690052138c187848f08d22e24257813d027e01c41ed83050d1a02dc0598643148e075450380d706520f1209fc65716ea2ac4079833d173a2da209ec343027e2dd209bc0490caa182409b84590729040601484e300aa29dc2b48101019629aa080ca6f0e2629a2017c02900aa158c0678a7514e60a544b38a6f020226f4388813d0f4e1eac271837d0c5e29ac06584cf0d8a0204147802e827b0154539848f12ce29bc0808711137a29dc0678a75000e0a5409e80cb14d504f653484cf124a1f3432088bb013629ac26b86c5131e1f943f1836501a6034417e85f1069a181c3a181570dce13ec186825b0519040608080cb14d5) (q (ReplayFast.packedGroup 6 0x64c2a281ef0afa05b453a804f14f229cc2bc894509961b643a6404f8326151401a804d009e1ca43a6404f809e1c2c0a088e4809f1d741748697032615f453a81ef02da05142a28035009a07e4012804f0e521d32027ca750a8a064c5398a190f8e05742658307009e19fc47385d90e9a1c9c04f4035806a017411f807280bb01743d6820d032a019453c875d05d21a5c2be8a7514e628640628579060229dc31e86bd0061017601a805d047e01ca02ec70b00ca017453c875d031e0ba434b84a90ac607dc0b6857d14ea29cc50c89450af21dc40ed84a3099617643278a6b015a136c468403580ca017401a81ff03f62b240398b2d14e629dc13e8a7905d202943ae82e90d2e12ea052ca75128a1604052825e806b019453c89d300ba0b543ae82e90f8e1a5c06a8195041a1eb42be8a7509c2236418084cb09420a7c53b84a305fe1b4c539815b08120cc439f88dd0d7a00d206ac06514f21d7417486970e16063c254856313a615f453a84e103ee05b402e8a73128a05740ed83cb0996193c26d806114d5031653c83cb0dfe236440f403588120ca41748697165a09e405280d9018a1ab406a803482b71af4257406594ee01942d48072820f24941748697097e1ad4535812301960cca06cc87f014629aa039c84100ba0b543ae82e90f8e1a5c203840b0c3a026c19486ab092e20f448c8221052204a40398a6b0d720ccc36380070d9a1c2c32f820d077901960ad80d90eba064c2a28a730d2e0ba42d4806508160ca419884a90ab2159c2be81cd020e172c00285b8820f29d42a2819305d2172c3818107046e30b43958a6c81b316a40ad875d03260ba434b84a90ab2159c2be8a7514e6100c203833102aa10fc2a281d7042e0cb42478afb032101961fc87c70eba064c2a2869705d2036425481b70a2e019436984ae836f0fe40ec8b5482b71f1c38581b7047e17bc3ae819305d21a5c25485590ace07bc10d809b0bde0af42a2819307f20cb415884ad012e08ec0ec855d0d5609fc0ad802a843714140b2813e836f16a420381930e160af43ae82e90d2e12a42ac8567065a0ac42f7805d078604fc142824c82e329b411a415d92922a420a2c19309cd0386476873c81b30ba434b809b097e0364070833280bb29dc02e87ad032a1d7417486970a8a05c453a8a7302ba05142478afb0c7a16a40eb8345107a12a42b3855903b20cc40c8832d080e023c0db4191832a064439580c10b31073631e8345107a065442281cd046e101a0ecc545125612b40dbc23b046e06dc303415d94f215e44a28301079618f435e8030828b1a5c174875d00ba05c453a8a730a8a06543e3863d0b520d1441e81ef0952159c2ac815d06620c8c0eb8217080e026c04b808f047608dc355827f03b200ac02081450609057631e85a9068a20f42a287c7157e24ac25684ff013608ec11b86ab04fe0764422802b02ba01043ce8491057e286420b854c842f16a40ca81cd065a0644395810714321c820ebc5e508a9073641e81950e4a21140c882c9065906de02081d882e3065417484ba80bb1c2c0c7805d14ea29dc3ae82e90d2e12ea02ec05d02e229dc53c848f0e16063c3ae82e90f8e1a5c2a28a73079628642ec86d30fd618f408d865d0dd6000c13f82b913a208ec11e840282e301743858a77092a124c57d813e828312542498afb027f1efc535405d94ee0ba402e813f00ba1c2c0c7854500d504fe53c8a73128a0f2c2ec811b8d7a2a7a088c1cb03c202860f5844680d7218431e8a450b52025202ec2e900d60174385406b94f21c2c3e3854500d60a8431e8a730dd628644a282b9079600c40a0872f0006011c24889d112fe26f41ca406b8e16063c3f58b0f06de05046268a6a80bb17bc5aa403594d6028408d854e806317642f9865c805b00643ec4013808e004c53b805d00d60444018801314f229dc02e8067006a085c10d8a6b10920f5c0168933148226c422d8a69012e1a7a088c38d0a8a04441b889870a461484471402d94f229ac43280ad087a10e408782f3065a18142d185e5130e04fc2ca802d0c0d004e53b805d00d6004c42a88490719004e53b80130a8a261a00ec8cd02e1004e53b805d042e086c0188a6b005a06dc0ce815903ae0e0c056801305d20bcc1ba8243033a29c40ac84ef0f261e540cc802d0032007441e8a6f043a120c32981cd0996038c5a3833108aa284c3bf8abe848729d405681990efe26d43ad8891065a16cc12141d794ee148c28c851f00620674538819902b201740db8019003a20f4537806b043a29ac056801305d213bc1bf87950f2605b40eb851114f6235c4b441d794d20e4c00084e30ca6120c48b8a74839b138c53b800103320e4c3118a68822315140cc898680bb075c0e68acb14ed00c6018805d03ae07345658a7680bb00d40338110806300c402e81108c03335c2cd8c028b6f048c32445918b361bc22c5ccdf0a83166c5a642999bfa1fcc70783cd15320a62231c4630a7914d63468963140513fe04b88ee89f3102c527840514d2026c22d87c70d550d4623489330c0218ea1a5c85508d2241a0eac25f11a20ba44628a6e832f1f1c27f4175891a2fbc5bd8da3179a0d341e84171924a162a072cd990d1d009e0b68984804b29cc0d68197099621444838469004a06a451f83ad08b6038c19885b7102a29ac1eb88650872) (ReplayFast.packedGroup 6 0x19c41c840d994ee2ab43b240d58efe2dd2062c469120d01d636d85eb0bca29ac1eb8865087a10e410384a903ee26ec0af812b00e9013e53b84890d2900d605685cb11a100460088849006a247c027875d0d0a004406a83bd0cc21fc40dc87c70d2e242c18180c481ab1f1c1068633020e1c2a062c76313920b5c6564011802200d406283d710aa0e2c4e384b6818b004401a83db123e2422055c3db121d028e43e82608023004401a891f009e1a143ae82e90f8e1a5c06c81c503f20ef432c82f507761ca40518a7710f61c2c0c982e903ea001c41c40a38f8e00d4342869705d2004406c81c503f2247c027875d077a19843f88cad05ae05bc18187628023004453b4087923e1f1c2db85f480f70e4c199404f8442084c0cb4011806a0314008885514d615143e380350d0a02ac1748697010e15143e380350d0a02ac008885502a608440c9891f0eba11a4486804f00f607fc1748c2c810f021c0fd80a30285021e0c98545010e084401a875d00f60dda062c0ef14f1028e0518bcb018a043a043c855009d01ee53a833b118615143e3868501560ba434b81f702da29cc43e85750e99013e2b08b16802300d40278a750716247c0dc8697148200440ff81fb00e9004601a816f0c46013c53a838b03261d741748697095207dc2b1816d1106004428a85170b2621e45394011806a1a5c174875d032607dc48f89090022013c53a838b0a8a1f1c34280ab00f617bc04380b7092604fa062c129195901ee45f85a70e99013e01a8193123e06e43118a4114f229ac3ae82e90d2e15f42e38ca503f620f431d8341079e02a403d88f3009e29da055c049009a0712027c167092100d601a875d05d21a5c53b83db07ae013c1eb8a7907b60f64435816709221d92027ca750af229ca01ac0ab1092031453c804f03f607fc01a845b0d2e2904485846900e9031601a845b009e210406a82d914e502ae53b803508ae2b6c228804f1082116c3ae80ab14f2031410880e70bd617bc2d0870b09f21ca41098bd10775039e01a804f08a2115c05581fd040229e42dd84f0818b07f41008a790b760ba44858469018a17ac57d85a1098103160fe820114f216ec1ff85a10c7d02ae01a845708a2363c0278841159208040ff845b04061d7417487c70d2e12ec53a85cd018a035442a821101ce07742b385690a26368c74683ad10a22364265831314e6050420c870b18d22d4c0d080ab025e09c2073c03508b6013c420845108ae173406a8211018a001475b875d05d22b2434b84bb1cd229d4646800b040618c464a8c0d0cd21f3c6c78e170882377c5398e570bc6286414085791be6132c5c683090fba1eb467f8e8d182219ac29f87ef079a1ffc4b58e831ce601dc54c8e0f01ce37f2097c31d0609039e0ad80e1910236e46d18c4281b701041c640d59482242c23489da818b013c01a845108ae17343ae82e915921a5c25d8d8f040207ec22d80c501b615a46d183ad10a221ec46c8a7301aa1064385800705f1036e42a86dc818b0ba4485846907fe0312027c04f14ed036606d80e6809f013c01a8a730d2e1d7417481930afa07bc0b684a90ac6038422d87c71362220c39e85d902ba29e417489b108d2116c5358849032612a42ac85670da602b436d8075139203641a8812f002e150c0c186c503a105764d8846914ea1a5c4a289c90289038653a883701c2156a0a2c83b14ea26c422e888307ca13f206cc2e90da60312027ca7714e61a5c3ae82e901b2013c2be8a7503ee05b425481850ac6323410180350c623254606845708a2363c22d81450ab2368c746814114f23ae42f78cff191a002c33487cf084a0eb453a85e31cd2385c2208ddf05d21a5c36985cb018a21bc43b8db90e7a1fa4476853f1be62e343f78c1116ca31046fe8e0f153211ac3ff896b1d0639cc03b8e5682b721bc43a890a82830eb4646800b0c62325460686690f9e385c2208ddf05d21a5c0028a190502236475b80a51be6176466b8b8d0da609d43ee80c510de2e146dc85770ee21fa463c87ad0a7e123467f87ef17f2304466f8b65169a31046cb8dfd1b56383c6038a9908ea1b8206cca7714e61d746c782e90d2e064c0a281ef095215f46d1816d01ab064c2b185670ab2395c4588a750bc639a401a845708a2116c101875d14320a046f980c11d6e0eb446c8c8d0c62325460686691c2e11046ef800b05d21a5c36982d904ea03144378b851d1a36e42bb877118f21eb42468cff06bd03061d680c110ee2562062c90b14d602b435c80af095e04ac19640c1921624244418958814b29e44a283ca80cb2fac746867480bb02bc4d8404f832a017201aca77006a29e42d4804f00ca0ca40ff81fb012901ce248853080cb013c4208abe806b013c4208035042607e45398a1900ca01cc1748697009e2b243ae84ba80e729d427084cb0dc62afc194877513a1019601a81f9009e21045398a191592084c3ae80050ef6019453a80730182158c06283310652269441e831510e227441a4870f0dc61be443480a50df503164208abe818300d4027884114e607e456480050ef601cc50c875d00ca29d410980c106620ca441e831510e21c3c43483bb0c9615c41de40c1800a102c2c28524814b0bd41dd40738e6a2afc19880c080cb00145648434809f013c53b405d831e1c2a027c035009a07e43ae82e90d2e))) (q (q (ReplayFast.packedGroup 6 0x1ee535894300f60f02060c9090b5a235c44f40a981520e2202ac05511c229aa026c04d024501ae005858680ab01ac53580ad05de29d40838a7300aa1e3416182d90dd615e446c88d701810156083805514ee00140c78b5480d7041c3c68a7314ea251450c8a77032601545358197009211640358a150d7a18f44a0809480d720942df8cbd00d5041e5948a76810f02441a385da80d73154043404f809e01aa043c08d08b2124437e830480af18c464a8c71132a021c0a0405580aa29d44708a6a80ab015c53c8055060215e4539405594d2015c53c8c4f0f1a0e2c75b805518f215bc7468a6b19fe32342468631192a31c410180a3088237cc6ef865b17f21a8c6088e5714e6178c70b81c711c239a202bc05714d2313c5948a76813f0c1c44d8a0c80af027c3cc8a69013e19fc02a805714ee169c0128b28813f29dc04f878d1651027e5348a7700aa015c53985cb0dd61f1c0838301004a28642d3809f0c05041e5948a7680af11043188c8d192a31c432d820318f212345fc86a30cae1f3c67f8c110852015c6c7866b00aa368c5b28a770a8a064c5348df314e6395c2f181071bbe14fc3f780a31b2e037c6d58dfd1c1e107c09788291d1a178473487ff1c2e2a6403b8e731d061a1c2a9832517d619d473f8e6f1cba14f41978c0703060712097cb2914ed041e53480ef165229da03dc45b0371015e4248a69124a1f1c083878d0a7229ac2e58a73128a286453b80050a8a0f5c0c98a6903722194056884115da03cc51b883b13e6015c570812f00f5041e5948a7680af041c534405594d229dc02a8c4f1651015653b856914d21f1c0c9813714f21e3429c82e900ae01542578a730af20b641ed863514d505c660e86c11835030e4208a6d02e2299c25780c304c9072604883471509071e24e81b70a7e0a6209dc13b060907164308c2c836f368c62b80de822b0454647419787b61a620cacd991b560ff20c8cced04de33aa0c1c023004209da0b3c1c9039622aa0aec1e703d622aa0adc019003609da091c06b14ee064a06fcc4118ba039a060c89b15ca05b412c406b830e048c53c878d14d629a4035820d1876025c571406b94d2048c0ae8459009229e43c680df14ea15e453582ef11ae23640358e8d14ee2fd43188c8d192a31c42e486570cb61f3c1018c9b02ce10a44a88c0b070a368c66b8e170996056c04b857701821a7a0adcddf04063adc5fa8c79084e127462b853f0306363c3508c4102b503060e380c08307377c75b80e702b5037e0918a6914ee29e450c878d0d2e29ac4e480df0eb21d4c329877109960d2c2aa415d94f21e343bd82d282b7395c6f98441184d05166ef844116f1048e5348a7714d6063c5aa407b80f614ba027c04d009d01d62658908809f29dc0c9804e809b01d453c878d009a056c3e38533124a212444481010f7a16c420c815d14e501d63e3804d14ee064c0ad8697024617bc27a83fb13621d4c03a41238246123c5aa412394d60bbc0568122825f0e044ee4123809a24945398a770b960f5c34b89b100ba222406b88410182051208dc1ed0a1d04261788de681f3325437740c18d2e05b43ac81ee81571e3453c40a399ae04ba043c20317f101ee263852880d7194c5d0404d8d2e29d453b804d14f21e340ad87c70a721ef4106875300d60a6c1508c8d0716377c75b8e1714e6395c2bc82e105b20f6c2658df30e2e110403d8e8d18f20d54101808700160cd432d87cf1b1e2e343ee8a750bc639a443788811b72368c3f4853f0fde0f343ff896b1d0639cc03b8a991c1e37f4070848d02cd021e485845b023501ee234892280d729d402687c702b629e43c687bd041a29dc34b853910c601ac23486db14d6248c07c829514e615e405283db0996060438b889680d7013453c878d0f8e056c29c800705f1013653b815b0f8e01ac02685ef09ea1ccc106878906760dda026ca7700d60134535846901de29d40ad87c70d2e315436d82ef010e248c0fc8a73102a2d7c39985cb15120f842498592809b29dc035804d041a29d40ad87c714e620545af87330b960564077800705c60f5c15682390b71013653a80ef0d0a1f1c34b8a73102a01345af8183061e07e456181650c92071453584790246124c03d404d923e03bc53985cb0d0a056c3e3828b0e0a001c17182ad056e07140fc80ab0d0a1f1c0ad870505160b8c15682b7038a01340fc85cb0d2e215439180a30622298c23b8c5514d5028e0518b84815702ac487810904c20cea035c06b14ee0014594407588d229ac177807480d729dc035878d165101ae035819514ee0644594820d032e0f5c2e584cb10520abc060845b0235065e38b84cb165101ae0ad8a7703221a5c0cb854502b20f5c0ad87c70a720eb422d806a832f2ca43e381590e2e14e441483ad08b6172c1eb85a90bae2a7c2498495032e11a45d68922832f241c2c6800710aa0c440288606832b064453b815914ea1a5c2b1856b0582149436e81fb03fe124459483d70b0a023c26e419194ee06443c68b288323056c3e387bc831f20941bd41858a760ab20c1cb6b14d505be3c6838482cf2fe4364415b802229dc3c68b288283337c2a04107820e0d5a09fcc070d35041e16b810681c321bc0704129813604a2073cd9701cd04be5fc858a82571a3c178412980921fea083c999133617c43b9845c81cf) (ReplayFast.packedGroup 6 0x994246823d1bce08fc49e880715322644235824c8013377c6618bf3042e332c3188353171a1b242cd8cd719be024467f8b4d036e11045378a69041200746458a7315fe0e0c42884e30dda1f3463c848d04c2379c49e81cb0852075c29f87f31c2e2a6423585451266233448687c31232249c6c783730012264413a880684f316a40028489156d09d66058271847a08fa004ce8d0c3200240918005049b09340f78e6b184102465358a6905ca09c442a8849012209c4429820910a2138c5958007109221541728a6914e623342e980b50ede1e44456866f13f21a4c3d0890d0c1e05b44938919060a06d432e863d0842018c0868275145a28a453787110a4e139426989cf0e9109d62a282b50f950246456866f13f2174c2f38a490f42183c3c88267060a06d432e84af06520d044a9866507b6119c23083a90c42183409185e91505002604881c909a60022138c2e5070622b433789f90ba6183c3c88305036a19742578341085e19941ed80c4802729d415a8b150b6a06e403a80c10dea18bc0098181095e03ae3fe80ea809f2a2402741dd91f62a6423587b7089237e44c881dc84cb368c6c782171996337c5a68d971b56322c5378c07114a0d344ca42619b46363c6cb8dab0b36335c66188a483bb397c0ee81ef0bc6395c735823b187909364a28386847b166c66b8cc317e629a43008b7b03cf2414322868103ce19ca10ec7110f15084672f81dc841329dc5948a6b14e20ad46ef863119860d4c10b8d0104122e3460881d70a7e29cc6658a6f043a29dc1548e171d1a335c2cd82e519be0a9c5a6823d14ea39a42f182111cad090e53882b504850926413830484870b944c58a89054d08fe645823f0cee05d211fcda3191629bc5e68b0502e9087653882b51a02377c6d18cd70b3606f41728cdf169a385c1c181b714ee3a3442482a9054e363c6cb8dab047a29d473489d5128a178c59286b31cae301c10e423d815a0b944568bc283df07940f7423b80ee200c2f18e6a847319ec21b84af132607da11bc5b5143d08d653882b506b1088600988f8843b379c0fa421b924a2c5402742178c620922108cddf03ae0842109ca7911ae1d7a106ce831cba39bc1064211836e14fc0fb420d80ee11b20fbcdf3088207da103c1a7064907de3f781f683ff2e1c74186870fe626441e68e5d03ca39bc28341fd9d061a420fdc44b089a2a0a0fbc3cd03ed015602a8a7283eb11043f9893d083e07d20f7c1c503dd07e6101835c8133080c04c41f791f607d20edce5d03b5075e6d187e918ba19aa0eac1d71bf20f340ea81f58ffe2a640e28b8703df0c947418687034d07ae4058e8083cb110c40041dd888639d203bc0771001076e03b8e7483b337fc70841d79bfa1fd20eacdfd1c21074632b87d6839b1eec3eb41cb8cae1f3a005c00b0f9d071e3dd87ce838b3adc3d441ad9d6e1eca0d3ceb70f61069675c87a883473ae43d841a1920e0bec484411b81a2046a0c7c1a509090456274811482ff13ac183415196b629c20a0c71b14e104ee2e8828c824725cc53b4107834e29d2061c3690ad902fe0ac88b6814b18dc32040998346303203dc53f0fe500264ec800880ab29dc02a807b14d501fe0bf80bf061501ee4708a7480ab00440b78b28809b116459640118022238453540118022029453b805503560132008ca7300f61e3416c805505c629a404c8011091e28640cb86eb14ee29ac0568b3f01de041c03f873b08b605b406183ac820f015453580ad14e601ec3c682d905c629a404c8a750022123c2bc81230db205b412c40c38aee048a03fc0ad0f8a1e342c2849315fa2a240ea847d00fe026c59681b5188d029604c807b0f1a29d4008848f14ee01542f7829b0542030c5398a190dd6025c0528579032e189446c88d7113617645358715015a01a45eb8b3f02da12bc5728751061e04ea061ca7700aa17bc04c807b14ea00442478a6914e602942bc81230db205b40348a6a8133015453a807b0f1a026453b8011091e29ac5398a19014a0b640cb814108d2001c17c8a77026e015417180ad00222cfc2a281ab052e030c3a8872f0275026603d8055002229dc2498495000a06ac6248a6a80f72ca453b405d82a21e0a027c849124a242c02e8833095d0046008807b14ee01540d5804d8c9a29aa008c07b14ee01540d580110ac21492008ca7514e6013c04c807b009a251453484ab020e004453b807b009e29cc5c7836f00aa0dc43c682d905c606b418984b908fe1572008c01116aa2aa204cc07b1535013e03d8a7700aa06ac0278a750ac21492027ca7700aa01ec04c8a73031e29dc02a81ab00f602641b185450a5a29ac0568a730f1a0b64255804f07ae045417c80ad05d60a54061418f814a15e41ed814108d2001c17c414194d60bac0a08897052a00ca0a0c0ad03010266535807b14ee01540d58a7908f60f840c68c4880f729cc53b80550bde29e450c878d0a8e0a8414b8a6b015a05043e286eb11c22bdc5eb88d114ea05b423e838b0af215dc04d83db11b2048c5c28a69013201ec143414194d602b45398a7700aa17bc53c8a190f1a151c14b8545053606ac4708a75018615e41ed875115ee05945eb82a1026e225c3978491060a0ce41858af503ca25ba09bc059034104be2b382ec824723645c280118f1a236446b84cb11be0044083c7191419)) (q (ReplayFast.packedGroup 6 0x2f340c1815b04ee0a2404840bb9512016a004cc8b14de31e424680088123257c1e8401f85ca007c010876f158e06c2043caed067a17e2004cbef12b60022000c001165229da031c1951bcd011e53a85f10af500065348001123e23041d6401d855629c2009caab1656188a000ca771652000453b400997e629a40f38bee800329ac5348a730412002400e84411be6377c6618bf3042e332c3188353171a1b242cd8cd719be000467f8b4d036e23ec0e5842903ae14fc3f78a750bc639a40098e17153211ac0238025181609946f38df91322308474681ee808f00247348a7314ea178c5348209003a11046f98ddf1986085c665863106a62e34364859b19ae337c0008cff169a06dc47d81cb0852075c29f87ef1c2e2a6423587ff0026363c6458a6f010e00247348a7314ea178c5348209003a11046f98ddf1986085c665863106a62e34364859b19ae337c0008cff169a06dc47d81cb0852075c29f87ef1c2e2a6423587ff0026363c6458a6f0e2631e424682611bce37e44c88c21008e11243db8c0b00c5021e27186ed0f9a31e424682611bce37e44c88c21008e11243db8c0b00c7322c5f9848d0b36335c661827114dd011e7468ae6802729a45398209001200742208df31bbe330c10b8ccb0c620d4c5c686c90b36335c66f800119fe2d340db88fb039610a40eb853f14ea178c7348da3191629bc2da83e909c63a34605821d18f2123411e81951bce37e42278e1703fe395a000ca6b14de08245348a73001200744fc8a75128a377c3188cc306a6085c5c681cb19961b2421481d70a7e368c172866f0026363c5b28545056a06740de800107b6235c46c889f008e1eac03184691656021c1878713158a2d2c0e784af177e05245ba8581060a0ce404a408789960c4c28486f50c5e2d2c4cb84af16fa0c1419c8b7480c729bc46c81bd1c2e29d42f18e691bbe001c3b6800500c62e1474683210d6631040fb8e5680c729bc46b88d9113e0f6c0de819d056a15144fc890b08b618f4031800714de27543298713158a0e8c585862d10561afc08b866c80c7132c28486f50c5e2dfa023ca6f11ae236444f83db037a067415a85450026363c17289f914ea2514253804708d22cac4988087033a0ad42a2866f05ca29bc4fc89d50ca61c4c56280630bbe2d2c0e78adb157212bc114822b0809021e26584e30a121bd43de8b4b186e06042bd404794de235c46c889f1c2e29d42f189d51cd2377c003876d000a011c5c28e8d0962038472b81f6808f29bc46b88d9113e0f6c0de82b50a8a242c22d863d008e29bc4ea86530e262b1413984830c5a0c544df40478996138c28486f50c5e0dfc3288b7c80030b9453789f914ea25144ea83ad08b6011c2348001126e1eac3f1820b11ba32c41cc8aec800329d44a28a6f13f20b941d6845b008e2cac2348919124e067415a866f13aa129c03180870f2a1e4c3d784e301c6000401288310a6a17645138cb10bbe0dfc16d810d09ca237454487771791021e2a28a750b56082c45d8cb104be2bb45a580f30bee13f4194814b186e17c449681291275018e0ce82b50a8a0b9453789d50e3e194c3898ac50bbe2d2c0e78ab90bee05242488152808f151400389070eda215442988510bd217b4271820b04be03a44d48397008e17e2009c9f914ea16d4492884907d208dc2718509037a004a00eca75128a29bc4ea8933119a041c22283a114d60c9c41b8a2f16c602d4056801d02da2514172825904161e542c6401d803a05b43aa8a01085627da00ec01d010e214431e84e300c5021e41b8a2f12662d8c19388cd128a00744288b8509c6163c2d588a710e218540018adc803b275444689130e9e246405d400994d6377c6618bf3042e332c3188353171a1b242cd8cd719be024467f8b4d036e072c21481d70a7e29cc6458a6f08821fcc70b8279001237cc00e8c79091a021c4248e8d1b1e09846f38c0b04e20772043ca6f010e235c10488d9113e0f6c6458bf3003a31e424680091be609e45348a730122385c6ef863119860d4c10b8b8d0396332c364842903ae14fc2cd8cd719be33fc5a681b708821fcc2e98da31d1a07545008c0b02da058c11e81951bce077411f8d8f0b6a24944b484e3037218bc3f5822083ab3a34537808711ae082446c889f13f2174c00483db19162fcc00e8c79091a37cc13c8a6914e6024470b8ddf0c62330c1a98217171a072c66586c90852075c29f859b19ae337c67f8b4d036e11043f984ef0e961e4c271879112d2194c19f8d8f04c21a9472b8de703720774605823902e9021e5348a6f14e6024470b8441001237cc6ef8c8b17e6007463c848d19fe166c66182171996335c66f8b4d075a24941308de71b1e18c41a98b8d0d9206dc0e5842903ae14fc3f98279181608f411f8e8d03b900760048df304f229a45378a730412024470b85d313f2377c6618bf3042e332c3188353171a1b242cd8cd719be33fc5a681b7039610a40eb853f0f9a1c4438985c1028205447468c0b09961adc33e87e314020eb41328469124e379c576808709aa075472b400984f229a45378a730412024470b8ddf17e618c46618353042e2e340e58ccb0d9210a40eb853f0b36335c66f8cff169a06dc22087f31916007449988cd15fe0e0c0048d8f121a214474687e516321f8c493891909c6302c0e4873718f2) (ReplayFast.packedGroup 6 0x12a4033810e80a329dc53580390b962fec01a813b002a062c06d8a73165200946d18a69086211041eb85a91bbe18c40088cc306a603f40108c9704ee238473482ef015a166c0e88cd70bc6395c6f98e1700ca29dc5aa849307ae16a454481ab189a0af4028822309b9019667f8c110852075c63b83cd0ffe079c64681f911d22d340db828515322e1c0ee81f5082a019473f8929132237e45f289391b1e249404086c5109213740dc8a2483cf1c4c27186ec81b70f5c53b85cb17f600d409d801104ce02b417785bd0042325c35e80db0a8a0a542578bc717e211444dd875108ce2b7c02e8af0831729dc5948a6911820dda09dc5cb12f6079c11283e10926167a01cca6b015a172c5398a7714de2ca45aa8493092a089c00085cb07ae18d421e8439015a119414e8a7716aa124c24a8cb702760dac5948227002a25145348545052a00e413485f705062bc455284990aae24942bf89a1075a27cc5024039852a29dc2a2843d02760dac2d480ad0b96097c12282df011e0fd41fc83b303ee0bda006c0ad14ee003405380390315089e53b8a69189e0b940068a8904be089c15642bd814e0bda116c2e5033a0ad4116825e81b729dc0c985450d7a0f5c2d4863d01b620f45ef82f685732e1c0ee400b8046002a0d8c3bf0015008e0fc86688037008c00d82ef0b9602b463a415b85de060c0ad816704ee00c40d88315081d0abe14e8c2f0bee0b2c15742b1926a1aba157c5cb015a29f20e8ccd70b360742155c7470e810aa666b8c7904061a2208dc343067a046c18242a792660c9a02dc2e500b502966d18bf30c6218dc32d81d70fd230441a680a484cb29ac2798465015a2bb42858bda849b11944db83a71549062e1eb85cb04990276645848d042e29bc051890519162fcc246821719ae29a41e980a3013a0992084c18b012903960728108854737e4031cda300c507160e28e7e802b29d400a83c514ed0a861b58410853f0fdc66b804f0146109c68080111915058e2208162853318ac5dd429588ae0b2452541f98c6207e410b40f98d620cac07c41ad9d0a06b2146ce85135909d67428690846f3a0c0d641f59d06154a0eece831359072672f8e6e838b397440641af9b3219c20d2ce8d0349065674681c482c71a2c3f940a5814a1a8a09bc2cb056e1cc2076c0ed14d104a60948a708257077453c41178852075a006c1b30f422a24006410b941628a450441039812093c18540e991221042053c3df06c9027633b850280ff327c65082190ccd005600a8a6a808329e45058a290e01005653a8a77002a29bc0d7816b05de15842e9819304b20fac053810b02062ab403f401594ea010453c88cd013a005457f8a690706214427185d3149a363c1d283ad01d2377c53b8373022e006415a803b000205ac3b2848701a62ab208bca790082233404e8a7304e629a448c8927145a2fcc3188cc306a6005407e814b0fba3a342cd8cd71c2e39ac67f86ed18221f0c3e6869d0cd6072463c8c1d0a7e18dc6658cdf169a039c6cb8c0b0c8a2dec0958de703ea395a074c04114d229e446683768107058c500407f85de29d40b585610106137c03f89de813f2e1404f40db811e08da04eca6914f2005402088cd15fe1e3453982730ef2207c47888e68133183c182401f85ca02b4456860f1511006600c801e802b29cc0208a7914ea0e0c42a8a6b002a02645348a79008223341c1885310a21e3c139809d11e218e204cc00114ee090c245876480732a240ca401594ee157c5388039033a090c2088015155902265c28382809f026410b4041852a29ac53a804111c20002020c28d14f229a46278a7714d60a3453a829914e606742a288ad015a0b943078a890ba629e4534878d1432084c0208a790f1a084c05682e50c1e174c53488ad0e2619bc3a2825f04ea013c24885e90bda03a406d4041826e0a6c23484670a6602241b8804112ea0e342f480e904bd0226182877f04ea254c044871f10a62b1418581170e990a6e05685d315da00cc599834105360c2c1ec848f01061244268852a826f174c5eb40d381a604da14dc5d5032e23e2124c66f056a092214cca6b14ea22b42e980ad05ca183c544825f044e0a9a14aca7504d629aa148c02106150a365378a7511c229aa145c46500be0dac3cf427d94de323413e4289924a133202dc05b14d5092e5388c4f04950a166f9844111f509fe53a8945094609cc0c784ca84fb080c36b41459be60512139ca7904e61c1a13cca1113720d9a09dc565027509d62e980ad05ca2bdc307816d060a0c44162419b833601a2139cb350dfd09c650584e484cb029466f42618fb61bac23e404f909224940dc8b15015a0b942e9860f136a2f5c027424d88ca2f5c5f6424b802229ba11fc239153108f640388ea8473110449e4237848a101c637840284430ad429d86f6843b2734096420989261254104402180320082104c7a103ff29c454488f681770b945aa866f0926125405d82f68043008444a8ac3178d07de020839e83df0b8c45141e794e22a2415141dd8f2a235438341d59116241a0e7c63119860d4c5c641cb85c6198a0cac4bd1749062e19e824a815329ac17580d10151016e069805a82bb30241f8414b86a6072a094c7cd14f9041e0c581890d6d02466618bf314d22f34048815d062e2b041b040e194e20b941f940919986)))) (q (q (ReplayFast.packedGroup 6 0x3745a08087019e17641ed83e30e022d1c5b0800b8c860572003ca7314ee29ac0038a6f003e00c470b8ddf1be62fcc646800b004603f42cd8cd703f2004466188e918ca045c2208c7714922384734812f03de06ac72b83cd181601cc2f480671866151410180d317de265460e8c1b12be1b2c0988133061612bc2ac820103e6169402e816501fe0352039cc0b000e29bc53588e11cd200542f18a77003e00c470b8e571bbe37cc5f98c8d0016008c07e859b19ae07e40088cc311d2319408b844118ee0f343ff8a49025e0b8c0d5800d032a0c940d381dd170e2a6447d81b71866080c3b6829517de265460d813101f615642674067802a178c3ff8e571c2e00340db828515322e1c11b832503ba069a02bcbe7006900c60068a7901de29a200fcbf3000e3234005802301fa3404608811714ee29ac5378e17002a003453c85e311c239a4524812f0b3607bc66b81f91be629a472b801f0bd200c46ef844118ee0f343ff805f181601840338d8f137a065419281a703ba2e1c54c88fb036e2d344748cc314321ba4281805680cf001c5378c8d03de29ac6808a771c2e00340978a490bd2017c4708e691cae37cc005802301fa304408b844118ee0f343ff8da316ca31041428a99170e08dc19281dd034d018672b8df317e6002c01180fd1822045c2208c77079a238473481f91b46003453c801514d231e4101848d014606dc1428a99006a26446fc8be500c624e415486011b1e140c0888cc280bf09dc1e4812507dd00c60068a7914d2247c46083ac803f29dc53580e0803b00545348c1d183605c428186bb0de61dac373899f14a2007c3864007803a0004539800d14f229ac0f7801513aa23840ad8e690b362fcc3188cc306a603f466b8a771c2e19bc0038a690e26178c0a584411b4637cc72b80310a121b3c2658ddf18160eb4492845b1b1e1f743f48c77079a1ffc0ca8325034e07745c38a9911f631045b28c6511d2013c0698c1d18361b2c0b885030d7612bc379885f14a2066c18240319cae00740008a73001a29e453581ef002a2754470815b1cd202b42cd8bf30c62330c1a980fd19ae385c2f1814b0882368c6f98a691a02304408b8031001a004c53c40319bbe31dc1e687ff032a0c940d381dd170e2a6447d81b718822d345b288e91b1e24944248c0b009e2c540dc8c1d18361b2c0b8850303021aec5f04007888237cc318801d1986052c1a98c790c6e2e342cd8cd711d2319408b800d000229cc53b81ab14d6019c6ef8c7701a623847348e17149204bc52286bd095e151400a85e31b46395c1e687ff00be001c2f4803110a61c7c56283af04922b7c228885e806329a453b88e11cd200340338ddf1c2e00c453c8a450d7a12bc00a85e3088237cc0ca8325034e07745c38a9911f631045b28d8f124a01842994007815a29dc06982e30a8a1af40d582f9000e11a459580730e3e2b141d7824903be0d3c5b4407380e60be400380ad14ee238400682e300ce19bc53c8a450d7a12bc00a894500c223fc04e849106262cfc2ec806f0bfd027614a8a77025e02b41718a450d7a12bc2a281ab14d2249422d885f189202dc1e38a8e80e70be4056866f05c629dc2a286bd035606340398a89092207a43cb8b6880df20c429a876880c32cac23480ad128a275458a8075015e06043c9818f152d017e00a8a730bc61ffc72b8e17001a34045a681b7050a2a645c38237064a07740d3403185c6291453b86bd002a27540068a790306059c35981cb00620784037401f84de018200eca77033a00540068a7314f229a400e85010e26132c2bc800d14e6005400e8a690e2629ac05682e5003e29e428084cb00a3005400682e5015a29e450c894514ee0fcc4d18701168e1e3c2ec881704be08c4117892c803f005453c8a19128a29a4342881500bd007600a800d14e6178c72b844113aa368c53c8df317e618c453b8a6918f2151415a86370cb62e340548ddf1c2e29ac60582e501ba030c680801d00a2167460880a5003e080c0ad8c771cd20f343ff8195064a069c0ee8b87153223ec0db8c41053e2d9460e8c1b02e2140c6c786bb0141014631886370cb62e34220800d1be629dc680801d0b3a3044052809d003e31dc0db8e6900a1030e00a800d015a29dc2a28a79143225143c684ed0af2084c54b84cb11b2227c1168853158901461e68050815300340098a7880cf004c53c405f8f1e098402f84a28027004c534405f8bb2097a02dca7714d629bc17581ab075615a40f6805f0152119402d8cbb0db60c1403380c3095e04f2028c7ff050a065454c80510649036e0ee8237040d00be0e48803035a00bc19240659842200c0ca80650649027e53782e302c229dc0bd84af0ad2064c0568cbb01a611943bf811b08650206605899480cb069c1468e571251014615c81a6807337e44c88035984229cc72b85e3041900be0d382751cae07aa006ca77001a0014594400d94e629dc53485cb14d602b401c88e105de2fec01a8b6b0b7a099c0b6813b03162ca45aa83d70926036c2bb805106d615a4017800d196e18d407984390c42067c0a08737170a27d44fd81d50e7901465398a6b00722dac0b68a770b962fec01a813b03162ca406d857714d210c41eb8b550b520bbc64b80ad002a009402883710a42124428a82bd0622023c0f385a7013e13744fd86970696) (q (ReplayFast.packedGroup 6 0x31e431b88e9169a127400480111bbe110463b8a6b11c239a470b80130f261e54005827d16f606bc06f88fb153211ac00e83db0d6e363c0728df9132200d200ec011088237cc0038cff0c6229a40068a790496330c1a980fd1822166c66b8c790c6e23a45a68ddf001609f45bd81af01be23ec0a58429093a31dc70b8a9908d629dc00486bd14d60bbc45188e11cd2064c00a801f003a001c67f859b19ae29a40068a790496330c63c863711d22d3453b80090d7a004453588e11cd20bbc451800b04fa2dec70b84411be618c41a980fd1822377c0d780df11f62a640a58429093a31dc235801f0b861744646819308ae114402f85cd18160eac030401d8c7a0c2c04a83ef024e16cc01a85cd13220eac151400b800e29c40068a7900261e543c98b85001229ac17788a31c2e238473480ad0c6229a41258cc306a603f40a58cff182210a42cd8cd718f218dc4748b4d093a37cc0088ddf088231dc53b86bd0a8a0054539894513aa002c0ad8d8f01ce23ec54c846b003a0f6c1ec8b150b1a03140d0892708b624dc01185d908461a34321824f06160ca4496809b005229dc0c9800d1be60054114822314ce078c1458da300ad00a6131816d02ca011c2bd8491186e1072011c0ad05de29dc5fd85f915da1244089401d802a275453b80090d7a004453582ef0026228c257800714e2003453c87950f262e14470854514d229cc4a2801d0bb2308c0118a77032615140038a71001a29e422b845b08a2030403a85cd18bd008e31e8abf0616025419883150c86038c159830d0e3e0a62009ca6b00120bbc4518e17001229ac4708e690c6229a40068a79000e092c661835301fa052c67f8c110852166c66b8c790c6e23a45a6849d1be600446ef844118ee00540098a6b015a00241778a77032615140068a7914e6008c1368bfb04b21dfc0ef8bde804729dc00486bd002212bc53588e10a8a007400a89d5095e003453c800714e6251453885d90b0209fc0158853102206e43ab80ea802709f45bd81af01be23ec54c846b00262c544928d8f01ca00e2009ce1705de377c53b81930d7a151400a800d14f229cc4a285e3003e160404a81830c7a115c22885cd0e9a0eac1c78da300c62f340a2823d0025007e2578e170882377c0068df30c6a018c6fc899100c9007605682ef0d861d442fc8bbf04be077c0f4805d0c7a119c2308a9c802707941088237064a069c0fe8e5703890046534800d01de29e2004c63114d2003453c80070496330c1a980fd029633fc60884290b36335c63c863711d22d3424e8a7314e237cc5378c8b0002123470b80ef1bbe110463b8a6b04d639a4008800b1b1e039c47d8a9908d6002433b860101ca37e44c88064801329a40068a79000e092c539801514e2000453789450022002c0598a7706d61514009800907b62c54346845b0c86040a004c00d14f229bc0038a7114d2092c00080ef14d609ac00a89d514e6004c52a8011001602cc2578ddf19fe166c66b8cc318f218dc4748b4d0c620d4c07e8c111b1e039c7348465029610a424e8df3088231dc70b87fd16ea177419e8503175e302c0044013801a29e40038a7114d203bc6ef8cff0b36335c1258cc318f218dc4748b4d0c620d4c07e8c1114e629bc008800b1b1e039c3c98795170a0004535826b1cd211940a58429093a37cc2208c771c2e27e400a89d50bb228ac51389f115da0eb40d080f3124e302c06685dd0a060022008ca6f000e29c40068a7914d2092c00080ef14d609ac734863119860d4c07e814b19fe3044214859b19ae31e431b88e9169a12746f98ddf088231dc70b8c8b091a29cc3768011002a27545348849107614cc1f48101126222144b48c370dea13da008cd8f0022039c33b88fb0c022a64072846b1bf226440324011800e003453c86ed059611944fc801514e62514059801104da1604084820a8023119453b8545002a003453c8a69000e092c5398945049a2bb41ed833d0b562b72005c7950f26005453483e912d100265f9821711d22d34645800d1be631e40048b7b01ca37e40ec8a9908d6264461085c5005d001e008800b000e00a4279400b94ee29ac0068a790022001c232801514e625141b58a6914de2754056826b05ca002c00a801114d6003453c8a6f015a001c014846514e604341728a69128a1c4428487130066132c043820b075a17643d5892712321a3425382710905002e0618545037a004c04380cf0bb20f6c005401394ee06742a28b4080170eb4346892508b6002a008c00700b6003453c8011002607bc5398a6b000e09ac00a89d5003a29a438980231bbe39a42cd8cd71c2e110468085e31cae37cc5f98631003e330c60581cf04ca013c60885d90b3a23a45a6849d18ee0f343ff8195064a069c0ee8b87153223ec0738d8f16c226c426588850f91008e48f88c1075900465358007002a00444ea809e802729ac003826b1cd20b942cd8cd71c2e11046808465002a29cc2f18e57001a29e46f98bf30c6229a45378c8b042e27540118b8d0b3a304400880131bbe007c66181bd11d22d34605849d18ee0f343ff8195064a069c0ee8b87153223ec06f80e7035e363c5bd892500e22c5436580ce803f29a43898a6b14e6003453c80150a02132c028401194d6001c13582e5015a29dc2328015001a29e4539894506d629a42a2819d056a) (ReplayFast.packedGroup 6 0x1d600a84591942327c10f8015001e0ad41be8a7714ea262c02d819d042a025c10c80750bda01fc0fd8409063e1824535808b18260172040c5a9012e13fc203815514fe085203bc2b51942327c10f807f02fa17b40c283f280eb19345354073919a29e2036c8cd0a6d011600388551266241a010c5d9004100fe01f8b2914ed00fe535803f00d2001c4668a7714d203bc1d282eb0bde0f5c31e8c2d036a0af201fc06d001e0adc61f80970b5229ac53b8459007e011430383b70bee0f7419182e7029a1032036c00f012e29ac06582b7027216a422c80f7023a12041948b7280d3011c000403394f2185c29b402f94d60b940438a79128a29ac3b0802f00ea01cc04b8077013201d40178a6b0ec201dc53c894500e60c4c3ca8b8500d22bdc040803306261e540568b8505ca032c4f58907144220cc036832912ed00ce38083db08b217b40078a6b05ca21742f480cb00722bc415b80970c1606cc019822b0e5a147428685130136261c50d862906f1026e5bb8173076a2eec19f86970e7102660348aef0b061164019408794ea05a4349403394d60b94065800f056e129420384130065020653c89450996117c2ff8701102e01b203bca79128a29ac172800f012e0c4c15b816d02ca02c40b48a6f041e13ec4ea85cf04ae095403b87950f56177c34b865301ae19f203bca6b0196025c53c8313056e13840cb88d90996135c5c28bbb0372012c3538c0e805f025c53c8313056e29ac3b082e50f5e020403b8165016229bc27d871f005d020653a81690d2501de3d78a79128a01a4384861680eb06cc3268a6a80e729e4535876105ca03bc03980cb14f2230450b8097056e251440a85fd129a02b428d85d90f5e142c4298a2114de03b45dd407394ea05a434940718a8a1952037c0bd0172083a033c0bd0172090202ac055008d019607881d280c30b2c15b873280871164194863d00da065a006c043007a12bc006405f8c1203da02ec12108a603da02dc5e90599008e16380490a8a19544d980230e990156007805514e1015e5398007002a23d457c404780ae29c40238a6b14ee17bc0538b5514e217bc104402d98822f940164057800e0054539816f165229da028c0070b2e0052023ca79000e233400a8a2f14e625141f1402d82c608e4016403594ee29ac594800f14e201545378c4f190d00c653b84950c3d00b61e68a990ffe2e1c0d281dd03460c9200fca771652003c538805514de313c6438a6a80232fa41dc8be4801f00b45398a19008e1e3400f8547001e004453784ed128a27e44ea8a7708b2065c15d804914d6032c1728b6f012615e446c84cb170a194c08a843b15fa097c1178612803f011c007802d0f1a0e14539400f8576012453b819d0a8a007c4d9862d14ea00b4023878d14e6286416c8a6b14ee11640ce854500920aec06582e5012601440568031006a183c10d800f01ea03fc14d40518a8a233449983730daa050a00fc01114de00b4023878d14ee23145358b6f0f8a1c442a282bb14ea29cc10986eb05b2025c5718713006221243a18101003d00d64fc8085115a0262018c08505ca29dc4fc803514ee22b422c80cb0062183c0918305052e00fc0da8bd70126054c185404794ee1d845354039815a041201ac085115a1e82018c2e5010a02b43078490805f132c270402d94ee29e42f785a90a95007660c801c8053077414685e31cd624a2011c4910285007e3a382c4803b37cc2208bd8802f032c535401391ea1282008ca6b14ee01543b0400d99520c12005c00714ee0674110800a8013058c1e68be5047e0022005ca71056a06741524009970e01dc06d4007801629ac470800d14f2001c5388a6900121b943e6801514e6251400985d9002e1e545c2801f002211046f98ddf0c6229a40068a79000e092c661835301fa052c67f8c110852166c66b8a730012002c53588e10026176400e8c8d03f223a45a6849d18ee385c00a8e690bc6363c07388fb153211ac3ff8195064a069c0ee8b871cad007e41d853307d209e436288990be2223a00eca7114d21f3400a8a79128a079c46b806e802f29c439b87190ff1004e70b800b14d60bbc056825902be05b410180110882377c4708e69001a29e40038a7114d20024372824b14e62fcc3188cc306a603f40a58cff182210a42cd8cd71be629dc010827700261e545c2801714e229a437287cd002a25144ea871103ce1c4c0a888d70ed20b6c03a87e30fca237200bcc8d03f223a45a6849d18ee005c0bd86cb036e23ec54c846b00ca26446fc80630102180200bce17088202b46f984af002e368c0db88fb153211ac03289911bf22f9449c8d8f124a14cc58a80ae8027002c53582ef015a09640af802104ee385c00884411bbe2384734800d14f2001c5388a6900121b9412587cd0c62330c1a980fd029633fc60884290b36335c6f98a770e6e1bb438c8c8d099607e41d688e9124a2d346c7849d01ce31dc47d8a9908d601944c88df917ca24e46d1817b0025005e056801388ca021a008c00d14f203bc534400b800e29c453480090f9a00540068a79049629cc4a28a7714de000438881e713f20dac535815111ae20c41f488170ed21194174826b0a6a1764094802d010e09a42378017168e0e6a004c63114d2003453c80070496330c1a980fd029633fc60884290b36335c5388df3002a))) (q (q (ReplayFast.packedGroup 6 0x11c6618bf3009e335c474405780ae29da048cbe504722a62046c193000e025c02489410d7a1372014c1db047600a4001408988b6247c34f402d9cae2a6420f8e6914ea29cc72b85e3005901ee6ef844100f5021e42480388107335c2c8408188d2272203fc2c70292279a011c097058e01244b088d309020c8c1f780f7000a031c011405f94d222e44998a80805b1ffc15c8002804706640114009988200b400440038006017c0ca407d808e0242006c00d000d01e600f815c80ef03a453b40658b52019453c4075854229da031c5cb0a8e29e2012c0251485004600880628007000c192401f803e011a038c047198618c41a9406d802a178c5394003834e000c0d14043808629e2016c0030059004e0098a7880bf000c0d2405d851229e202cc08914f1015e0018b2880a323d453c404181de29e201fc58114f100f622f8a788077235c53c4039870629e201ac8d914f100ce3ca8a788063230453c402b928a29e2013c94f14f100964aa8a7880371e4c53c4003800629da002c3930aa1000e535803314de00e453a8031004a00fc5388a7305de000c4fd89ef0f2a1e4c056805718a616342e580348007000c019876714de001441282f6800700e453a8031000e2334056803f14e20eb401280570c8628bc53480ef006629bc1778a730b96006c1eb802b00061af42d3806d004e096201acc5508d2035c029805908ee2efa019c03914ea00c40128035007e29c45398945000a00cc00385cb13f200ec46c89fb113e1bb42778a6b0b52025c04682e9059e0bdc6588157061e240201dc03914ea00fc538803114e600940198007000a00ec271830f14d61d9c17b403b807200fc53a8a73006200940198007075a1bb40028a6b0d520b2c22d8097011a1a7c17b803c806729d44ea8a71128a23341538c53056211141d684e3141626643768a6b190e246409640318066001c466836b006a00fc538803914ea29cc4a280050b520104127854500620144001803b062206240d4879515f2042c3768a1105961854617846f0652017453487c3000e0ac446686d5146e216c497849b186e096a02ec36d08e2181c19b403b807229d40198007007e29c402082b1119a28bc5348a73128a00ec08f86d5124a041c467891d15f224bc08586ed043a063a01dc03f14e2010401d8041006600fc538805114d6000c2a28005052a001c466803914ea28bc1b58a6902b21c7444e80bf06b614a414786b70b1205b42b280708077017c3c986ed0fd600ea028c03306d600140188545052a010400388cd007229d45178a6914e6251401f8a7100ea056438e871f113a02fc294828f0b12124c592856514d6014403b8007119a29a408f88cf0622017203bc9e900da0d6c0b6807080eb00e401f8a7514e229cc0198041000e0ac44668a2f14d2251403a803f14e21e543c9805e80eb042c14086ed09de1fac50882d100761b5451b885b10ae24bc24d8c37139a0aac2fd407193c617dc5788451181101b63ca858e807700cc01f8035007229d45388a730b520104127800705622334517836b14d2251401d845b016a24bc61b81f11405017e01f8035006629a400388cd0d6e27a453585cb015a11941574041800a29bc0c34033806a0014535808d0b52172c056846505ee0a7406487d1006500fe53580a7007e0014020405d83fe0c141878a57060d010605d8a6a8073001424482fc806b00d402340338bee0b1c0a78078802f174c041400f80da29e2005ca6b01961c52000c0010016003c53b400b802a29dc0038a73117a17bc0058a6a801f003c53580170bda17a41728a49007201fa007c19d0c9a29aa000c00f00be003c019805d001e29cc4a28007145e080c5378a77008e00041b58545056a328464f87770efa19dc33d88cd0e0201043218a1115ba0ec424d8329016a1b541ce405f94f229dc2f7800b14d500ce53b85ef001629aa007ca7700e2190c1018a6f0cf619dc257805f14f201740078a73128a00cc04b82b5124201d41018a6f0da20ad40ce8071045604d203ac20f02ae116420483310e7e21c418a8b2c80e319ec33b8033012e137202fc033001e0ad422c808080670f5c1ea8033040629bc3688a77033a01c2019c6090efe328464f820314de1df410f87770da20ad402e83db14ee067402d8a7300ea025c019805f00ee116c58a407794f2003c01e895d01ee249448e8235098617b403b85af134e29aa03bc67b0cee12bc04b8ca1193e087c123892d00fa08540a3807680bf003c22c805e80ef094c578825102f210b203aca79128a025c00784e10b561c1c50882471456081418c80768067327c1018a6f19421df43bb82b5012e29cc1ed83d514f2251400786770a6e00cc020864314222e6430481c1038601d424d890708b2215407b807d028501d653c853714222514020849b0da9017603a801514ee021c1ec800f14ea29ac065805b033a025c15a867706fa262c2e9864d001a17b402e807e810f005453b820314de021c33d8677095e025c368819d056a012442f8071165a18240498a6a80bf067403880490a8a025c15a83d90efe008c02f82dc810f116400a407786fa05f457885ed055901d653b801500b6067400782b506fa01dc04b80870132005403a8a7714ea262c01e877e813301745354087819629aa02fc3ed023228e403e805e80eb29d403a801914d5) (ReplayFast.packedGroup 6 0x262c006869e800b29ac00780010006002c5378711186a377c645801f19860efc07e8cd70b3606c45398a77001237cc2208017190e004c39b8429093a00bc63b8004801f29ac6438011003e335c5358009002e09dc2208df31c2e377c0058c8b19860efc07e859b0362000c53780130852127400c8c77186a005438e8d8f0136212451b4007803e330c005800f0002321c22c8017058e29dc04b801114e600bc06580850c2612444b28007146e2582007ccff0106302c358400980020b1c53b80970022000c5398073015e24cc22c8087007229d40048855131601240074019800229dc6ef8df3088231dc00b807f0009005e2b98000800b000453b85450092321c22c89f9058e385c6ef8097002209dc00a8d8f109214cc4928a3701ae2c540038b2d0116001401b84911479005672b83cd14e6039c142802d153209ac0148da30039004e63288e918161ac2008c01f000200440058a6f13f209a404b803b006a227c0018a73026e01bc4d5864300c60972008c00114e6000c05985d9001629bc04b801105d22c645358137002600ac05685ab00ce0962009c01114d6005c53a401194e6000c05985d9002200ac53a879114d500460008061012e16ac4d540038002002c645806b0126330c1df80fd0b36335c60580f911d231942148a6b058e29dc00d803314de000c000804914d60b1c018809701120eb2001cddf190e116430a8b85000602b400883db0076026c04589690e2601fc2488022802300040198a6b0126321c00d8059088237cc1638615012e184422c8e170b3629cc53d80c51b1e19ac63b802d050a039c5a68cff0196016c0ce864d14ba17b40178085134e120424883290a91003e51a83230009000e000809314ee262c02482c7003600cc22c8097115a18540028003000e0ca41b88a7b1469002e535800b11c229d2005c001001e116404b800b003600cc5c2801100e6014400980a302fe190c198892c802300040078459012e29dc41282ef015a228c539802b0022000402a800f002a2ed4000401594ee385c220800b05de228c47080ad1be6006c04b8ddf07b6001c04d848107de013413b86bd00a600046d1859b1986335c0e68c0b07ce0cac67f835301fa304421481d718ee00b447d81b71882020c5b280f91b1e18a46464011802212bc48a885f0616000c194816501490046000800b003600cc02980810139003e0208c8680170044005816b001e27e412c401185de29aa007c5d3001729d4539802b001e29dc0088015007e006453a801500ca00840008a7514e6029c01580150b5600d401d889b0c36190c0cb800f0022116404b830b050e04dc00540198d7a0a4200ac001001e004453b8a7514e602bc0538459012e00541ed803500760c6c04a8287011a226c262813700170004535800b0b4e1a7a00ac00114ea29cc0538459012e24b4191802b14ee082c535882517f6000a008ca6b05de02b4259400f802a001c53b856102d629cc00880010ba61164007401594ea004453940078002116400340118002029c0158042801f000426f87f7091e02ac04c8643012e10040bb814d09b100260008a77120e1b5442a8960800f0f6c018863c80070004182877f127d00060128a71056a34040008e69000e385c0278047198601c40e3801514e601b453480a1001e377c3218003004a29c453b8a73000e01cc00a800f0c8601142a28933016a1b5403c40039b4601746c780fd084a166c127861518222d3413b866b16ca24e40048e568003001c534800100ba363a000c001004a3402000c07700fa24e4000802514e2001c02f8ddf008e330c03881c7084a385c53580fd00320b940568c1108e619ac073826900f609dc0488626800301f402780710002000c4708a6a800701a45c68c1116ca01d42a08938800300545398007000202846ef40018b36335c0008c8b11c229aa000c00700e629ac53b80571c2e2a64000841b009e2d3449c80471986302c5358bf307722f940018463179a2dec5f7899512be1b2c008400380da079400181dd03b6395a02bc05700d101f60128a7114ee368c2af836b14d60674208848b048501de0278191169901d61dc8a73000e005409f823917ca02846ef4057804a29c415a80d304f6011406880d8802329dc456855f000e29ac00a8a73001e004425a84c904661e44185401194ee0dac63c8a7300ea01dc0df81bb011e027a000c06d0002079400181dd03b6395a000ce17002200040128a7080232fcc246804f169a302c535804719862fbc5bd801108c601f40ba4025802a29cc015800700ae02c4012805880af015c24f408780ae021a007c057001d00be02b802e8087015c021401380ae004a02ec05700b9016602b80588167015c13940b180ae04aa057c05705c102ae02b82d2804b015c01240a980ae25b2053c0570b7d014602b80508083015c02040a580ae0a4a051c0570d05028602b88bc813f015c27d8a78807f015c01f409d80ae163453c403d80ae00f204dc0570fbd00ee02b803a8073015c01c407380ae01ca01ac057006900ce02b80328063015c018402b80ae00aa013c057004d026602b86788037015c00d409380ae02aa027cc0b008e330c0498057002a29a4027817114e630745358c1b14ca21c4003802b093e026441b88e1140502660238cc30d62335c4744093991a07e466b88e8809f)) (q (ReplayFast.packedGroup 2 0x322c00f8cc3077e03f466b859b036200342da87130026363c21480070cd600240208018801b000404b8005001629bc38f800314d6214c5dd804b026e116434f40058002000c5398005000e29aa002c005006202ac0548027007a29ac1bb8a73000600c405985d90622029c53a8001012e004453b82c70012) (ReplayFast.packedGroup 0 0x2000c53b876114d5000e002800b14de1c7c0018a6b186a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000800800000400000440000000000001004a0200000a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000800800000400000440000000000001004a0200000a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000800800000400000440000000000001004a0200000a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 77, 85, 87, 90, 100, 154, 158, 182, 207, 219, 234, 250] 0x40004000800800000400000440000000000001004a0200000a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
