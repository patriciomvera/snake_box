import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da394668c5)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x121892)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1101d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc2a835) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbdd742e6)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x10f18d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b44682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10d613266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4d62234)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3945686d)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x107607262)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c728a9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f80e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfbdf03de)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe0dba24c)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c4f89b)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x111e1c436)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb0d5a2b2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd0d9a244)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x103e003fe)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5602c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf8dea25a)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12689c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf0dda256)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x120810)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf63ea)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13625449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x114e22442)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e61d439853) (leaf 0x1378be))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728e3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe7dc8250)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043c861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xced96242)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x102dfe3fa)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a473867)) (.fork (leaf 0xf21dc39867) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12d8aa)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1101ef)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c440871)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb6d66234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17627c4d88b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10960b414)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f82e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x101147) (leaf 0xe2dbe24e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2043e)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb2d5e2ba)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd259d338)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x106a0b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f2fc)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfadee25c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d18f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10c145) (leaf 0xdfdb824c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2c45782f) (leaf 0x63e))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110e1a432)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 13 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xbbd702de)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xd9dac248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x20230440841)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xcad8e240)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1322240c809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd212422809) (leaf 0x128820)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x1368bc)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde14427847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f871) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1025fd3f8)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21d42a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11d88a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc70881)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x10de14266)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xb5d64234)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd55a3246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x108e0a264)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf225c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e638c59873)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12789e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da394568a5)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11361f26a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39853) (leaf 0x138840))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb1d5c2b6)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4728cd)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4748d1)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x144681286))) (.fork (.fork (leaf 0x103145) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x110619430)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb9d6c236)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x10ea1b)) (.fork (leaf 0x17a2744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd8daa248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d83d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe45c124e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x115623444)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xf61dc39833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x129822)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x122814)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1035ff3fc)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc39867) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf7de825a)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1161ef)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f44087d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb7d68236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b8a6)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfe5f525e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a22c448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x114621440)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d639471863)) (.fork (leaf 0x1e61ec39863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11a804)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62744d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x123816)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x14227c1081f)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106605262)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e434859) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4581300)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x72064)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11218f) (leaf 0x145683504))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe05b924c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11161b434)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbcd722e2)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x12589a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x15a2944682d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12266)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcbd9031e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19222424809)) (.fork (leaf 0x1131a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x11762726c)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c6785f)) (.fork (leaf 0xf61d439853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe6dc6250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xcd593242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1025fd260)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d80a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdbdb035e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10d613424)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x139842))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd4da2246)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1328b4)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfc5f13e0)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe0dba372)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13583a)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 13 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xee1cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb155b2b4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd159b244)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11e88c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x5702e)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778b1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x102145) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x110619268)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb956b236)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2b44688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10813f) (leaf 0xd85a9248)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x120890)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f725e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe3dc037e)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11562326a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61dc39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac728e3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc838e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x20220438861) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xcf597242)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1035ff260)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21dc39837) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x85)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf75e725a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23bc738af)) (.fork (leaf 0x15626c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x109e0c264)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12f8ae)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x104147) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb355f2bc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762744d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1422741081d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc3d802fe)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6b056)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3d479873)) (.fork (leaf 0x11018f) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdfdb836e)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x17a2ec4e89b)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11161b268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbc5712e0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2b44680d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12581a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14585a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1288a0)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x116e2626c)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043e879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xce595242)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023fc60881)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10de14426)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xb6565234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x1b627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13623c45883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd5da4246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10960b264)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x104139) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfcdf23e2)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x113e2026a)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb255d2b8)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd1d9c336)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x152874))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc357f23c)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x105145) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x110e1a268)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xba56d236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744681d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd95ab248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1722dc1c837)) (.fork (leaf 0x15a2ac5288d) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12222408809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xffdf825e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe45c1380)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac578ab)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13683c)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac738e3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x122894)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x103e00260)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x87)) (.fork (leaf 0x16a2b4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf85e925a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2bc4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1348b8)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8569236)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf05d9256)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2444688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x10a60d264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfedf625e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1622bc568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114e2226a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4561234)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x123896)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e42c839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc4d82302)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x73066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11518f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe05b9370)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1de39c678af)) (.fork (leaf 0x10e18d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2f45688d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x10ce12422)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x121812)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x3a03c0700d119c32048050)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762744c)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x281c3d643398382254a199c087050a034a198c82b105a08b2186c7670ec208c2184c4b70ece1ce2183c7f30ff225b2182c92512a90bf63da82fc85ff1f843ed896c85fb1ee411842fb8ad620b42a442f98202040c11742f792aa24644ad42f58eb2255a179c32f065a08aa178cdc91bb109ee13d8c2e85df09ec61642ed84f630aa175c27b18510ba613d8c26848b09145a242e7848a2d0a171c24516810b661228b3e85af091459e424984922cda16ac24916690b4e1248b3285a3092459842cb84922cba125c24b16310b261258b16858f092c58a42c584962c4a161c24b16210afe0058b08857b09cc55b42bb84e62ad215cc27315650ade1398ab0856b094454a426984d22a12159c269150509ae1358a7684eb09ac53a424d94ce09d41268a58856309d452a42ab929e1c42154c94f0af10a964a784d68547253c26a42a1929e134a14ec94b097904c64a481308537254c30089d50bfd0a1e30185550b9509fe6218c4504fb1c3c4ad427b9846000461242798eea1de44b6426d837a254a12ac05112ad094e03e8074849f20bc418822c84972c3411b8b0e84932cac596814f829e15c44aa414f92a6053c4aa857512bd091e58d89a11639091659c823b167503ae57d8af913362b4206ec0dd15c9002e0058af515ca0914005826f04e62bd40758aa7156e2b24005827304a22bd40758af715ba2b7c5688ac5156a09e4552424595762662075cae5153a264c54f400b84f603ac1398ab904de2aac1368a9b04d22a2c12482470496093c12982450016375c6ea8a1a8017002c5144245848a28da129c2531481093e1278a4e8497092c52f4247848e29ba124c25514f903ae139826f04a209a41358acd159e2aec55b8aa715522a7454b8a8514ee03ac126824914ae29645298a4702922912075ca6701d6298213dc27304de09445708ae315a209dc5648ab7155209e654a8a8d131a2a3a13bcad11576265a13ac275148608cc52242758492291a139caad04722aba137c25104da2a62128c26f04e60944126824914d229ac5318a5714b2294c5238145148909ce1358a7884df09a4543426d84da09ac12a8a7a84db09a4544426b94e2000c539426994fe08d45404255848e094453642478496091c52e424b849e092c526424f84a6093c51f425384a609546ea8dd3143109560058a2684a7091451a4251848e093452d42478496091c525424b849e092c51e424f849e09446e98dd1142d09460058a24849f0914519424d848e092452442478496091c51d424b849609346e88dcf142909360058a22849709145184249848e28e4124824b1b9a372c508424b8016287a124c2451459091e12382491b9e3734509424980162882123ca2f048b2534515400b92922872004c009139e002a121c009139a002a120c0091396002a11fc0091392002a11ec0091386002a003c0091372002a002c00512fa001a11dc00512f6001a11cc00512f2001a001c00512ee001a000c00112ea000a11bc00112e6000a11ac00112e2000a119c00112de000a118c94f129625a2117c94d1292259a116c94b129e2592115c949129a258a114c00b128e0022113c00b128a0022112c93900150856498800a842724bc005420d925a002a105c8d500150826469800a840f23440054205919e002a100c80b001507de404800a83eb1c9c00341f38e4a001a0f8c723000d07be390800683d31c7c00341e58e3a001a0ecc71b000d06ee38c800683731c5c00341b78e2a001a0d3c58d000d068e2c58006833f162400341998b0e001a0cbc585000d064e2c1800683231604003418f8a8e000a0c6c5450005060e2a0800282ef145400341698a26001a0b3c511000d0596285800682c71424003416189e2000a0afc4ed000d0576275800682b713a4003415989ce001a0abc4e5000d0556271800682a7138400341518956000a0a6c4a90005052e25380028293129400141458946000a0a1c0070942001209fc007093e001209dc007093a001209bc0070936001209ac00709320012091c003092e0002090c003092a000208fc0030926000208ec0030922000208dc003091e000208cc003091a000208ac0090916002a089c0090912002a086c009090e002a077c009090a002a076c0090906002a072c47f0011037e23c80088197117c00440c988ba0022063c45b001103161fd800881870dbc00440c186da002205fc367001102ee17f8004816f0bec00240b585f20012055c2f7000902a617a8004814f0bcc00240a585e20012051c2ef000902861768004813f0b0c000409d8576002204dc2b9001102660b48004812f059c002409582ca0012049c163000902460b08004811f057c002408d82ba0012042c15b000901ce0ac800480e3055c002406f823e0002036c11b000101ae054800480cf029c0024065814a0012031c0a300090186050800480bf027c002405d813a001202dc09b0009016604b800480af01c4000404180d6000201fc065000900f6031800480770184002403980be0012016c05d000900ae02c80048053015c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x19ac4aa457f8cce25522bec66912a915e633289548aef17f44a945758bfe254a2b9c5cd12a10cfe19f89588ae30004373456b847e23622b3c83f12b9157e428895e8abb215c4af454990a6257a2a3c84f12bd11de3aa89568487090c23b45458f2e2562154c14f05510b3600082cc8a871d5c4ab4125846e049219ec33d12b10d061a0895886870d0c4ac4347868e25621a2c34512b1150611a8074805f08cc01741c38386254a1c6c38d12bd0e561ca895e87270e4c4af43918722257a0b5c23b02d514f611f83fe837f06fc4a941b5836a254229bc1af12a101a60018068835706ac4a841b383662542160c2370a91001e00382c086230c444ab453590822572295c84312b914a62e489508a4f170c4a845258b96254228fc5c512a1146e422895c8a33090c49e43198632255a187c30f12ad14563d6895a8a271ea44ad451191da2582004c0091285143e47389608a1b20ec4ae450b91de258225dc8eb12c112064748960885b10b44b0434d869a256a221c00909010e7e1cc839f12d50b1e4a885971122172215cc95d113e110c2484037806e12ec4a8426b858e09ac5818afb02122be2135c50d0572142c1358ad7157e0adc1db84cf056609d427282b114a22604529450d85722b4456a826b0a172aec059450999ce11f467441ad835a2542283c301060608aa27fcb7d0c162dfa1dec3bd12b913962728a6489ab13546ce44fd89aa366a15cc2b915dd133e2678a90876f0edc55044f792b21be43f8879289eb35fc6c084f307da257a279cd7f116a3602278cbcd0cf22f3a277cce70f7633a2276cbcd0cfe2f3a275c61103d608c4002822e89d330241578c0689cf32543b48c96897f198c4aa4489819e26540664413911e21fa0e2c1c512a50e3e15786cb12a60fac028826c86f3051c4aa86cb12a50c561f2817307990afe25987348577166c2d1822c856b24d425f42af855e1b544a9427788262582139c9530ade1222137c12f044109461a987bb12b1092e18a8956849316c42d9822c848f0e3c4af42458b5a169c116412f825e0de44a840dd92aa159c339866681b7223440e84aa817b32541958c968017091c2738245049209a4594824b05760ad4005825104de09cc5848af916162aec13b80db15762be405e8a8c81b72a5455480dd15762be406d8a9c81bb2adc5528ab515962b7406e8af0856b0ad456282bf01d62b6215dc2bf01d60aec56e8af300162c2a273c4cd16a5091e5b38b6509ce2d541238b5689cf09a459282d505ce0b262668b5084d30b2427382b915e609a415d8ade89cf2c1c15c8aed15ca2c1457d899d15f10ae61348adb15b209dc135c24d158109a612682b5158d093615c84e709d209a413584e5049913a62678a9289cf0edc55144e594c2014c53144e3982a001c60b44e198a20014629447f9a3211fc68b44d79aee224c6bc44d592ba36642218d9689a736e41218dba857b37040048dc285770ad456582bd076e09bc55342b58576134c26782b489a70edc55244cf951a022454744cd968e16d45a4427f92b613346228c4304fe0b944af44cd92ae310c3868c44899725542b786cb0cd5130e4a981cf008a0ce2131cbcd04c62f3a1dbca9d06ee2a7a0e0c9550ade1b2c1db41bd92a606f403981c083b325740ec81b7107512f63f687eb12d912c64ae88411406210a257c05900b60872256c06b00c60872255c87f13ee2212254c44312b910c62188960894f206440d822c894b171c4a844a3809a0c3a221c90108862582149c6c305262542250c95102e6254409681cb0365015629c829701a5014e02a805312a5127e1c0837f045512761e783d112d5126e4ab8315130a0c6224cc7730efa08c224bc9590df21f7c47e8492892b257c04280990721124e3c98958892320f44ae448f810e033a246cd5d10c6357a245c88d10fd088610e8989044112262fc8952890f0e544d2838e80ab01542678956890b03fc118800505f1120e30c861d12d911fe3fe895a88fb1f243e1823088f71a144b644798f56256a23ac827104a08b2189c31312ad11c65c18b9888db1e644ac44618f6227643d743d587a61cda0c6c18d07a9117e2cc845d8aa2152222dc95f122a0cc442944599b0e08fc6c444578e0e213a22accb7199908f6691823d1a49114e45d8886885f368c2174451854e03e2227c9c10865112e3368954888b255c1f2831287f70fec6d6442f87f636aa20fc24112d9104e21a89b30855104637d895c832f25442e381970b8910262ab823087eb24841fa43e192a6071c19c840707e626944af889107c1101e4a983e50671100e3ae89d50eb50ff63e2896c87f7369c1208da887f30f744af43f78c8a190c11643f58ade198a0ddc95512b60d9c48c81bb0cd2064411843e782ee08c21f1c14f06dd0f86411888487b7165c44343d5830617120e3c1c712a50f4e3b1876512d909f613e895e878325442e289ef0b850dbe1b78954877f243c489896c877b1be447e883c8777167c35643b98fee1f5a1dbc9550c76245c33143b192ae0c5c4dd8312862f0c5c4ab43af8c7625821d4c24108c10de62ae895c86ef2554283895a86df18ec1b3436b92a21afc2cf836a86db10bc4b0436b92a212e444885c486d3255c118830d0dfe1d6a0ddc7a903761eb21b3c9551232198a1abc2370a9e166c2a4434f92b61c1c3d4434d8f5e)) (q (ReplayFast.packedGroup 6 0x257c12389bb072515564a885550c2e1492388cd3f1aa11b9634382308dbf1b944a9427392a609cc2b786de8e1f2df43088b7e8aeb2e8c5d541a392a625542b285750346112a2a1c95312aa15942c081a30ae9124e5e68687179d06462be8191097d0fbe448887e82d311b40b4849283f70fbc4a941f983f207ec11542f592ae150c50282f48df72df43068b7e8de730c42088c328dcf342c32c8d0c82ef140428a81770af9152e2b0854b05811b962b788b304e61b7e0ab85748ce319c436f46e393a61cea27cc4f904591b86160822c8dbf19dc4b646dd99be33ca2c1c15f02b2160a03bc0770a811b6e281822c82b7147c0ad8524858f0b1c4f184a48db3094411746d59afe0fbc6c046d3873e08ba368c7030dde20642b846c98cea08c2362cbab17811afe30d852688071cac2014435887210d235cc4fb0f351ac633a85010af9067e248819f0a351abe25b873702be1292355c9550aca19cc2c046a9834e064c2c046a7911a1a9637c815d8e6a057439e4695888210b2340c4b9113e1cd227bc959121a13da327c8b7001116fe18686810c9d12c62df85bb09611a362ce85990459123e019848e86fb20cc4b0837d1052257a342c12b0cff051c092467b92b213e448686488cf316641ff464992b21be4324452b92ba146c29586f50ab208c20f7c52b03de1242336c811102608b2335c6ef0ae119a622589ed0af900f601c803d01a9199e42f8861046119962cf888f110d123e148848e8cc7257c48b8954835b06ac4d481ac8cc3072c0e7822e8cbf021c19f4487890e257a209c59f082519661af87f112b1195e4e880370fd21f7c0678653810e2562328c81f104208b2327c3d30cf60c32325c81f0e0615c2324c9590fbe124a320c5930d6e1ab231ac0d713160342319c08301a518c669e8d528c5b34f46a742ed9a66343c176462799d633f2310ccc119b918066608cd68b87326c65745b598de3212271cc6f1915138627184e08b532f4c5f345a397a62fb2272c4e51779166e5d38bbc8b2b2e9c5e144cd899a2e62161c2c316e9163e5ad8b748b1b0b0c5b744e996b62dba174c2e90b6a33b2174c2d30b523362169c2d30b46330a169c2b70b3632c215bc27f0b2a327213fc27f09d2321a13fc27f056e0b4c1748c3884ff09fc63842b78b160adc2c78bfe8b1716242c68be88b13161c2c58bd48b0f13942c48bbe89cb13942c38ba889cb13342728b9a899b0b5c2668b8485af0b0c16b8b7084a708d400982f304a50b0e16582c316b913ae30681e309d5117e11b88210c86117a1f1c377055e0f8a26fc80509bd15ee493871289b7249c2bd44d7926e232226ac93709b5134e49b878088e724d4310426788e6099a126c24d0b850ac61268ae90562135c58042cb849a0b2c2698aea88b3116426a45b78b6e13522ffcd5b1ad517f66ac8d6a8bf7356c6b445f99ab235a22facd391a9117ce69c8d468bdb341c1db45e999ca33e22f3cce319f117966728cf68bc3338c67b45db996e333a2eccc91194d175e6498ca68bab324c65445d185d631ea13dcbf304f517365fa827a8b972f245ef45c997962f822e3cba11765002e0058b908b8b002c5c745c395d20b2a126c5c3049a2b0a2e1cabf15ad0af66d882bc85cf36bc15e42d59b6236d2164cdaf1b6909a61348b78856709a45bb400b84d2002c5bd426b85662d7a134c5c305920b9c16a826b04d22c9a2e1c2b316c516e61598b60857b36cc15e43fb9b4a0fea26acd9509a913f66c984fc88b335d422c45b79ae61162267cd71099d11fe6b784ce876f34541db42ef9a260bba11ecd11047a11fc68e423d847a34a22daccd50b5332fc2d1ccad0b3732642cacc8309d309fc63642eb987e0baa171cc3d05c50b6661d82d889c330dc169427f85d213a42708c3504fe311a270c4e118a913a662f8c6084f7301413d42d198060b42162cc010589138e5fe82b685d3163c17484e317f613a460544e389c630622c7cbe50b1b2f442c5cbbb0b132e942c3cb9709cb2e04266cb6d05af0b0c5ac42cb95fe0ac2161c4d7099a0b5c1658b1f15fa0b0a266c4cd1695135e57384d3957e2b4a13aca5304e90bc65288274857b0bc415e84d31b7d0af615e8dc685e30bc426b84d31b79135e15e8dc488b311646c284d71af9116622c8d8c899f133c6c184d71af5133e22c8d8a876f0edc23f8d20876f08f469642ef85de11fc68f42ef847a34aa176c2ed08fe346a176c23d1a4d0bae17582ed04fe313a176c4e118b90bae62f8c6885c70b8c175827f18990bae2708c5a85c7317c63342d985b20b8c13f8c4a85c7138462c42d998be3192169c2d305b209fc62442d989c2315a169cc5f18c509ee13d82d309d2304a169c4e318410b4617782d109d23042168c4e3183d0b1617682c509d2303a162c4e318390ade17582b709d2303215bc4e318350ace15982e304d62c8c16942b3899a2d3a158c2b105b20b441628b20856313345a64275856e0edc26782b304ea0ac4272436586ca255c401895a890b14141bb85010909117600087050dcd01d611a807b00e90ffe11b845c850f0a1c4a842fb846e0bea1ecc1ef03e61ce21ccc3d9047e0e6418f83fe836327843eb41af92a206bc4cf81b0831b06344a844038806255a2c2c5fb12a5160e3008952886710cc4b0442b8856258221ac43512c10e2e1c5895e8b03) (q (ReplayFast.packedGroup 6 0x8dc298852f045a107420286cd0dce255c1a3895b105a0fe4383814f12be0de41b787a70fbe1f5a416c421080a030c11b85310a5e08b436685708ffb18ec3edc91911e10fe64ad882b0e0e0fe2373c5710e06256a366c531046e14bc11684110dda0d1e4ac834713160d02361c6cd097d159e0288444848f091c4ae451b8eae000c117445b808e08ba149c62f120623c2123c56713ca146a10bc63b122e23c2061c0c30a6214bc4ac895d0ca223f44aa863b11e21fb44ad413d92be04f40928093048d04e61bb81c08187030c29882370a5e08b44ae86ef0dce04e44ad41f18e0e15c209cc64b0e0e0fe44ab412b91fe23c2061c08708de118c2348405083a103c21180c3078a04ac4a8823712b607c4149895112b604e4036821712a218bc3208954842f085c31786c30a661f6c11742938ffa04920f8c1f100da257441641f192b6049410d87ed052607c431d895483e3256c0a782370a6214bc116845b0d5a164c4a9814712be0cc438381f10ae220cc2a44839903e19aa416c5310a5e08b4373882b8e0e20aa3e6c7cd0d5a18ec4aa445b846e08b40a78379105a257c22d833103e215c4419c83512b91f6e01c88028d8702943ed895d071623fc0f8453392a6070c4c181c4827314cc317813902520492299c129024a05e6042821c825704ac06487fd0249032609582910435030e3618951106618bc4a8895b046e05e429185330a6214bc081822d049e1ec434787e9051e1f5c06180c9101619ac4ae483382560a4410d46c392b608dc298852f045a20cc41c895d049e1b0c05d880b0cd520e629882370a5e08b42cf895b0d5a2574328882d0cd520ce31d8954905b1c1c384895f06f20e2a415c7090715030e1b287f712ae011c18980c310530c9c4b548279122221a40ec29704351b0e35b86c3104e14c411b852f045a148c29986c301a618d43f4803712ba1bbc40e48278faa0be240ec8910e69205601c80290385202e383870907291d164ae822d0ca21d12404c7e90fbe0cfa403c22d06621c1c2b848058a4614cc01e47fd92b61ff44ae41398272254c32089549007148c299810301ad198e0a386628fff0abc2c047fd829e23fc31787ed11e2203c4af837906ce255428185310ca11fd634686ac8fe3164c29247eb92ae092c4c2831882f305e43f5895d11fe1fc447887ed12b51fc6092814f046e238440f880f12be0de425f895512b6140c298822c8fdb24644aa47eb824e01b4117895d12b6029405d88ff048e1f8e407891511e1190636586408d7b1adc35e85368fb7029405d895d101e0e523ecc13d02f204920f8c91511e107ae39e815d03e208c20f1cb7d16fe078c0f5822e8fab086c048821e8fa7053c2b782468fa30414083896a8e1b25442ad888f0a3d0d7e1af87d685cb1c3417289568f9f042416547cd8d9625523e2c441067d1f0e3f483650fad1f064a981410396070a369c23b046101ce4af838b072a01cc36946e78ca219aa36ac4110ae109ae27a8b6b12a625445ab871504d62dcc5c345ed8dce17b2176c6d50dce0bb211ec6e7047916e627a85b889c31bcc27042d98de60b622c4c4f504ea16245f642e38de60b8a2e8c6f30ba10ace27a82b28f7713d413542c384ea13d4161426989ea09a2169c2750de613d41698cd684ff13d4379827504fd139627a827509c9161e27a82750b0d0ade13a84f50de60adc657458d84ea13d42c6458b89ea09d42c545c784ea13d42c48be6899b13d413a84cc85af13d413a82d6859713d413a82ca81d713d413a80ea8b6f002c2e344f389e616da22cc4f308b1133e27984ce88ff13cc23f45f58daa17d22f9c6d50be50bbe37382ee876f1b9c68483b68f6b1b5469a47b38daa34da347c103006a035a345c68f0d1608c23d8c0d512fe034a3d7c3df028e09b23d6c0ab045d1eae4a8857313ca12923d4c1bf1356071a3d1cbcd04c22f3a3ccc63b07751e5e4b0863b1232143a3cac63b12a91e4e28084788a7f2bec29f8af88f1b35946b3848d1a9a35423c4cd5d0eae357a3c3cd5d1abe21a443783068f0b09d427a82d708e2133427f8b6a8f070a44067478181a2262406a477d991231ac639461996fa1c5430c89508ef3328463585b48eef0fec27e842f0ebd1dd62bc89f9097d1dce43183a712bd1d761f283f30b8b2234442400b89ea17143b98b690e521d7400547738566002a394c71516a91b56697837d1a6113d658d812f163913ce27a895709e6257c6c086d50e511d7e6db82bc8ebb09ac13443cd87ba0f321d8c30d09320ec23adc4ff16ad1d661ee838a8087010c018802e8eaf21cc43882308eab0d6c1ae896a830f06140c3887e82132bec0848af88e9f257437a873d03e614323a2c6ef09211cfe0b0814904590b1e4a886070b2e0b1a39dc22d08ea15b41ab46b18d622552398c04d0e611cce40b88f08e6300cc017472f92ba08c429586f503e61cf2396c3df07991cae446895c8e5322ec4a941e58e6e079439a472785c20b32392c1f1037211e214dc9530c06159414d4723861a08c437a873c8dc71b8c39e4721864208ba38fc60304611c765be81df16fd0ac65e68683179d093627f8b6b09d103ae12680eb05610bc601b84b9019d09d6178803704e91c6e6398c888e332df430b8b7e8e2f35744398d5e805b034c01680ce8e2b2df40e98b7e82ef256c0bb89548e27) (ReplayFast.packedGroup 6 0x252c4b4858a8b8f252c4b485c6899b252c4b484cc85af252c16b40eb929603aa238c96908e116de4b485b6801725a40058ba117690fee4b883fa885f25c42174991995632ca4c7c969173d26364b48b9c931732ac65a46c98492221a2aec70b0ab90ade33986c884ff25a4655894b04fe170c43682b68eef25c422c87768eaf15dc11c875693132f645d1859a9273260c49c4985911e167c43f498391fa021c4ac498184b225aa2d1c5a3058925fe05a833c92fb224c43f497b88220cf24bcc88d102e21fa4bbc0bb013208ba4bac8170b8925ce37c894890db31fc4368c8092e3367c1f68da0907f2f1c41f45678ace255a4b7c26104ba08ba2d7c5af02ea254a4b4cb93172a18f631e89548b9b354467785cc92cf20cc6aa49658b6a16a62d484e092c71804313494d92962b9408482d68f9f15c411642cb92960b2c3e7494b957602ca29fc8c5191912f625e873c85970b2c075853f15c925264ac87df08d9251e2d882c0928b040c4a04943858a2f5c5f545cd847a34fa162c7b3058913863d984e085a31ecc168443d8f66173213dc7b304f509fe3d9827e856f1ecc15b4243887a090a4a0c0350c6924fe2b6814f0ad21b9c4a9493d9036217a49dc4ef19a515d65ed883f09e215d249cc4a911fe086a2bbc13d0ee608ba2a1c953099215da0d1c955034627642a1476d96fa186c5bf455f992a1db464b451b8ee6146a2a3c95f0a8e28242af49378fbe1f5a49ac6230c8102f664a8c97017a1c82499c8fd0fc524c632186cc8ae715cc4e98524925f1ad4360896c8b0b132430385848c0b18143048306925b0014118451b827a146a477c08d07291d663ac895e8b23046c08f85910aa215a4370431992ae0c644c2824a865b256c196895900021f7c3eb853112ba256447e88ef0df21e7c23648a9911622a4443492b992a126464b492992ae0fac028830e924f1ccc4ae491d923a0b02492c56d0581248e2978248923b053c2b4856d12a6257c1f5838a8cef19dc2bf47b397f20a5c5fb42698f6609a41f98b7284d309a45c543f396fa2dfc5b589af16d107ee1f981fb12ae22c44af46e18ca21b8248dc4a911fa0d0a04ec21b013a087248bc5ab10ad195e39c86570e790d1605080a50689244e05d80b50689240e3ef87e907f202ac19f42dd85ba0b32480c9510d6e1c32398c80d11662234443469592c20bcc34a417d82fa1cc247dc83b04a523de0e881cd12d523be40b83f711e123b65ab858f12a22e1c5c4871516d213a2475c6ed0ae11ef66778cf109de334c30043fd8f7a0ff2474c9510c06155c292427d84fa256a473c087043523966b084ce91c72f3412e8bce888f111c12145c98b922f145db48e1850a17d60fe8280841b124410685348be7258424089ff0a1517b62f685f4876f0edc2fa42d9876e17ca162c2c505b10ace1598b8a8f6709a45c645f58f6617d2175c7b31a890b8e17186f305d631f246dc2e318f123161718c7687e707ec4af88b307e6254a1f6c95b124a25520fdc3ed12ae23140fd4245894e091243ac12110e91f66081883b01a9049e09387d891b324644aa4731815e1cc23d7c1810f5d1a160b6868484a7003412948cf8602233a20ec37508391ea63d489528a9f18ac2a785990581186630c8b7e8b1f16e42c747758eea255207bc2a701ed235e37c888d0e69235648c84ba91a7258424f842c91a3127c166446188c2256a467c3730e4d0bbe68182ee809f013c0174245845a09142b4862510bd232e2b4885f8aa60b022a4c95f10be1c042a445778c0e15da464c7010dbe08c2460c1fd050a087a45ec6290fb51cee39d822c916b254c02883f3067207840ed896a8e77047c08d86250e751a0637c8680915f03ec4c180fc9157129c25548a38bda17ca450c03701ad226e16b84cd08e21c545b4487790ee256c2778958913303ec4c280fe912b016402d821e9113203445886648ebf34ec4ae86311ace11641fd875f085e13f42678d611ac612346a6862c8f6b33bc11ec7b519fe08f2441c8691abd1146028845080c7018c035821e80bf017c032821e8e3f181c38f487b8c7218dc116487799ce0d64674478d92ba34ec69f8d570bfe13cc1fd875f085e13f43c6847e8a33242428c4875894e1bc42b8487389ce255a436cc95137e325a194c7690652255a313c62705d921862c986cb0d5903de02880f690bb254c0c2882c90b714c4297847490af276c356485592aa140434388538afa27a42bf485192aa2edc2788bc117ad1f3e56887ce909f27741dc484d8fae2772425c38b014e0e4a424c95d0aae12421fac3f512a90de61bc838e908b2f345e784ed0d1225b2421c22d0a5d21060828107073e0be241fcbdd176e2f02345c2b1092608c2172cbcd0d162f3a13ec2e504f90f9e0c8857d07ce11e241ec635107702b4057822a90671ecc6a1482d87ca09b23f6c6bb11361462329c7df0ca60fe2384c087092d1b9e4af83df07150e964af83df072504f61d2886312bd01be037813c8d9b14c4297822c8cff03d44ca80f6883b060433f43f98fd21f7c1a1413d8a6214bc328895c81871fdc289406f92b620b4210840f018608dc298852f045a107420286cd0dce255c211857107f21c1c37e8709029e01b4037895f027a1fb41ee837912aa202c1b7863b016a14042c0822f000608c43398683044120b6210840f0186)))) (q (q (ReplayFast.packedGroup 6 0x45e08b822e87470e8c1ce896a936308f44d88cee94c3024c10c477b830a1ab220fc52d0fbe1a1439e89c310be1fcc3fc877b083e0c9252fc81b10321b3252ec7df12b61cf43eb836510be1d0c3c98498946f062451b4a5b861e0c6c3b486e294b3023404b85328bd7053c2f5826c94af19e44ae4a558d6e207212fc93516d503064cc87d101821e0212dc25f04b608ba342c7df0fad0ca60ff8684849b093439489d0864b014419483251331294e2b886cc94a31b1c3564a4f8282075c3d449fd92ba227c3ef830508da07ac3eb87a10aae14340d381930af315e42bf89fd12a9220e4418d5c80eb080c03a4a17929e285a526c08101ad292e298852f1431291e4ae8557148e1432524c0a10152092a3a1c27d0e860c3a523c193034e15e2120c241090529160ff82030a0d09362c789d1049a21d2521c33103e105c60de817094831f7c4e14a3f947a05c251ac46f016228d2361c12f0d8528f605080a9063528ee05080a90621285631d8651142928e605080a9063128de0c0822a946b061415388e08d93223440686c893bf277c3564a3397ae0b42518c683125a25ba517c59b05962782516c0eb05962b9428b8ad09413231450446698cd22552515c063045d2536568894c9453328c2ed4a2789c2139427885a8944b21142d44a238df21cd23a1c7430e7928864ab8c7f09ce25a2275c4930f4613aa50fc6cb052e1ab2358c6b10461287605e823912551b5e3fc891f0dae002216ac68b00061bca15ec2d50579281628a8a0508f1279619882168acb255436586230ac9168e2d189e5058907ae0b481eb08d927ae0fe89e7816227aa4ecc8db19191aae01a81ae8ce7279c4954299852e1a3a121c299048515964aa85650ce61aaa35cc7b90d71112e4ec844a943714bc2534a198cda19ac1164a178a6214bc366866d0de31bc40f846558c460adc32a454d8a9a0b022aec4a911fa10b2173c95f122a1572164c2c905cd151e4af856f0a8d285647e87da94271ec432c89c08d57112c4ec86aa90a321444d14a11938a10b24f5c28902de27aa505c0eb09d128266468a0799462632501ccd10c01262e2208087043d157e40d86370a9a15844a342e5939a22142af85b505ca16a227bcc6b1315034606b80d10c6a022427b4a018fee24da4ffc35b0f61151e4af89210e16151a0f3cb7d03ce2dfa4c5c4e3139a22142738c810b6913865d18bb709c1193e48f864e93032f345e78263130113ae2758b7c8b9b17346b048fb9aba146c6af478d92321cca31fc2eb0f1913d63d287f909e91646009801511f510f6091863f0b210b8e21e82e284f709ec17145d1887a17421fdc27b0ba10b561fd82d485930fec16445db9316176a4c7c98b199526364c58cc885670acc4c7426984d2263a168cbf105a121d65c4898c8b0b16144a8485f8fee255c1b280510625189608e88748b4f204c42f43758c4a169a093c375024d1ebe3d78952929f18dc409856d0cf104c60978130855709f415542a380a60a8a150c05305411346029894f09a125de035897693f700d408181cf008a01a24ccc7d1133225aa31cc9550c72140c36583f48d87080c03d821a8b8f0abc07c450592aa141436142db99e6334466f42cd85b60b320b8c2f901f101e6045807882db05c40b6822a89c3171c270499192aa2484365899093f32f5c2d1458999a2336a1fbc3f712650b162c482c493ef1fdc42644f589ea25524fac4710b2927ce3ef87d6932315bc3ba45b38b66273a135c26b131923b6476898c910b32844c845b3911a16cc44249ef855e1ab24f6c95316d61c5413f49eb854e0a024f3c23b017927962788bb8851f073414749e385d63552152c0530549217e312885e93c32d5c4a8895316d61c544e549dd99122732442c4a71109276e12e816a93af00d40da49d597de0b424e9cd5d0aee357a4e8cb871319273e4408a0b10f913ae2758b7e939b327c4c849cb89d211c24e4c1ff040608aa4e1c3650fad270601b8734937f18ec42b49bb843a267c10f49b983fa2f8a4dbc47117592596238859a8b8725942e149b598ea32224d8ccdb135f327c4c88cc4864332541908c968ef31de44c849ab8de60014345460d96fa2dfc0f182390c1926265d68988922f18f40fe89550d96245a4d3c2c5175a2fac4c4cbb710a22f044c449a599b61ed24d1cbeb058926862388bad178101e603c8540933b25440e7803b035d171640685c48b17162c27044b5896a1cda14dc9530d960a6a301cd5d0eae357a2c2c6030aae14a229bc58512a50a3e147853690bf15b442f499b8b3e209a4ccc29f01f1265e26a84c0932b1fdc3eb499392d218024b8cc6b04fd25a62da85c28ddb1bb40f8494b8c762182472c56905811e4e4ad87b90f251ece5b487b312a5169e2d3856912791ece2c687b28eef17e4419877680cf019c117489b911a221a3d9c4710eb60bb23bccc8118ea32243bc47779aaa34fc3afcd651aa223943bb460d8c1a184411846f3979a25bc5e744fd847208c227ac7f30f4e19c42bf442f89fa10ba176c9691296226a174c9710ebd09d6655894b12d21ecc17686f304ea13d41748cfc8f1b25c43c6478592d2252c3c245c39956170a2c4c94b12d216222edccab0bb5115665584548587252c16142d39956252c4b487b305a513964a5896909c9161e4a589690b0d16364a5858c8b17) (q (ReplayFast.packedGroup 6 0x24c44ab484391ca14c44214931884210145298087067d197e0308951148e00042108405126223c44ad891512be233c4ab87f706be197a529c7e90772256a523c4110922227c4ae4a17852e087a030c06112b9283e4a9822f0cc227be0428532937b28e41a380b7014a0c6244ec0890fa902a604380c9060901864f7889d00c21084202840f0846271c04380a9113a148c043829101661a3c21184050192262c0308421081e271c03589770f6e256c05b80a512060ee44e18957062e0c14028859112a60ddc4aa86cb137902a61fc89c312b6021c1fc852f016614c406483b912ae0c1403c89550f6e18ec50a8347014202d4054831700a2254c3e9836693df2564298852f12b628544aa49bd8fa60dba355c6ab045d266e14888e69313254c330822f028214ca4c0c5310a5e1176198845d045922fe04187b086cf16441bb89550d960d9a44ec95b12ba227447f862f0e65227648c895490931644182c507060901de04580768fff23fc32888f08fc3064423e823108f21c0415c47958a6228523c9c93512a90986381895a80cb23fc3f1406180c2257400088ff0d9a20844ad87fd12a901863c98959010e1e4c2108405081e108c4e389bb00c226ec4ac8001013e0b3c03289bb0fc2098400c87b684c32124117406580ca1eda030c33f00c21e5400b801512ae141c16687b680cb255c4ad806500b6098429689551262246405986cd113224fc3ff484980d6256c1fc83b890530a4401a84888fc30a443ea47b78a4602cc14887d50d1e08ba3cac7e90772256a3c1c52301661e0a3c9c95b12ba14bc2988a1512a91d3e44e843e8e8f1be4390c88d0e691c76507887e8223020c1ad8111019909362dc895316d62dcc1264705975625545e385748a8f257c45f854680b3016402e83408d33255c3fb870b08ed01860358061068119f616585b916e627444c4428f851e254232ac953038a212c33045a3911e21fa27cc55309f1161e2c385a28c0f2b94084858c8b8f19f42df456198d6288218bc957062226f418b453d864e14f22aec7050cd515061b886e68a770034179807f0a81078e5be8b7f03c6254427f89530e3a298a07ac3770a7603d22abc071011e14ca28cc63b0a1d13ee41d8635052e1f0c241c4510f290efe1df88f088e32b44572810909c10ba66a082e8887f1f8428c42c5859616e45b989d109d211c44c48ba3058a2eda204c8a9060d0ae64ad895512320d9c23c814f04fa0e2a123c625045906c625b87aa80af015c4ad82b912b9015e02b87df0166181c1b281b112aa188c028895f0d6e0f944ae855b121a1be444f86a50a1a1d3c37186550e8e13ec118895b0476064c10585c7034d07ce44f8a2280af015c297853103e6257c4ae82b912b5015e204805683e70dc42b0895a80af015c30383e512be0d9402885310a5e1f7c4ae83bd11fa1be444f86510d4a1b3412388490dc620e40f982310e8e09f411c83110aaa05043b9839080af102402b4325864a0c42204c95d12b60ae650b89548417040417c855505be0c4202bc2b9016614b429185310c0e255410580570d321a7c43d895d113e1f7c37c873d0e8e0f944b08301060627241b2895512b6257c20481410c4a09f4415895f089a11240a08051062212541c88325012610fc110440992ba227c3ef86f90e7a1d1c0fb895b0ff20d9420487a50c4910263ef895d113e288c01b86f90e7a1a9418083e5081208e40808081115e035c1bb808b05221c942838a370462051c52388e90aae241448484830a65015e303820b0b3e0ae429689610c0e256c4af8365146a01443568057078e1572241c4830a4910260288555062209f416f8793045e0be4457806906ee19840ef872508121492105c6b50d82257444f87df0df21cf40fb895b0ff2297c105408d946e02322b3c24f13350c764c0831d04c5025e07c809705f11556195872083930be4117808b1131028e2aa822a812f028c2b3408d812e02340e4434986a20d223a1c331124915564e4883b00f10a1e143855506711146028845113de03e2354c3130147028c18745eb80ea28da057c2af0bd500be057802e8cf311542f0441f93921a521c7c2ad08850ae615c895b12ba258447e88d512a90ae64aa895b12ba285c4ae8a5f05710c160be822a84c72f345e782630de609641918828834f069c22586a88573257444f82b90fbe1be415f895b0a5e02cc4af805107ca0c141b28684860b1d0c47586cd10f61a342a886790922053c484846308de11a41f283c9083e0e3c35a86ac85731edc4ae82b906e2257c18289548f6f256c4ae896111fa23544aa45618fbe257437c8a650fad0c164ad8a1685730ae44aa895d12b6285a15cc95512b6257415c88fd0c761e3215cc95f00a2257452f895b12ba227c3ef86f9057e0f943db868506ca1d0c4758a5310f6154433c82b90ac210cc1828a5c8f6f02cc3ef889f0df20f94101868506ca296c51182e1006e1edc4e449fd8d6e156c29247b7946e00ba378c9050f6e25ca02bc2af0d9619fc3d780570a0d1a0640886f08abb257437c8961148a09dc216855d088227f2303c7df0fad16ee303852889631fbc340420d8a2e2b42105c95d0df21cd439e84b10b76082c106896c94cf15b42a74a6592c225741de88fd0ca21f3c3d2850a877b257444f855110420ef246ac9610c762352531c1d7045d) (ReplayFast.packedGroup 6 0x101402e812f010e108c030895112ba156c04e821d0aa21084207846308d2271c291817106ca1f0c49b852f06860cfc29880b30d9a12b4208845d000220e4094822b04fa03ec24380e9006225da0b8c05d00c225444ae855102e2012c11580010d9905c64ae852d080a01740978087084601844a8855b0aa2103c2318469138e029c0b886cc806300c43c042b980ba01844a885510d9a05c60b88838814f0874298852f014e1b32130c7f707721c0c201857084ab0a5c043821a80bb021c02e412980da1b5202ec423080a01844a8803d14aa257415c8953007a1084202842300ba0404094806b00b60fe429680b3138622ba02ec03d080a108c12a806112a201742cc859d113e098447f852f0e8909862978405007a108c04e806f00c2254402e859d0b42227c15c89530a461084207846308d2271c3468001107220ec036852d04c205c407880e90f86270c520859106860354481822b019602fc01b803112d6149c11783d703c227ba130c0fb014d095610e88ff12aa22f44ad417180da103c21189c704c209f44ab83e5061e141c2c8895b07c620aa07dc9530f86270c1fc8903019602fc4b583d7067206f4402822e814f20e413e80011076254c07c80a700460b9c4af8841090d029e07c810312a605c412d83d70fa101b602883bd12ad01760308951113e147c259805d11be1914321874480bb148c0308951113e147c01b803d080a108c23789df0d5a02cc157806d02020354094805b00ba03ea036c46f0d5a02cc4ef80610572148c01e8405081e108c2318469138e01bc03682af0a5e254444f851f096600dc29280a712a620e413e830b0132025404284870f52157412a40a7855e14bc4a986cd0dc2053c4aa894f014e24fc4af83a5070602641178045058101b610e806d11b2256a094c21d11fe04a2185c83904fa0004173895f090e210406a87e909f61f5c4ab87f712b50b9e3778123100e256a160c1df037d0ae601e806112a21014211846f12aa04e649a881d129504ae1dc89bc8253256c3fe895480db18bc095405d86ca0d7a012c083004211bc317806112a21084202835f0686255402e8024807b197c0308951080a103c211846f138e256c01e80710122023c4aa895d0c761f6c47f82b912a601b4038895512ba024c15c8953074a253c31d87db011e04a409c853112ba01c44aa8093046a01fc3e68953074a1c2c4a78a18827308ac0258a37038607ec1ef8981106a0b9a036c957027201442ab81bf146e1684157807f142e1ab201ec95b0a5a0b0432f806112a21084202842308de148c043806d007a255c3fb853106be0cfc05589550c76246402e883b004a08d42c8807706ee08bc28a851300061c0c23e822d0d1a152a15cc0870f9901764ad89190a621fdc11b806f06b2118428a87030db5009617c895b0fee0d7c41d822b01aa034c0128031052e08bc02e83590a5e03fc23082af0e061fd201ec95512b60b042108523010e101401e833f0fd20ee40308951027201b4296865f01fa0d943eb4139923218ec0fd83e507ba254c4af85930ade115c42140fd884210142078423138e03f401080b7017602944de806f072a0c4428380510b2204e44a940fd8166256c48c846f0c76021c0308951080a103c21189c705f203f44a9894b126a1b2c14b8063131608bc39380030b2221541bb87e081fb02cc4ad89190c760144457837700ba08bc00180f907c60abc25f819108fa11e415c882b0ada1b32023c00308f900f6237863b00da148c043895b0a5a01844a8840f08c611a44e3841101560cdc52382f9008e14c4059852f0f96034c02a828d1296254c028803d055e1ab42cc868d0f9e201c415880b12be0f8c07e895d017e227c1d18534807b254c02880ab05f20cdc05980d50822256c48c863b11320ddc02e8513045e09f401e803b080e0f142d08319123a257432586cc808f01844a8895b0822291c32f840f138e011c195883a808f148c03680ab05f211bc030895112b610445238337010e14b4160865f01a60a5c4a5895313861f5c457805d008d01b6043895b0a5a0b0432f806112a210842028347068610443f483b912ae255452387d712b6246431d8421010e10141a187e90772255c1a3841100c2254420789c706ca011c11c810106260c0c05185310a5e08dc036830a86270cac41d80a3009a28fc18980fd055e0ddc0c884990dc50cae2088951046e01b444882bf0a5e0c2e366882b0f9d011e1b2895b123218ec1dc8957082201844a88421080a103c21189c700de20ec19585070dc616442aa83770e4a116c31d8051008e0c2c4a9822f0fa60d9a22dca3b062e08bc17c827d000603e415783e68657255c19589bd08b50cae1b2895708222924189822f06561b8a3e9c0b50fa5291e31d83e507ba254c4af8593108623942988121100d1c9e17c806112a211bc037822f045600c406b82970e4d1f362c980910f9a0a5c35b821e926301c404787a885830b0431d895485830b043ef88eb0fae256c3d288f111fa2572393c94b12a90ef6381895a85831b3403083bd12a1029e160814f11ca249449f8953014e0e9232fc06112a2000432f83bd0d99197e000806112a2103c4e3865f11be1c9c04f852f0d9a1a34160893f12a91c9e32f88df002e000400a806112a210844e389310a0e1c9c4af852f0d9a1a3449289549263))) (q (ReplayFast.packedGroup 6 0x16c42d341a3834625822cec0a719d10a4e4a981cf052510ce1f689190865126e4ab822f0aaa0b7c24d458785de08f41db863e8abb21041cd83a10fa10f3618183cc8aaf090c1e8895d111a092443f42e5939a0b9464b454b93e2149a15ccd5505711466662867313990bee1ae82fa82cb16040b284be83e712cc0f944fd904a1bb20e3c953038a261c0e344818e3213f40f143f5845a1c0c3e74273894e19920fcc2b70715068e40b848082f728144ad41278a12000c16e412592b60bf437f802481c314c44ad80e112c2255448c86a10a5e093c28740e18a6214bc291895d12aa09cc4ad844f12a61a84351812707ea1a8c350844f12a609cc4aa895d024e11bc0bd844f0346257444686a30d3a02cc350895312b609cc0be82890a321b3400086ef0ae207e437e8281024a01f412980e1142618d2092c12506090fd611689570e061bbc2b8412791ca232c09780c4824b152c4af812706e20f742b2827d1152223444388b90aae255432c87e50fba112c33880210716053c1c881250aee0fd22abc7d702ba1e94358454b888202a22a0c3ed12320efa1fac12f0a6909ce4ae852f0a62129a0d1c95b089e254c350869d0d4614bc298847512ba22cc4aa895307ea1404490856f034609cc11886670e02216229dc8bb0a2102fe04380be8a33148c059828902062502240c8ff09011446253889a889f256c28880b302f61464153844e8a3325544b08797106220bc36645118a6214bc237896112aa093c3cb895a89f7141c18a44f38fbe288a172c9cd05ca1dac64a44cd847a12be5018cf0895b1b1c1fe44ab810e086c49c84410a1512664b08a11086111fe42687d701661fa4225445d8952249a22dc14f097d115e4a8868d0a3d113e14185f4800f095c003444b85f222fc11744478246047c09786e112b910ae0b9872c81d30b2c07442ed8f0a0bb44a8442389262552159c2b316fa09a43dd8b5716aa26b45bf429d806e0a72105c20b12ad10862c382c4881f133433e440982361d0a018c4cd0061101635789508807048452143f98452171a1f7c54112bd0f8e101853a834f204403041938326069a121c35d04850f5e4b98958878b07ec46343bf92c2113c21543bd90a6255201ec5a5007901de056807687172554225858081eb0abc07a43838de225621b3c687146105f6181817c85bb0b746734359803a00640f143478046007c0f14345806e033a19bc8b111350cc645886c886571b4c17c41ad835a254218cc51912c10c4e11d850886232414484896c81d31ecc074430b99a2258a17dc3d1088d0bde4ac8087067e0b9e4ae881701f90ae64ae8d3b05710b7667488770db10ae669f82b885a71c7c29442c182e6254215cc95f1a9612343af429380920ce2137c953054e130a0dbc1b703721ce212cc1a50342033a12ac1010c65093648983450721042e16782dc800f0a7c085800680570714015826c843f1c7444041bf815e26a40df41838306258210ec8171309066612688ec831f25840c1c8d5141a1e5a0bcc8d1045505c62cf83ee827333842f488a30bf213cc15e842f08fe35946aa883305de04a62c48cf481fb12a4220851081f7223425540e996d2254c4a88b5509fe272a065c8ef07150316142844103fa239a05fc1fd08821f52053c7bf0f8e25b2036cd4d05d6355417440618dde07c202ec80f12b9005e298852f12b611bc030801712a2254c4aa894b0d8201b42378061002e25444a98955126a252c202842304aa04bc127805c80db01b44ac409d85a6189c13a808389de32f2036c6850b2614c4297824f11521fcc35a8693077e23d446e8408807b190c17d40318cfa268a00bc06112a2005c4ac805712ae28044ad402592b61fdc2304017802e08d42078423138e14c4059825300fa0bdc1bb895512b618ec018806d06ca14540128421080a108c041805d008e0fe43eb40258afe053c01e80250459020e328895c80df0a3412c821e808f09441378199008e25ba036c031002e01f44aa863b0846256c059825306ee0bdc00a806112a201bc0a783e306de0d9c348869b00da1fdc28987030d9a117c4ae406d8a4614b4059806112a21084202842312ae015c1f28051090601b4498817880db0be407e806c80df01bc0308951007a117c4ae406f8846005c059825306ee0bdc2988235081e271c1168025002e256c3fb895707ca14c411a840f138e08b4415883912b901b651d8340807b063c0c1805c8063005c4aa863b05ee14c411a87ff12b900961a7851304fa1b9a00bc03100de04042988523016614b4297803d00da18bc037801f0302005c21189c7083a04944aa895f029e198c19889e500ba0a4c32685810afe0abc1bb8899115e255c1b28024807b01bc0418421080a108c04e4031810e00c44aa846f00c225442028423027214c4097803d0a5e093a04ec06d095e12b445783f9138501b6097803d0ca22572018c03100ba2574410881f0d9900c64ae852f0a5a14c4097803100c22544202840f0846118c23489c70aa2156c32882b90d9a021c0008839146e01b4053403180c225441b28031126e256404e88310061027602e855112b900c6366882f0d9a000451b8a4112b21f0c030895108421014207842308c611a44e3805d010e2574018812f0686156c41c8957017e087404e827d0a0e0f9406587eb12b625ac062880a8063) (q (ReplayFast.packedGroup 6 0x14415381bc8c9b274439480ea8c87259439484208c6f198411781d701510dce1b982e10eb1176e4a982a70dc117564fe89508b73275436c44a392ae141c251822a8b6f1fdc4ad459b8df21f7c39e4599976e259225fc9550d9612fa2cacbc1146503ae07589d110ea0fcc505458f85ca2dcc43a86b116ae282a2bac40f136e2d5c27f86f116a90d3e2db834e86a310c422385c905820d42161c2e5058515ce652898c8adb32944c74557994a176a2a6cca3131d124e46d849289f7236c64744b3918a124a241c8c5191d0b465ec82d088fb2f644d1445d978a2f72159c2b3175d115e1598bb080170acc005426984d22eba223c269176110c6134800a85db0bb42ca442185da166a207c2ed17590b2e165858e88130b2c2dc40eb81d6163a130c26112ad100e34e822c8317062c3bd411b8236111a1fbc40f084100f62d5803c823b04744a943f18baa254a1f1c4b312a50dee47e866e86a7242c3f641258286049219bc80d066d0bee14a82fa84f7115c4a9425b88622582109c8130a99064e0c98954841b0834572419997c62dac1598955176e084c516827b0332096a1a7c5c9069d0d464ea827a869f18dc13d434d912221fa12dc25b13a90c562d5869285cb03ac2dc42c192aa2edc278868684b72ec45e2857484ab2b9408482c284a30acc5d1800b175e1722109cbb712aa002c2e585c909e22e8c5d741bf86a225420a8c057058103d645885c4819331fc644895718d60b92054c57312a1016e32c80d28027004c1f1404792a60abc0a781be807b1b2c4df401592ba05444ab8047002a256c01e8507046e0caa01ec047002e09444ae895b126625640a8895701521f8c4c185310a4614bc40780150e0202cc1958123046e00f44ab817d0426254201ec2f304560b3401e841712aa15b44a7895105221a3c2ab805b0522048c4c18051062a03241e78249088e11f44b7825b0afe0e2c3e8837b01e9016e28b8952807b256c4ae832b046e02a4128893312b21f8c4c184a900ca14b4291815112ae011c00b8015016600f44ad895d0656253c4aa403d92a20a44347899b13761edc097825b0202016c12b8255007a22641ad8953055a127427d40a984a225744ad893312b21f8c25480650a5e05444ab8047002a109c1bf80a912a20cac109c5990aa2084a195c6cd0e0e292a128c6430d9a256c383883912b907c60f886cc842f0cb44674213881225520a8c15112b90706043844100e90546407895b0e1622c4446888702a216c42978a18808f011c4ae40c9855a0d8c1f8404792b6011c0d386cc80eb07fc06440478b6225e44ae4015802a25644ad853112ba1a041fb4015904601f4006801305e608d400a895b0e0202cc29689550c76011c1b285310ff21fcc10b845d0fee1f2c03a895b12aa18ec032895c80eb01d44e4807906ee07044a982130492167c383840312a211e420887910f6e0d4c1a0421392ae1c044ad89550c76117441182170a6202cc10989550c76208c2b68409025e266c52b895084271b34383840308f210443c8821303d20d043e482510f6e1b9c4a88891125e10141958482808f003400982f30166011c1bb8074808f08d4380834f0492255431d882300fa003400982f3002a256c366821708ba0d342b684090f1615fc32687d70fd2272402383428dab266c148812d045e0be436a4167813208820b1c16302ce15f238ec7390e6e104440447098c421ef2380c91512b51bfe3fd87d68dfb008400f82f9107912be65e8621095d18466ae8d5f10e204f45be8b7f06b2120430189510c221bc638a89528ddb067c0f546eb92a623dc0b985328b6b11042a5c431002e0dc421b4543939a221443685b48887021c3ea43e986c60fa422145378b5214a61ac876d135511f625488ff1306086208fc121023e1b321a8c54b0a5100e623e895a805300e401487a886970d441a588f689670144203445782e6008c00f801b07be262208ec53713d2150a08cc951023a046444f84b308ad1b9e452888b110d07061bb81c08d071a0c4aa46e192a6014442e46db83f60f7c4e746d9892631ac46242b99a9617e415c46d5806a0362358c95316d213fc36946378e0a27522ebc88d0dde1cd2218c431138e0db22eac173105916fe01982f28b3b18dc4a3415f82be1ce2074c0e90b35145e2d5873086270c4c16e44e98b3a339a061c95b0e16030a1bdc3650f8621343d8432986f60ca225ac1cb025a276a249c5d50bae21b4646447b97b62edc5e243f9859613a2186c7650ec60fe423d85be85631f9c158849306190fd65ab84b50a2e2b4408482cb11da1ac41fa4517922e12d613583f513c203ac1658ae515a2145a186c30d096a1c8a369cb7313a11ac6296891715ca2b44176460b93aa07f45f143f583fa2f8c4d34201844a0804109896c875314bc29883f4874725ac1d488630746257a044c0890e1107b60f6860b12a11abe3fb87030a251a7637e86eb0f9d1a4e45d89ce8d0f2f145ed468592ae31fc27389dc8cfb157c11844818eda1202337c4a913060cfa0d9c88d110d024604880950365199e4ab82e11251158e11882b70a0219ba167c95300a2254c0a383eb04d90b3616782cc8a9b158c2a641d383a6185c4a84663834e08b232fc37d075a25f207bc89500be03da1f8c3f1088517d602981fb0bee09b22e7c55b0b9d171e446821e8b4f) (ReplayFast.packedGroup 6 0x353467d82ef076e256c3c688111b221adc35986bb16ae13a45138a21072208f41758d550bfe01b43138cd10c01054e2a9895a81bb14b444684f3028a1f7c35280dd12ae0a8c26c82b5053a167c02b87eb0a5d037644686f90fbe1cf43a480dd1036206436640dd911a13cc0a286f90fbe19940d985e30bdd01964db840f0b1a2d5c3208b6a80c301940aa895f12b6171c4068061124501964ad80651402256c4ab806502aa257c28b80dc81e722c436440dd8fbe015c37c888d09e61bfc0a285ee80cb256c03283e512ae055406e895e80cb01940aa895b12be037640688b10aa606ca032c95b12aa05544af832b12ae25640c3837f07020194197830480cb061c69d815512be0df4030838106fe05cc38a8955124232044ab862309e22edc65e895915a210240298065030e0e041bf815512be255449089570c46256428287f501e62122032cae504aa04244f3830500ee16444e88be3046a33441bb844706a226442be80dd05822dac33a892b0e16181c2ec89b708aa21444ec878503860adc0ab8153057233ec66f85e9114624ac5f1895f00ca36446408957176e255465e848d15a22d5c5138c750ef23224662851905de07bc6358968865725444a7832a85731adc44f868d0b9d070e00285490cc2070a0c3c15512be01944ab8959034e05f40c382f3046e1b320f7c4af047a0bac15c418792b2110421640c39242140c061415592aa061c0aa888d0fbe1be4297852d0b66052c2fb87eb0b3e17ba0c3c155030e28044ad4187911a1f7c37c895700ae1c245118145053a130426a82a30dfe256a0aac95b02aa254435b855b02320cdc4ac8155030e07ba19bc59f0a5e1faa150c64b102614aa12fca670e0d06f6143848508b5061e1b8854107be1fdc4a8855b0d6e046444f85dd0a4e188c029878d0b3e14b429785d501660a9428884d9114e1d4423981870d5a0abc36387af047606f41578287090a144a0dec1890d29061e2538187054e0a1c13681bd090a053c357893d045907be0aa89510ab61adc08c889f0bba149c02982a109be23340f7895906e215044a8855b0d6e046444f86230f1a167c1df85d504be206440d86cc84bf1994104825f12a21adc31180b312ae0fac0c38727054e176c14387d3090a116c36787e684bf1ab429786cf078a069c39d41ef92a2156c35b81190b3e1fac297415583de05542a9852f0fd6052a0f7cbb71902188c0aa878d1b2222346b68715197a13c467d8ad1081233440f780fb00d226142968b6b04d62d5c5728607088e04244f389b7058213945f1819910a21c2c2d4849313b21de422a8785198a04e419541ef9032206c36641558e2a32f42788ad10812014c1ef8173111a34ec0f7813702aa055c0a98afb13ce2f8c12f844707b2132426284c716d61f045728607024e2edc1a882c10e1626dc428849308aa32f43118cfb15a21e3422985531b222d5c19b8cd1144e35342f08c7511461a7466f8cf305de20cc6aa85ff0a5e14443a9861f198a336c677823d09220ba21ecc95906e2255c0be880707b1204e41086cc8923189c2b0860088a71adc2cf85ce84bf102416589d116ae097c5b941ef892225640f7881910361b320f7c7f706e215041ef862313ce154c22981b3114e22dc40886b30d7607bc483896d0fba1f5a408c1b30ea2014c3568047029614bc49e866b0459154e2d886d10d9914ae31188ff0fb512461b8895712b2188c3c6817d07b30ca434a41ef8c46014c0f785590aa6191c2be85010a0608c42958403028a0f620f7c623092207bc37782b70afa1404118855f0d99201e311878c8fff2b441658109081e214451a8be28e13056438445ef8d4a1cd415289970539070e029814f0bde070a3fac053029e17bc1f847f18a8633123e2cb730c9918ae31585b10d59187e3a487530f89019631780648bbb25442ee87f0847708ec0eb861e8fdb27342b647eb911a129c43f47b78e921d4c3db47c5992e1f123c6c8ff0f191f9e10483c48fc727643c247e198e61a723e9c387071209b23e7c9b713e91f3632d865d0a25149e0ab81530a4d1f1663f89dc8f7b264c313469d89f61a723dbcc9718fe28223d9c173080d1e4e0588be28f231fa43eb478b8b5614ea004c80100111a1e3438d3e8a3333cc09488770a311e163be85728ef72e8c3494773872208f2163c4b7058d1dae4a884ff17c62d543c9847086bf1fdc1af471f889a11244b541b192a2227c474871f036208c23b2c10114991d8e04387c48d3322c434c475f81ae016c01b8a2280d316c443f4049839e0124034448398e6120a383c22d0e0e19aa3a2c22d0492249214cc6ad10ae0a6214dc5930535138e63a84e28e13054c39c43918e1212ba1c6c95f071a27141c84743828e2554179818f12b510ee224843b0a951cb604c8a608e4f0fac337464b8dde192a2bfc865046115f62be83bd008e15fa385c109058619344ea8a330c162f8c5e089e716aa103a380cd5d10de357a05ec0bd10e51bc651486450aad1b9e16586b116ad163e5b4858e8dc312044b2469d940e15cc322c86d191118fe4ae86450d3e14c4127888d10fd168e2d1895c8af30a440b8895087e715f4057857885970b2c4e8887507e60fe209ccd3b19be17a4451895d1a9a336c094813905de35746af87170c7e1dcc343469393ea11f42cc4687847a049c677466f92a6))))) (q (q (q (ReplayFast.packedGroup 6 0xfe44db82a517820b8c2ec84550a5a2b9427289f902ae31ac6398685198a334409c41198c5603262988352815f257c4ad8a0112b214bc2918623031e00ac35b859f0a6202cc35684a706a60abc2a7814f0a6607440e681a1034a18d408081070e3e1952020c95b12ae148c020869912b600ac4aa818f015e2f8c0b780b1054e2382057c02b0e2a2dac4ad89570a462b442048b7313a202bc0648b5707f226dc6b68109088e0b044aa82a11b22280465e84e718fe2edc67d835113aa176422a8c6b054621446398685198a338409485e90b0e12bc5108a270a5a2b92064c3370a6102be4ad8955031e02bc51a8be2815f34ec4ad89570a462b44204802b0e2a2dac5b989d1088e0b044ea8a01197a0a8c6358c7f09ce0d442ec845512be09ec4aa8d4d054236444ac8cfb0a5a02cc30389b710a231cc3428cc519c204a42f482ef05b203244ad895714022564291802b12aa010429787f70552063c4af888d04f603746ae8d5f0e0204f412182f905ea22dc31180b313d6021c148819300b602bc31a40c98eee08f404382910d1e0b746778cd119b502be01b83d4808b21441fa89e717c500be3ef86fe8057254435b855b0232167c054802b0bbe09cc297402b92a21adc2ad811912b625540a6802b0b4e069c366402b8056257c1f5895112aa01444ad86b70b3e188c059855b0152227c06e81890056257c1f5895112aa01444ad86b70b3e188c059889f0ab6056c05480dd055e1b1c3678a4f015e25444aa852d005601444af82af0f5e1adc2ad859f0152293c02b895912b6054c1b8870d006e00bc1f5862301661e341b583c9079601143c88210815f101c14380af0c3a121419580c883131ab40c582a70cde0c843f987dd0fad05362cf87eb0a5d03264b68307012f1f743eb404586ca1fdc04b402b92a2255435b859f0c4602cc2ad815302320cdc1c889510b3e2554311895b0d6e156c08c89570a5e0d4c49e814f0abe08dc0a983371112257c1b883df04e628044ac87f7113e056c05482af005625544a8859f0c46256c35b855b0232255c2978353127a196c32e86c7055e053c2af8237140232f45aa87bb06d62b441658447058210c42e4852d15ca042420782a505c6139c63f85d908aa054c44f815b066e1ffc0ab80dd04e622dc0548209029a1794444895f06e20f7c6a689590fee1e346c88bb719f606240c283c907960bcc5f1804106d2334411c83fd19be11e4679827d05de0fbc2f6844d089201140eb81e103b6077c1178755049a042c03e8a36808b04245728b6b16fa1ea427282b9008a31d40648603198a34ec0f7402b84da071401585f5009607840ed836905e608e431b884b089a11243aa808704990e46356818b08de0a9c47043538da208b2190c95512a2101c13683210c3a185c0a7848507161dd448f8670865725544888676805f01440c48303005d0c864a884b70d7d0846043848904221a5215cc10915ca289c51a8be2856f33146688138856b12bc6778969055704dc18942a992ae21e423b870304910a964aa8bb709e21652151cc6b12ae31fc2738a0884e32b44303425f82122b94303864284ab1b842d442438ed21d9c4fd87568477257433d89590df224343ef888d094e1bb2114c3d1048507be4d2877680a71c643b6805283cb206424541c38a9a19142b641bd8f82082a0dbc88d0b35068e2988a1b0825055e63f895713b2055a0c9c6b314a1061e5e786831799050e0118021017904de09a8137125504fe09f81431255056600c801b01790516157814482af139c50340418082054e4b0862f0345052e2b588670afd0516153879880c331ac6394053925a078a020c9550a5a01044a8888f0b3e1adc2ad815b120205142ee82a509be233426c847302a6055c292806100a6052c059895b0a5e129c12f827307ca254435b863d04121f9c11486cf123e08ec356818b04e206f42ed4157808225442cf8901028a05562cf852f0fd5054e4ab814b12a90536284861509d1052e02089510b3e24040a280610c7a052c4ad852f0a221d4451a89510b3e1adc35687f70da21f3449e86cc829701044a8859f1202051419b40dd8fca0d4a020c9550082169c4ad81a70d9901b627289b90b510106296895501ba32f44ac80610c7a054c0a6814b0a5e1fac253844f036617dc26884d909be0ad4466806d029614bc25381b30bee1fac0b980b312be255c1f5888d0c7a014c15786cf008e0de43d983c5127a081c36680010dde0c14384873d0e7201043f48259053901b63568cfb0c7a256c3c68d9118d62b44204825515ca193422384f108f6182c38a8109089e01945f1895712be21443f08c73176e09ec5b5817301660fac64084310b92174425984551a9a0a5c35b894516ae0b7451385e509ee3314670812905de0edc0aa80210642274c4b485f9072208f4036862719a218020aac0b3128a2234225898905f21fa411c8635006e175c39b81e50d9a056433e414d82a62234030863d029a178c2cf85b109a2136426e82b509b615ec29789230d36129c3778709053a19ac0db82ab056e0e2c1548559032614d20a9c06115a2102412a8ae50c9a111c278847b0c1631ac06e8cbd0296054c29785110f6e10c42e485d10966115438a81090c7a1fac22780650a76257c5f1885118e6187c6628ce10bd204a43a98bb7116e229c5b584a70db6) (ReplayFast.packedGroup 6 0xa9631084cc829b16240a642a18d061b9214dc05716ad014e3d1805285172d544a88c6b12e225a41a3871914390a265d18b55176e10844aa89510a6e1382003c1cd0516001a143c955045a21ec2b4838a84df2e8c5aa82cb1756254403282d712861e8c5d186931286014e211805284db056415541d78ee21a2a0d2ca070f0a050c0ac86f31285062e3da81a51a7e062c6a881d702b605643de425983c6162a126c59905a104764a988bb0b2e0472122c65111e1090e5d186110f12259421185a882af35040ab41a59aca12340d2423d8e3e16d2114c88f07b508460aa85fd091a3532104cbb7178225544a184eb0d25081620486e683df1f741ea41e1854e0b3a0efc05b0e6d058e0b182308327064c165418b899e062a0ebc603062617320c5c125031507161be85a283870bcc24c41bd83e61faa0d2cd4d12be35946b38d5d1abe1c5c6a883a70d0d068e367864e83430abc15386ac8017002c4ae419f87d61f020ccc01f004211fa0c9c7290da5062e08c82c8808303ac3948040831300dc0cb41539a7e054a0b7cc7f12ae139c2ec415b8c5a358a0abc2eb1aad055641985fa82a720cc6ab414d99c233d209eccdf0bcd04ee21885c88273363c22c41299b1e10ba092cd9108b104666c8842e81bb11d43a240d1883e2582064c6290f1902be3b18958812f118c114407d8536254a036c37312bd019602582ec80c304ec092404b8596103a023c04b01fd010616189d08063067c397402b88aa1792005c00b0b5614bc298800b12aa1b2c31180dd12b622342538245115219ac44385f111720e2c27a80970ce1002e020802b12b6014402380af12be01b40238523111a002c02080510056257c1f580610df21f7c4f9852f13820d9405985310fd605d40184061808e01f465e895b008e148c568840900561c545b58b7313a2111c16089550c461e346c8800b02122edc5f1819913aa1b6422a806116ae0fe44db88510a5a2b945138c6b197a35b464087e319f60192036c3eb0cf601b42d785310fd502be2e381a7124501f6298852f0d461faa032ccbd19021de46628ce1025217a42c384af12d2056415a8cd119b501862988154808f25544ad8047034e169c3664047805601041f2817300a201b4227895b0a462b44204802b0e2a2dac5b989d1088e0b045f189d50016320408489550c4614b4572806510a227640cc86d90f1a3644446895f00820f940b98051031e2edc67d80610de202bc31186b70a62167c35680b30a5e0abc0238379094e0f8c1ab81a1034a1b3406880010dde0c1403e82590cb21f0c0de86e2815f2d5c15c8779038602bc37c87df13e627041b280b3006102be65e8cc519c204a42f482ef0bda31ac65e8d4d07ca05cc6408955015e000c0ac8293039e25a41578533095e053c11e838b0cea1e2469d8776815f257c13d8c8105ba33446a68cdb19de08f41758d550bfe0ba4313860112d204dc3018d3b0eed01b644689550c4603744ad89590cf6243437c89f30c9225243f987f90f3a1e7c3d085310c4a0fcc253824909f219c44438205108d00c61488657037a18d2005c95b0a5e002c0d383308017256c2918ad1081200ac38a8b6b16e6274422382c112aa0a846c88a01197a2564297804100a20424278800b176e172c0c78cfb12be0fac0188d6d0b66068c446874b16ae14b41fc8ae5136e13941528bc113f20b8c2498455015e31ac3f0806d0a5e00ac2d787eb0a6101b63e080c917c61e4c14482a704de112c19c806d08ca11ac1a58087088225ec32b406d8e2a10245b989d116ae0fe44db8bc102122b9427289f918d631cc6c889e700da13dc15b40c98e2a2b442048b7313a22d5c1fc89b71782042427289f918d631cc65e8a2709ee33146688138815f1fdc3c84045889a0ab41f4403192b628044ac802b01c2257c015827b12b625540c7837102e601041f5852315a2102438a8b6b16e6274422382c1054236445008cbd12b214bc0848bb719f62f8c0cc89d5008a118c1d9852d015e2b945ab8a27006231d424984fb0d3a1bc427b8cc519c204a42f482ef0bda046414981cf006a0abc35e862b019104663fb82dd19a234ec6a68cfb19b633bc11e87771aba357c09e847e808b256c2918ad1081200ac38a8b6b16e6274422382c117c627540cc804102fa257c13d8955031e0dc40b983eb140232f44ac82a10a5e01445db8cfb045231ac259845502322d5c1fc89b7008a1f84030852d057213dc6628ce1025217a417785ed029a0a4c0e789fb06460ab414f8533064e25ac38f8743086905360c7895f06e222340be8d4d1b22256416e814d047a0ca414882f3083e233c2088d3b0eee35746af82430166195a0a6ccef19a2336a08cc9550c461adc29884a70b3e0d4c1ff80470d5901064ad89570a5e01040d38330808304244ad89570a462b44204802b0e2a2dac5b989d1088e0b044aa82a11b22280465e84e718fe13c40058bb70b9633ec0a68d4d12be01044ad89570a462b44204802b0e2a2dac5b989d1088e0b044aa82a11b22280465e852f09ce31fc0c78bb719f605cc23189c708de0f7c13d8be3033227542ec8455076602bc5ab83f9136e21440ab80610d0a331467081290bd20bbc2f6852d05721584257823d05d635542ff82e902a6130c0e78035055e1af408c4153997a0b743138cd10c0105366b681a316ae)) (q (ReplayFast.packedGroup 6 0x255c4ad8a3512a6063c06789590fee1ee423087030441047608e8230844322ec366881b0cc9033e0b48149146a254c0c780c5019e06a401b812f113e0f0434b40cf819e255c1af895a83970ee44ad40cf810e0a140588523019d063e0b4895101c225644ab8a0112b505d601b84f2805b0d0c01680630f5905a6351888d00d221fc40c86cc82c718ec399409b8fc2026c50340fd97460932072c6f9111a256c353873d05fa1c940b1854481370f2c4fc4099935e09541ea409592be352c246801501b9024e150895481231fbc02d408f92b219cc05e87b902d21514254889c80a71f3c02940099186247c00440858136031c072896a80e3203c459822880db0a5c14882a480bb00c402e881712b9017631d801f12a61b2c17d808705da18ec17387d50e5a009c287801500d9009e04280710431007e176801f07d6257c41180150631007e005801f004e0172036c427082e1c4a02ec59f0a5e14c4127834c804f002c00f80870c760bb44a88291025a009c02e86cb0b5614c408f824f01fa21f439685f1096a160202ec2ed0c76002c00f808712a20a440968027039614cc0ba852f0a62093c395887e804f002c0a0808512be017410c401f87ca014431d82ed010e063c2208017146a02cc00f8523002a257c0a08371008a024414b8295051a21840138417011e0d42013c95f06e2050422083e500da0e94049809907420e6c2ae8a5904421d543c0802713910246396831f0e25007e220808707ca2544148812d02e60c7c10c801f0121023e047809504410d4629987a90b4206820c7c95d031e256a00fc023003e006c148812d02e6086412e84cb141d017602e80fc863f100420b87d4856b023c15a431d85ce1cb217dc28505810bb648c895a859324644ad403f807600fc31a4263863a0c7c13142a590c22542126c053054a0932160c29705220eec4a842b9909a1e4406740918122021404c83ad07560e4a15ac09504310366083835b01b108ee4ac87df04750aae23382fa829722b444b814a80a72e8c5198053049908ee4ae86f90dd908165d182e504d2163c3828b6912a625445aa84ff14160efa0fcc951133a27ea0f7c2970d6a1b04497834503dd077602b8b6883ab1b0443041b38102040406941938b5e25e20b3c09302cd04fe0ee81d481bb259c1be40318062256a064c969027e0aaa018c1490016254c4aa86cb0c461594018856f124218e41c582b912a61b2c31185ab0dbe23243568531056a191c23a80dd0dd215c2018c00b12a616ac11d895d0292002c4a98955126a2d5c2918ad10a5a04245728be3176e2da431186cb023e14c417684a7036607e451389510d5a1acc35d8a1f01662514229832b115213a429d8c81019222343dd820506a2064c16089d509e20b244a1849319f634ec22a8cbd121a0ff401844559a9a1f8c01588a30bf20f540a682ef12ce10c438887b519a2336a0fcc95516fe1c3c0fc44538f0e06644e9423b8a6208ea223c64b0d9910d64da843488731f8c4368a06886b31ac1a543698efa0da21e4c52f0a621b3425386ef0ae10df61be8711079110c61be83c9879210c2139c95d1a76123413940838106256a218c11905790ffe05985230f610f5663583d0837705dc0dd42c38dba0b0c1ab42738e220df41e483d4829309cc0a44259935e1fc40a18258829325744ac87df047605243a343db94160f6a1bac94508fd0b1e1ff895084e7002c4aa89530b5625741ba82c704e60382163c1e50d9909ce005895b12a6254444882c712ba2554365862312a214bc29885ab0baa09cc17681f98ba607e2164c20516d2254c2c682c8885f16ac398441f8fee1f7c3eb42c985921d6c4d0440f92c211040fe849880631f7c37c803087ff12dc2dd43fd921a1f7c37c86b8858f0b1c4a841d583aa08ba1fac2e106090fce284818a84ab050c09f83cb04a90fbe4d783cb0b510fa64a1852907b5064e0c984568387110419481c287b71f3c1ecc59908f90f2e0a181590de50d5e36e814d09de0f2a025c4090082111c1ab872900950f5608c82bc87a3138c3f843cb997a26ba1cfc39f07190b6625382d8879335841c8413d99a204f21dfc7cf04990b6643d82d8841328cc275824c83c32e8c104826e82ff254c0bf81e0832710240c98204874f163c17287c48273359c09c41259ace04921c8cd67099d0df66b2812486f335046a843739a7e18c209ec55702790dae22a813c86d3155c2f0404b809620fa1abc9b7107d0d2e2a1856c866f150c66342ab855627b2104c33704110ad631182b4833300640cc42e9866e0ba20f8c85b03e1037643d80dc833f067c4a941c586e2071219cc64301d1030e061895a866f01042ba406580822dac2c6857512a627d43948064866323cc48788f0865722e436b4323903615a42ce427989da09e44d543218a3a148445542d985b208b217ac96111e6243c28542ab855609fa020c0410409068e40081a285db0dd4253840285d7205c07d42e98ef61c5413742d98ad20ffa167c961059e143a168c961102e143a121c60313a604dc3d185c2826b23ec09a8242859f283425d42ab855625a2165c1e90dc50b260258bc0854b1c544a840838f6a020c152403182ba00c2161c1370a110ae64aa85010cea0ef215bc4390892152a034c81b00d10ad6490856f0d96158a155c1430c190aa6345876f1089) (q (ReplayFast.packedGroup 6 0xbdc2208343015600544af837100e20be414a8141063a0c7c1d2402587fe05a43c08951058200dc36388271122229c38e80a70e820092044c95712b61fdc49b8958808f00f4220806d0a4602cc03787e912ae14c400a895f07be0dc421484150112011c17c884b029e051c179848f0fba256c4aa852f049e1ff40d1852301661fa431d82ed12a2159c44888a7011a1a440f782150b0102364a8822512b6068c3cc86c712da23cc4ae404792b625540368957016601bc3f4863b07fe05a402a82c10d8e00f44aa8951028a167c059806f0fd2148c3c080370852256c29789570a62093c3fe81a30a5a00544af82ed0ace2244453851f040204bc0bd841d06ee011c179408992be002c0a08167074901c600a895f00de00f42208809020e04141ef8371002e01c4077844d055a08f41c7820301ce02244af83df0282032c1d2809f0119022648182f880e3255c4ad801512be01bc297803d00161104080880901661fa41ef83710fee255431d82ed0aba01c44ae8795068602ac17c813f02820e941c6831f04fa027c08885130a660ddc2f5407192be1574083810508821f4438f8393072a050417c80a1069101be4ab899512b501b651a803d92ba25544a980d90d9618ec038895105da005c018806d01da0dc400a8089007a255431d853105da047406c807112a2046c223895a807b255c1ee8133012e0704220805d007a0c0c1808507148a0bcc21b895b089a148c051883b0b2202a43478377045e0dbc1de82df029e01bc1cf403d92ae255431d86cb0a6204cc02e8031088207041ee808900da0bb42d5803d111a047c05980f7053205f417989bd05f208bc02d86350146270420882168267024c4ac411d92b2125c0b080f6823700c422089550c76254c365808900da0bb42d28569023616044cd8219016610a414c896f1206072a076c95f0029036606c807112a2038206cc11d12b102a608389fe80e3256c099895912a6255421e82ed0062021c03880d90266256401880c5025e07f42208087050a1f54460895312aa0bb405885930c76148c42a881711e20cc447c888f02c61e44302869701c202a206cc63b0d96164c29181d50d5a01b429886b501661b3440f88f102fe255431d881f066202cc4af8371010e1fdc3e5830712ae08fc44b88390dde09f43d3873506de00dc178814f0c6a03641ae80ed0eb105fe3c880d302fe256404389550a4610f43c8848901660d1431d86cd0a5e164c365812f0352207c4aa843d05da227c1638585080605dc118417f895610a406782f900ba09820b1c12f050a021c1a2833309120be40d4800505a501c603889528267205c4aa863b11fa0bb447841318faa00b205dc0bb12fd04764ad895d0a6214bc50a8954822714c407b4111850a01b2086c95112a613fc5b48b550a5a148c5728ad102120fda07dc71b013103de47e824481db041438f40db8b821cd205cc29102e61284355409391fa0bb40b1404195ca0424020405f81b6024c02f895309fe25441418b7f16fa184c387834701da255c3ef895d11ae1be444680370e7a0c8405c80930fbe036c4ae86f900be254c07d881b1032235c5bf8b7d0c1e184c37d870f1172256c17e89f30fe61cfc07b40b9939e16b414e89f3017213043b281f709a6078c2aa80050efd03de188879a81db024c20f895a81b7024c02f895309fe254437d895d01b6223437c87df01c207aa06dc05f12a625740498b7f16fa183c30987df120a24243eb830712b5033e48d80ab06f5024e049895d00be10bc4a9409392b625744ac80db01ee017c4a984ff12a2033c049808702920a0c5bf8b7d0c1e184c40b82f512aa0b242f984ab11f2066c05883070571033e0a4895f09fe25445be81c1018a0bcc0ce819512ba033c07682ea81ef036c0a4895912be017c4a984ff12a22df44b081c1018a0bcc0ce819512ba08cc06780ed12a603ec253852e81db11bc1b883cc81b705244af805f12a613fc4a8828312b2079c5bf8b7d03da257406d895d12b2021c0a4895f00be254c27f89510506079c5bf8b7d03da03dc0fe844105d60aac11e835b01d903de4aa818312b9036e4b0840f03fa1104237846501ee0d6c38f80db06d903de4ac8441010e03b605783430156018c0f140938c7a04741674073815602ba02fc18f12c22574030871512a204444ae888f00be167c10f405f81ee017c4af82df07d6002c002871512a21db40c7896103fa0a144c58093018a008427f8b7f16fa076c1a383590b3e05fc0e281310266099c13280ed021a044c224807281ef1c544ad895912a22dfc5be895d0c3a186407b8909120a0c1c4f940f78e2a25444ad89590eda2dfc5be81d305fa0f5c4ae405f8016063c4b0871512a225744ad828516fa2dfc30e876d03a618640f1848112aa07644b081fd12b60a1425480f713e6002c142895b03fa03dc02f89590f222134059833283b3076409780c512b20bf41eb41d983fa2574447895b03b207d422080f703d211820fac1d912ba256c4ac82fd0dee1184286846d0ff221ac17f41e983ea07a428640f780160d943fd87f701ee255a0c7c71512a204444ae881702e105a61dc884f00b504761768954822f0a141538280822328d44aa896112b61e5c418882f0d9902665d1809880fb0d6c0888117019901864aa895702d228d40c780cf12b2018403e811d02d2) (ReplayFast.packedGroup 6 0x2c07e40af82920312055c0310fd20a440d98441010e0704247894505e6240c4aa844b0daa04b413d89c904321b2c000825d050d014e5d18052814f1c141a785b8814b2da44a9858d03c1024e04982bc81432dac4a9800b04a1027e5b5895300162e8c15940938252004c08c408d80260372044c2ed12c101e6009827280e7004c21840718026070a037c013024901b6009818a80bb004c068405b8c7e258202cc01304b501560098498809f004c34a40458026234a021c01304ed00fe4178960807b004c216403b9062258200ac01512b5004e4ae88170026256447e801f92ba223411d401599a213bc4d2401392ba004c04989548027004c220801f010e0054014895d102e00ec209895105220c544ba819301ea00fc0fd895f006a26242db81988077110400f8087002a00a44ab803b007a0be41ff403f8a46122201ec05d12a900ee009895d043a2542016c7d514550056009808712ba0bac00a895d002625e44ba879112461d3441c401592a6255c028801312ba25d40fd88170af222344bc87e902e2254429181930f8602cc00a892312be175c377819f006e1cf4012c20b01ad007e4ad80310026021c220895d102e148c01285230026257400f8291043a254200fc01f010e12240188087088200b403a85be805b2574009821d12a100964ab835f082602cc4a8848f00ea0bca00fc95b082a1094009895d102e1e44175895312f222343ae80690d3e1a6c49183c90f4a1e9c415845a802f00cc0da401392aa0bb431d80130a6204744ae4013802a00f40058017004a004c0e089510a5a015c0ff8381046e256c02883e512be01140a3841d12ba04bc05985310a5e1b344478651007e00f4005801312be07fc20e812f038225440c08017004a257444789550c7614c42978651082214d411b86cd0a4602cc0a380450a5a015c1c0895b010e007c220805107ca15c413e882b071a1054224839d007602d417c8951001600b406a8297022200dc40a8351037e186c3ab403f92ba257c41c86ef04fa20ac29a838d082a11241ce80af00770d741ad87c3133100a603983428027256c012803d0016021c22089550c76004c4a8817d05e600a4298835f007608d410180ad00f21b544ae80cf0ca21f6a01dc02512b600a43fb801312a205f4179803d0522255400f83050a0e127c16689f701660dd2014c025002625440be82f3007a0a440438955003e0144014804306fe0c04166852d007e11fc1b2803b0cfd010e0148025002625440be82f3007a0a440438955003e11044ad805107ca20ec182895d046a14b4291868f0392240c3eb853106ca2854036403f806a200a014c025002625440be82f3007a021c4aa801f088218ec4ad805107ca0bb4014803f01e200ec18280a3046a08bc4ae806d022500fe0148025002625440be82f3007a255400f803906fe0c0416682f908fe0d9429680b3115d00ee01e802512aa007c220805107ca0dfc18082cd12ba0c3c1178093013e016201cc17d10760c144e482528053004c4a88291010e00d4401401392b6009401e808712aa007c220863b00a20f9417680570a5a00e41818a450602141c179883b0026148c03c837700762554012803d0a46004c522863b0a5a021c00f844100a20f941b283610f86038c07887d7002a0354069890312be0a541468111039216d411e880500520e141f083b50a7900ee03682f9045e03e400182af055a00544af843b008600fc01d8327052a0302021c06f0fee1f2c18b827d08f20f9c39282ca8073255401e863b004a14b44ad801f08820f94176805b06ca02cc00a85230a6214bc4af83710b3e224401c8001065a0b3410b82e1045a0be4208895d087a19442a8845f0fb6247429a814f11f2105c224838d10d20e74021836300a2002c00c8757096e013c0a780f1112a0fc414b818c809f03fc14f81a10eaa0a5c31940438a3614040bb85150d9e12b201cc955007a00944ad805700b622442cf852f0a62148c059836106c60d9401c80430116004a021c1011122021c31d8051146e0c14115804f049e1e4401b88870fae1f6c31987dd044a015414a811105f6051425284070d9e090445a4039807a009400a895f06e202cc1b2808712aa007c2208043007a0094059836512b6021c4aa801f08820f94176832f00260ddc071851500e2021c22087c30006148c059834307fe034c3ec8039052e0622038c22f120604aa021ca370456010c3c8822f0fae0b7c48184150176121a037c95505da06ea036c903077228ec1a080b7014a0c5a02dc03d004a255400f83e500a2256c220808700ae01b417c863b0a5a01bc2cf85230166114400a829712be016c1dc866680df00f40128955003e0f94028895b0882021c02b806d05f218ec51a852d107603e44578523055e167c3568071052e28dc02d808b077201bc1174071807a00944aa863b0a5a20ec00f83e500a2256c220808700ae01b417c801512be03e415782ed115e0ddc0c88523112201c441d805104720ec404580870456013c01b82fb03bd01c617d822f02d201be01f844480db1aa451e835f067a02dc052831a808f090c30040258112021c037806d0a5e148c05987e912ae256c29889550c760bb422081a3049e1ff4112878f008e0bdc1a18411075216c401289550c7601bc3f4803d00160bb44ad852f0a62093c3fe878f008e)))) (q (q (ReplayFast.packedGroup 6 0x2e2012c03117462d5c3dd826912a2005c57280df0e0a27545f18a3516d22edc50586c50049037e2c7829b01d50376063877281b331ac27183d1066e32f402b856081af31ac24180d7197a10e403340d7802e015c4ab8a0112b5035656880c7976e0a2406340d197461b141f480fa818f31ac5d1896907960342026ccfb05860132060cba30fda09541a540a996d60e9c4a88b57015101f603e895a814b2e8c19c80a50e360fbc1ea40a992a62dac38a83da80f717f4037407382ae257469d848d04220dcc039407580ea0c12026c2ef009a0232034c03709720352021c3cb0b1500f63ef86f9113e253c15f8662802f25744468069002e1be43ef815d09e601ec4af803d0086148c298852f0d9a129c3f585b3115623ac0b881fb040e254c3a081b912a20a744ab85af098201443e084d309ae15541e282270efd02462208442810b00dc25c87648087257404289510b3e005c29787df0085022e10c89b30445021614881010102005c05980910a461d944ae803711ad01ee00b807b09fa256a03dc52f00f501f627782da80571f84015407b8492087c446895c80e313b415484bc80d711044cd404586d624ec0154043837a005a01ec1b7002d00b60638954804b2e8c1048954801702cc2918780800f25441948007005a257444683eb12a20ca40058291004a02cc028817d12b6107c0228305139201ec3ea875f0416166a016c95902fa0bca003c95d111a2544194800702ea00b4101805107ea009452283eb061e107c4ad402d92a205cc1f58059087600f422683c708c60ecc4ad81af0a5a27cc0e8836510be02cc02880c0800f25440b983eb0652002c148895d12b2025c0438007107600e4182817d01521a3c11a8203011601742da87d50876262c1e38469076608bc47b8531137a0e643c5808507c500961b289f2800f25644a880110602233c085806b000e2544035812d025e233c208830112b2042c000808712ba2234107802d0cb2036401283fe805b021c4a8829113821cf403e802d12a22704043809702e62574021829108921134206842b093a02cc08780d68087010c23483b3035e0a3c0e888f706aa0e8c29a881b0d9900b6117855513f5001e038843b08d20ecc4ac800b12a20a444c5812d010e025c0b981f9045e00b412b8007068604543aa40d9810e20a44a8406b919e1044180895902160b84005808712a2025c4ae888d02e60a4406c821901ba0fac4ae895100d625dc1178661028212541cb83890a2e0e1c29940dd8686194c1ad89c1035a06d41d983cf039a1c7c02140db842624aa05fc95316d21daa041ccdb010501fe3f680c480cf32f4668836a80b70fe41068a0a802f005c4ae404d943a049c4d84017802e25442cf888f03ca01a4366402592b2110404383430052019a00bc959002e0a4401a80871005005e4aa895d002e255c446806912b61b443664017802e00944ad805b12b22574446852f0a6201a433188ab0d9a257c4a98001139201c2012c02500fe048409180330466016c4ac8291010e02cc291878301ae01344ad895d0dde0d4c3e180ec80ff08cc491852f0fd62572012c05b12b201fc06e8233006600c41488441010e009c15a812d0e5a05ac12e87d50406009406d81fb017e06d40d588930cbe087c24a895f05c2256c0b68953023e031a06ec95900b601fc018808708820a443ea8203004e1cb415a81c10456037c2d585af0492254c0e382af01ba016c018829112b211040438027056a04b4396816b04ba1f5431e86690a06256a06ec95f07d6037206fc0db03f603742e3895c81bb257c170838c818f1b2c14340bf82e2257440d86cc80ff00c4043844105221f5409682b500022724019802503ca2572012c5af0b3e06d200bc05b12b200c42208291010e01fc0008025056a1f5409680e7139216bc2cf8016804b14c403f800100b60094298807f00b625640188441010e103420580df1376031c4ad805b006225644ae8121111a22ac4a987eb01ba1bbc25380010246110414880870382148c2b8852d06a609f441d80510cae02fc1ae87c30649009601289c912b600cc000805b12b200c414880870382148c41d804d0912035c3e1835f01da1bbc4ae40258002048402d89590062110414880870382086c4ae812f111a1fac25386ef01ba14d401282f30832256c01985710a46202c37e8576804b016c018895912ba048444688ab12a61fac06e86ef0002048c2208291010e07044ad8523034e0d4c4af883b00a2195c05f87e90f86270401240ed800200c40e0883b0242048c14881f112be257444685b30cae07ec10540e78faa106c206872d004e1cac10f871280ff257444680690d9900fe4ac81c105e601fc115403b807e00ec366405b80b625744aa808905a1038e4a189f917c6017c4b240dd83f616ac4a983e507d6257c2e2895c81b71cac440407799b61ed404640639122036a022c9570602199a003c00b041e0164063895d133e05cc208800700c601dc022888d08d2127447b8653138206ba06cc291039e275a056c3df07121134375407f840601dc056807f088200a436a406f86f201bc69d815b072102c60588162817f04c419f4093850a052405f406f812601bc09c40d3852e14e406940d185161582067c2bb05b102e605c8950814b0ba405240cb8026103a062c35712b502ee0a488c0816b) (q (ReplayFast.packedGroup 6 0x145728bb7004a34ec00b895b1402255c06f803117462edc362852315a20b94134813b18d61c142e88c8119f6004c1e58a3309660024022814d11460bbc0ac895d026e180c365852f0a62256c0aa85ab008635340d3856f1242198c43d816501b5010e67d8015011900960188ba30a462b44296810915ca005c5008957004a0ce406f86c5016632ec64087df18d625740528be30d2e010c4ae86f90fbe00c414881fd011e223404081010ebd010e4d7888d0e361a943eb859b087e27e43fc87f303ae2112012c10915ca0b5c30381dd16ad002629f8ba3034a026c5f1844f01d100164a8852d02122b945db895d113e164c27f8b5518d6005c0188ba30a462b440048957190200145f18a350d2e2da408688e90e36010c0028be30d2e0a1400b846f12b6254429789550a6200944af80b312ba227c0298087015e032c097833505e20f02029c95b12ba0e0c65d8951113e00145f18697087e1be43ef8009190231ac0188ba30a5a005c51a810d0e362da414281fd12ae148c5688531016604245728bb712aa14bc2c98b550e8e129c19586a7010a22a4038808f04b2004a021c959197a024c01e8a1d00d900f65d183d1008626ba002c52d001232044ab852f000a33ec018895116aa148c4a68bb718d62e8c3dd826915ca03ac38284ff00a614fc0848ad104de1c6c060801700ae2da414480c7066e0534177813b0ba212cc09e83b712b625544ae803d1a9a1f7c298889f0d4a334400a89e3094e033c2fe806f0246100c345809d02b2180c69d808c800b32f467d803112a214b45aa8523129a2edc6358ba30f7609a457280eb0e0a13fc0298009190214fc0848ad104de1c6c060895501a20534177813b0ba212cc09e83b712ba256c668800519b6018c0ac81371a9a180c18985f90f6a34ec046402580ba2572004c9510a5a2d54291894d176e00c45d18ae501d61b144aa86cb12ba227c2c9895b14021fdc004854712b21f5c3c887e50fba009403a80e317c625442c989550d96256c00487f70fae1f943ee8025140232f42738b55176e14b40848ae500622e8c2918ad1084231ac2d483d100d901d600b83710a462554365859312b607f423780af01261a84058854102ed01b66688004804b25744a8889f179a2f3c21184ed108a1a241868609115a00940a5856b106e0b1a02fc0c504da1b7202ec94f0cc5010619b8082804b257444f83d30612052a002c0630a4602cc0098959010e11044aa801712b625744af8371004a2f8c0fe846f050a02bc04980bb0d461a8434b80e1086604bc42a81b112a2001444f82f911420f02012c01712be0dc46a680310a4614bc29880b300262564043844112aa256c4ae8025052207044a280ab111a1e2c4ab817d05e6017c179801712ba14bc298878b12ae0f741b88031019e000437789c90146017402086e280bf001c02f873d08221bbc46786cd00ea1b0c19140258a5e14c44ae80250f163202031c51712b9017e2d5852f0a6200c404389550d96256c4ae805b0d9a00b41918569025e160c1b3808a80b70bcc00b895707ba0dc401880011392028c02e804181220f1c24d402599f600c45d1852315a21024134852d00821c144ea8c6b15ca042413787e1029a0bbc09d85d10966004c03383b7176e2d54210895519f600c45d1852315a21024134852d00821c144ea8c6b15ca042413787e1029a0bbc4a885930a5e14c44ad895d0656129c06788a902461bbc201802512ba254444f8593179a2f3c211868b0d1206c400184b70d8209e439c40258b5225a43b9860113c617f4037862719ce33a43e387c90f7e24bc0d8401398d6005c4ad8031174633ec2778a0112ae32040768d4d004a25445aa80570f7609a409d86b10e0a17442ec805f002e11bc4ad8a01190200c45d1802516aa1eec134813b18d625444ab80570d621c142e885d916d213fc0768d4d09de33ec291852d0d2e043402d8ad115ca014c08480e70056053417783b71a76259c2fe801280bf2f8c4ea853f140e053402282ef076e148c29680bf12d21dcc4f185fd061601ba009ccfb0062254427f895b1402255c00b80571902039c0a682ef12ba227c2c988e916d22d543ef8bb718d610144b3895d00622e8c67d8cd1002a336c009808d0b16108c3c4401380260fca012c01701da35344ad8a011902255c6358031174633ec0318be300be00bc5728a3505ca037c5b4826902761c142e885d9004a14fc503814d008a0bbc1db806d12b6005c3ef87d712ba223427989550d9616f40f983230a5e1a8407082470f4a1e9c0c880e480db2d5c69d89670bfa148c5688967002e256c237802f146a2da408487df0fae1fcc3fc8ae512ba280444686a500be32042778bb712aa31ac0188ba319f61a5c21f8cd1002a336c046806d110621142c5406399f6256c5008c8118d600c45d1852315a21024134852d00821c144ea853f140e053417780a7008a0edc297853101660a440768d4d12ae13bc5db895512ba334400a89e30bfa01bc31385ab065627cc4468175094e18043f988a90eca25a4077852d02122b942918ad112ba1be43ef8bb712aa005c0188ba300ae018c074874f144903be5ab894d1a7604d4046402580622e8c4ad802f15ca0b9413480171402255c06f870512ba009402984b104e103b628b895c81cf2da45aa8205058a1f8a05cc9510cc2) (ReplayFast.packedGroup 6 0x3640a682ef176e257469d8967042200045728ad112b600c400a8cbd16d62e8c67d827f0ee6023403d8717024e189c6688600800f00544ac8291128900160008015006202845d1809f04d61c140018a3305c631ac259800509ce32f469d8cfb003a1f8424180671146001c4ad852f12ba069c079400792be35340038c7f001233440058ae50a59002e38d8be300fe26bc1778d3b12ce00c45d18001002a25445db852315a228bc2d4895318d61c545ab8cbd16d633ec0038c7f144233443b9807b021209d2002cc6b000a001c4ab40059a7633ec00a8001014200c45d1809f04d61c140018a3305c61b6465e8b57176e00743f080671146320438d8951002e254c38a8b6b000a320400180311746000404f826b0e0a28cc29f801712a6002c008871a801700544ad8cbd0ae6004a002c2ef0016148c568852d15ca042451a8005007a2f8c0648772803b000c00b800112a600464a18a3517c5001e00b8371002a2564220800112a6148c003400b92ba34ec0a9821112be352c03c4003801a00544ac80170002254c379801d0206002c4a88173012e0a4401a801112aa00343798103002a256404380030846061c4ae82b1019a1fa4391401192ae0f940248293055a098a005c017006200340008953030e005400880a1013e2edc22e82e3003a007c51a8be319a235343d181e312ba108c47d88e312b6049c1e58cbd1a762dac5d18cfb18d612cc33c88a30bf200844ae800d12aa0b5437a86f302061d8437187390fd200dc005402192ae320429f8a07009a1c6c1ec852304e214b200fc95d12b6069c4ae8955129e1b3200ec0171126000400687a312a6257444780b88023000404f8bb708ba27545f1800112a628d400b400d8002254c00b800d146a2f8a007c00112a6005c0c2846f03fa045a006c95b0a5a00c45d18001013e2dac57283a70e0a27541a78023003a0b744ae802113a6005465e8d3b19f62edc006800f18fe05bc1518067114617e4635800116d62b940188109002a2574010801d13a632f469d8cfb19a2148c36e8ad104e20bbc0528076801f00340848ae5002200340078031002e00544ac8087088205f40e082f306be00a2008c023003a0b74668895d004200744e98d3b19f600c45d18001013e2dac1d3870513aa0d3c4a88bb70d8a25545aa8a0b07d2124c4a980d7114617e400a8cbd18d61f8400b86dd0a460bbc568808d05121ed406c8cda801f005c0008953021200c45d1809f16d62b941d3801512b211044ab8c81014e0f94007817d03820bcc4de8a4507860f1c027400f92ba008400e89d31a7633ec00a8143197a00c45d18001013e2dac1d3870513aa31ac29f8a0700ce228c2fc8bb712aa25445aa8a0b01a205341778523005a0232006c01512b2021c011801d05ba110400b800112a6352c6a683df001a35344ae81a712aa257406180f2801b255c02882df003e003400780110606128c51c824b06ca02dc3c8833c803f34ec67d801500022dac57283a7013e00c45d180a7028632f438289d51902005c635853f140e019c451895712a60f7c0848959010e110466886dd05de007c0e0809705e600a44de835b148a016415b80ac803f31ac5db800116d60e9c4aa8015197a00c467d895116aa282c0688cdb0f6a01cc31386010a46035200ac01512ae28044ad401592b6280469d8cfb0002254c00b805704d6027c0188ba3146a2f8c0538c8112b613bc6688c6b0e0a275429f802f15ca02a41b488a312a21c545ab8b6b12ba148c23885310a5e10d403e82ef003e33ec640895b005e2b940008953002e015c0188ba3146a2f8c0548c6b013e09ac38289d50a7e2d5c4a8871516d6148c238843500fa0bbc3ef852f0a6234ec05384ef19a20da445187d706ca0a444ae86f900a20f9424686810cda05543908923002a00dc32f83c3004a1aa405c401f92be35341b889670422129c00accfb18d600c45d18001013e254c00b805704d61c1451a8be313aa14fc21a807d05de1c6c4a8829112ba1be43ef8cd102a20f9469d8721006e009400a8441010e001c04a8033028602f433080270a650056635800112a6005c02b8d3b12ba33ec65d801f07a212a400a8007012900ce4b48040805b2b4406e40258166148c3b2401399a2017a004c95d00c100160188ba30842162c00985a880030014004895900620704148801712ba00944c582030a6200b40048959006200140438291004a022c097895512ba0c8c00086cc805b0c144ab852f0f15009608f800912b2001401881c1002e00cc4ad895502fa0bcc14880b30a4614c44a28025005a256401881c1002e05f417984410522257400081a71392028c4af835f01220f7402a822f078e26f2016c02d045a21ec4b7856900720dfc18082cc807300c40e0801702fa0bcc220803913920ddc02c83ed097d00ce4ad800500122564291852f004a0d7c4ab4025806225640e0808708820a444ad8489105200cc179803f005200044b78531005900260048005002e256c500895702fa00c40e082f3010e1f7c148895d004a257c2918043040629141fa81790676122401b87468087256c0028009004a257c29180430062005c500895702fa0704148895d000220ec4a2888d00b6166a021c03100120014035812f12aa257419186cc804b145c4ae401397c628d45b4400992aa256c65d852d0212))) (q (ReplayFast.packedGroup 3 0x84412f809919b61ed403d808d008e189a004c52f0a6202cc0038101047200144ae889f002a2564043895b0b3e129c3c887d70332034c03481970a3e1eac2a886cd08061bbc0af8230800f00340f18c6b002e00044a98d4d000a000c00a8cbd1a7602845b5803119f602cc291852d001e2b44572827117c6042402580b512860fec25980d70fc2228c0038d3b19f6148c568852d15ca00044a9810916d609c402580b5014231ac059800f17c60fec25980050006250c06b88a3002a32f43f0800d03c635344af801712ba00c45d1801b04f6274c5aa85f908e203640a682ef011a1dcc13f8bb6800f08bc0038b5508e2) (q (ReplayFast.packedGroup 2 0xc45d185230a5a2b44572810900c9000e4ae800512aa000c4a7895b034e1b32001c0050006256c00a8cbd002e34ec00080a1013e2dac4a9895d00622e8c67d8d4d18d6001c00c88770a5a2b9451a83a717c61c144a183fb146612cc3f0802b114600243fb8c810e362edc668801305de148c4b38ad104e2) (ReplayFast.packedGroup 1 0x12aa000c0038005000200ea003c00101110016000850e80070ebc000c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080424000800000008000000000000100440100000600000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080424000800000008000000000000100440100000600000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080424000800000008000000000000100440100000600000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 54, 76, 86, 90, 100, 155, 187, 202, 205, 210, 219, 235, 250] 0x4000800080424000800000008000000000000100440100000600000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
