import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12c8a8)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe5dc4250)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe05b9370)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x107163) (leaf 0x12a824)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd45a1246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x105e04406)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5b036)) (.fork (leaf 0x14227c4c821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf75e725a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe7dc838e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d639c728e3)) (.fork (leaf 0x10a177) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120810)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12b826)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b414)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf55e3258)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xced96242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd260)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x104147) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12789e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12620c09803)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfc5f13e0)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xeddd4254)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109159) (leaf 0xd5da4346)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b736c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf95eb25a)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe9dcc252)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x131832)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762dc59833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe45c124e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xff5f725e)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c638a7)) (.fork (leaf 0x15226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbbd702de)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xf15db256)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10a60d418)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b124a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11d88a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe0dba372)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394628a5)) (.fork (leaf 0x2022043c841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xecdd2254)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd55a3246)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x106e06262)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdedb624c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf85e925a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1298a2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14227c1081f)) (.fork (leaf 0x1101a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc024e)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf625e)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf05d9256)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x151872))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x109e0c416)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5602c)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d82a)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x104a07) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x102dfe260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x16629c51883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfcdf23e2)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d53a8)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x124818)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdfdb836e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10a169) (leaf 0x12e8ac)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xeadce252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123816)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x105603262)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x128820)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf25dd256)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11d80a)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf3de0258)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba24c)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x19e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xfb5ef3dc)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x10a163) (leaf 0x12a8a4)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd4da2246)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12689c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf7de825a)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d877) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129822)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd159b244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b869) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120890)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x15222414809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12b8a6)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdcdb2362)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf5de4258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x102a03) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcf597242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13583a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10d19b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x14620c11803)) (.fork (leaf 0x15629c51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd65a5348)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x1328b4)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdfdb824c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12e82c)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea5cd252)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1318b2)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d638c6586b)) (.fork (leaf 0x16224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf1ddc256)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12581a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10ae0e264)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdc5b1360)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623c45883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf4de2258)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x101dfc260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x101147) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12781e)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfbdf03de)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd5da4246)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x107607262)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b724c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x73066)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf8dea25a)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe95cb252)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe3dc037e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xca58d240)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xfedf63ea)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba56d236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xf0dda256)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd95ab248)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdd5b3364)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d8aa)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10817b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122894)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x108177) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d88d) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11018f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc8589310)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12222408809)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeedd63aa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b264)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1101b1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe05b924c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfadee25c)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xeb5cf252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x123896)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10915f) (leaf 0x1288a0)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121812)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11e23445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c828)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x133836)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a221ac80b102a2692219c5a50b4e26921cec78b073910c63ef87d9035110be4238845033d10b65e48bde88571ebc4c944158f86284c3e044138dea067a203c98f0306276c1b04405910228dc44244039bd607a46f64177828205da1fcc9111462245a1fbcd031a310fd66bc81e71af50fae70683ea87db19944c843cd879a385a1f5c3cd1c290f9e446888b13490f9649c893113490f8e20989e308110f6e441899687af107c20743d1926e26921e6ce1103da384a1dfc9f906110ef6320863f033d0e9e3c283a6876b257c4bf43b1827a067a1d3c783033d060e0c1898e87030e044c8417782ee06a20a5c14b13250e763c4819e873718dc4cc438989f226421c0c63707010e0e20689988487090c11e819c848f093c12343819322250c32d43638dea1ee21b0c17d131d0d7e004896111d624e44bf435d909621340cf434b8e3a23943a14349927e26621a3c55b13110d164a6899086831f241a0434386360c0c15cc2b9057606720a5c14b0f560d063e681a8867f157c4c44247848e067219ec0f701f2068a19dc7690eda067a0a5c9930f4e052c3d5433586460cae15882ad03390c8e124821a86430adc15a819c863f0a6414f81a285f338cc7214207840e31e217bc20718ed0bd61038c7485e3081c63942ef840e31c2089c11317150ba60898b8885cf044c5c342e382262e12164c113170507de0fb8b7c858f07dc5bd42c583ee2de215fc1f716ed0a460fb8b7483f307e45af428983f22d72142c1f916b509ce0fc8b5884e307e45ab426d80162d3a135c22515ed09a61128af484a30894579423b844a2bc211cc20515a9085e10b8ac4846f085c561421984322ada113c21915690806553822704022a6211ac227152908ce4c186e28463261c255422f9306126a116c6e1132908ae37c887c84370c4c1814215837213543ba84cc81e703cc4c5420798da0004637420382f2263a0fec84f10a2067a01dc277007609fa0fdcacd159e01fe270807f132507e65a981bd16a907de5b88b73026f263c09b89910ba2265a089cb7f03be2e02070cb3f167a2c444e98b128017002c59c8b28801708ac070822515f2088c575821b15b6085c565811303f207ec0fe820303ee002c7208e3f14b5002e0058a6883ef07dc53b4203840e2a020fec203151d07ee0fe8a9e83f307e45574113842a2af2070c2250446081410b8219161a2c3c57d8afd15ee2b9c5748add15ae2b1455b80e1040207ec54b8a9915262a1c0898a8481c32a9c55080e1131508ae1128223040a2c8c5928b11162608a45848af715d22b5456689c3159d08a65898b1115f6273457e4227844e2a0c0d78a84844f07ec543422595da07745774223840a086c56c420584460894102820103f62aa45558aa3152e2a645498a8702222a12112c2191571088e10b8ac68437086c10c82151575086e10b8ac884332ac40018ab2842f2afc0dc8ac0842b07e41028aac83f307f40fc8a9c83fb080c0fe8a8c8407081c1018a7e840f081c10a8e3f1c7a296210ac00b14cd081e0fb8a74840b07e41008a9a83f307f40fc8a8a83fb080c0fe8a7c8407080c1028e3d1c76295a102c00b14c9080e0fb8a72840307e40fd8a8883f307f40fc8a7a83fb07f41008e3b1c722952100c00b14c507f60fb8a7083f707e453c81fb03fa38dc71a8a5083fb002c52f41fb83ee29b20fcc1f903f638e471b8a5283f7002c53041f994de07de4c28a6a8017260452e40098012281400541f58012280c00541ed8012280400541e9801227fc00541e7801227ec0054007801227940054005800a26d400341df800a26cc00341dd800a26c40034003800a26bc0034001800226b400141bd800226ac00141b9800226a400141af8002269c00141a9930e260c4d041a3930a26044cf419f9306261c4ce419d930226144cd419992a2002a0cbc8f70015064e479800a8323209400541778e1e001a0b9c70d000d057e385800682971c1c00341498dfe001a0a3c6d1000505162ed8006828716b4001414189fe001a09fc4cb000504f626480028277131c00141398972001a093c4b7000d048625a8006823f12cc003411d8962001a08dc48d000504662458002822f121c0014115890a000a089c4810005044623f8002821f001c23e8004821b001c23d80048217001c23c80048213001c23b800481e3001c23a800481db001c239800481d7000c238800081d3000c237800081c7000c235800081bf000c234800081bb000c233800081b3116c00440d188ae0022067c455001102f621b8008817710cc00440b987ce002205bc3e5001102d61a5800881630d2400440af868e0022056c345001102ae11c8004813b08d4002409584660012049c22d000902460fd8008811f052c002408d82920012045c147000902260a28004810f050c002408582820012041c13f000901f609e800480c704ec00240618272001202fc0930009016e048800480b3023400240578116001202ac0890009014e042800480a3016c002404f80b2001201fc057000900ee02a8004805701440024027809e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x122e1368497093231fc2458c908933126464f4497892e32b2103cc4f040d09ce62682728477312c11d449b989208ea177cc45046d09b627d82ef0936310c1368c548937126c63144fb985a13e660c84f79806135e5f684cd97ba12765e3848d97660b261388b9e85232d0c1134271892a1234164829116ca2d04138448d891a2e4224acb2b09272bfc58a41fb952607ea17cca9103f509ae17c826b092638a2135c26b1c610be617c84950926389a24ac26b1c5d100e2018de9092a377a201c4031be5121e2438de7092a3772243c4031be1119e2338de5092a376a233c4031bdd0bde17b83391aed0bde1fa8d8485eb0bd419c8d7485eb0fd46c142f185e20ce46b842f187ea35fa173c2e705e2122c64c42f18932329a173c49719690b8e17182e70916325a173c49919490b8e24b8cb2858b0b14171848b19290b8e24c8ca2858b125c65842bf857e0b142458c92858b126465042bf892e32ba103c207057e09b462e42bf893631aa139c2f704e609b462d4273893631a211dc2f5047609b462c423b8936319a11bc2f1046e09b462b42378936319211ac23505ce08645b482c4846b12345ca4227844e0b8c15f827316cd089e2468b9283f708ec24381fb046e089c11a849c841321042de862f0979024e6ae831d1ab500ee000827f0076024c104444b80021c4c37986d6889306e426b84cc8823265c327864b10f901960dc806d00c90ed62338998867f222c446844b08910856408881d08ae0c22004c009076903d6292862b042900ae4c5803f005603d20b6c9890ab2283419f416b931a05ac4eb816c881b266420889f9081913ce2088998881310244cc437f86fe265a278c65f132113b6330899089d7001c36642cb8596264a274c0010dad139e43f899689cb221c4cb44e39102265a0f6c1ed12b11386002871088a321f44cb41f583ea1142062c0c5131113662ab8988899f15644c444cb83ba1422264c7a913250d7e40a835e898f000410444c583ce20ba091c1bd02450b361668992859f0b3c4c942d385a6264a168c2d11325130e0dc8064818303044c440c381862622063c0c713110fa60d7802882ff05fc4c74387870e265a1c2c385132d05360ef814c83d307a41f4417b82f6263a0b8c171131913060b5898c80bb000c02e416782ce263225fc16d131905be0b7898c897b06f42d841ff800e07fa25dc1f512ed12e64888998896f24544cc44b5801225fa259c90d133112c648b899888bf244c4cc440b921e2662077c0ef13150e462058998871706e426642858012117a128c38b0722268a10cc28504a22d1c5a48b3f167a03842588251168e03845a48b29165a2c5c10c8afb0a362bf2258c98901fe2c9c5968b1704322bec0518afc84a3094459444319a6210c4699416982d22632255c0a7014a0672254c989013603f4061449d893a2a92128c251166110862108e06894f108470241fb83f62b42243c48715c1129601b805104f112866f088e71bc50ac666f82a119c105e60dc82b102f1123e60a8671182d0f8e69887cf1a650cb660a8675182d025613b809504f10b7e00281a284db314c0f98c5084d3196c4c842398602272c18540bf931203044e480be809b01344c541818302263a114c30713da0c02112c7cb0f8e2692064c989019226e40624223861e0cb4185420587b2054c1dd41f3931607cc4c741f987c626620fbc2df0f9e264a096c5f30bea067a089c1af091d0336096898c815326442e6866b0cbd002e25084a5022607dc10b8b6f03f209a411c800b040a088c1128b4f16a208a40668afd15f62cfc59e8acd159e02a42968988819b2b54574826d15f62cf456e80cd131509b657b8ae515ea2c2c58f8b29166908e611c8b0504da038458d426984da03841348b1f166e002c5a844a5891a2e62250cbab17390a262468b96842f0a242508251166e085c1348b2089432d341288b311651094610b8b1d163608a410cc2011601085e1008239160d080612884a1094a085c10c849d040112960fd8ad28943121c571449d93162a840268aa28937317c0038c608933326c0028c9c892f32a41268caa8673262c6b583391ad912564c68dd707963762210c9951c06108470044939c4607d4712426b9c560024716426984722c2c135848704462b9a11cc269092607ec11c4493890e2b920fdcacd03f6262403d8ace891b2e342fb8b8e8917323437d8c8e891304cc0c381808083263c0c5804106c1076e60a81db182d121e56e838915bd121659e8b3f0b4616740d4417d99b233b46778cdf19c2334c4f98cca82f301c40324063931e05e4031817c890706a40ee81a2890326644908627122911ee3a8847a88ff232c51e88c488fb1364324447b8eae06a223cc31b08ef1c5c38e8302871f36ec1c78dbc88eb1e944c9447385560a8c0d14471879600ea237c4211329103e207899888db266449f8843121911ae41d883d033d10864918421133111a619e80350185119e48f8833122d11960f2898c8127024c0d144638aba2622230c98d02a62634095818702dd117606580391319116e19e81a3006a032a22cc7150e36067a22bc09b13150136026898e88ab0d6c1ac819c88a71e9c4c9444f90d226520bbc7c302ee1ee2226c0790181112e2cf85a113491126448888d1116223c0d485990b36269221ccdbb112636f221bc7e10fc6)) (q (ReplayFast.packedGroup 6 0x7ec070423b8b4215ac17c8093047514c600585308a5f002c297455d85f21572201c2f90805147e17c851e890f0be4243450f85f2143a2a9c5a10aa515462d0855085eb024c17a42f78126356417b46118b423642307c5a11b2518362898517033d182e289851703f9182646888d51349181e33f867d03510ee61dc8dca818f265c0d485750dda0f6a062c0c7136e0312302c7770ef2067a301c3d5026a080a2d6c91f0b590a8e66f82a319c11806122824b033917fe4cc8637128612ca2fec637132117ee6e18dc5087236ac6d745f99b7617946de429d83f612845d8827085370a6c14e89a28bef20443fb45f19312030c4e080c68bdf262401c8325089917b61e6851d07d617a22f3c12d118514b62228969133108d64498399132d002e250852d046a2ebc2f585e7001508d611a800a8bd7063c5cd45a19b0e0d5c6c444a196c203345b142f98942265c2d0898e83f7263417c803d03f517a6710826a8bcf086410b45e5914622840d443e187c20f5446645e3967e03fc59e45918b2226420afc967107224620a4c15f02921f0a016c02d07d1133e50584ce8857283421545e187aa0eea2efc6f91111065e4cb88dd032e13922eec221098d0c9e1938809132516b641984b8801324ec00441418f7216b43e181410351066e5e1819b1789176e60a8677182d089e5d884cc840304cc0a640e18402038411345d980ea096a2ebccbf19a517566dd88a31b79063e5e1818f1789174e6ce8dae8ba3240447f88c48b8f2fac5f945c5982a19e460b44379a6210dc699400991d200222e0c3e1131d16fe3a38a350e9116ee3e181410f7116ce33485b28b7312f40cf45b38cde26922d8cd291a7d019e03384c28b5f34fc6a9456b98f6084c63e4049809215aa2d6c6eb0f86057c3a645ab862e0c0a2d4cda10b4f36cc6e145a58df223943a641f783ee068a2d0cde107c2378a2cfc55d0a1e0f3428e828907d60ba22cdc28f052608e22ccc66d0351165e18389ef060516565f98c088b2713541c545918cda13bc276458f89a20e2a2c6c41f072102e605c89a28b171d743ac89a4845b027c050819c842708b410989928b13237c46888cc8b0f1b742254585878600e413b4583813e02842b2458191d212d22bfc6d90dce13a2202c405132d0d5e429899906ae21244cb457d825215ee09a81228acf262404f85668af304a40a7812288e311c44c64577906a20dc0cf43ed87da287c276456f906a15ba2bac88f112206a22b9c153131901fe03f89888ae326340c5803702d515be36d844a889b26240f0844c8adb083c263456b805a02840a883e88ad3264c20f80710595159e4c481e100da03022b2c35506a606720b3c16713ba05a22b1c17104b7061c0c581a282bb26340f0812902d100be017815d07d1096612c825b0339157e41f8841033d148e41f82c58de213a211dc4fb0a6a308427f8207186608ec24b8539181a0b1466085010a82308c1778ceb0a060fdc61b8cff1a2609cc1718cc319ae33b46808d150a9234ac2a78d3f0aa2354c2aa82f50aba364c1e68da1058e36cc1358dc307d6143c28e450d9b3236c2285cd991b590bc66c68d6105e1142669b8d4a8a0f343469345059a1a3482281cce519f508de11b8cce8a0332ec66742ef99763352162c2ef0589125e177849689ff306c61744fd983630d2164c2c9180913ee5f78c0489f32fbc605427184e22f7a014c029177513de5d08bba89af00a45da44cd97422ed21fac3f5099a14346c743f587ea366a266c4af05e2142c6b144af893a14246a6449d893a141c69c449d89161414691448b8916140c687448b857e140467e42bf84da13fc673426d846e13f46684237891608dc15f826d1905122e2458cbc846f123411b84fb188d123624184f91861120e23484f7183911a616484d7180d0b2616484cd17e10b26138849d17c109c6121848d1795090e01482c9176d00a614882711745007600e801b1312026c234400f801e00340d78047048600a2151c2ab0eaa1d7c1518482892b25c4257449392de1b92210c96f0ec508061008522844f08045968227092a2d12148c2010522124c597440388061082288c5110841147e201851e8abb144428f455b9b7237222accdb71b91155e6dc8dc68aab36dc6e345539b2a369a2a8cd951b49153e6ab82f68a9b34bc6a2454b9a5a35122a4cd2f1a85151e6968d428a8b340c68d45439a0a34622a0ccdb19e114fe66e8cf08a7b336c679453b99ba33ca29cc2e7198d081e61d82068a6f30f410345359822309a299cc13185114c65f38bfa8a5f2fa45fe400b80162f5a296c00b17a9148e59682908403148c1008b028a472bfc58c426b9c3609aa174ce1904d50b1e70d8e1e8513386470f4217842e2efa11ac2171779002e10b800b1781086611a8ba4842f148c14482e9058e086410b8b6c8a4708d45d44521846a2e9a135ce1d04d50f3670783cc884337fc210451f9bfa1082253cdfb094d14766fc84a68807375420145119ba6100a243cdd1090d143e6e7848688cf373423343f58a1a362a17bcd6905ed0bd66b382f4867335941fa83391ae50fd61fa8d808a1b142c2868d5f067235ba286c3f51af9142e6a485099a6a141e68f85059a16140e67c850199c613fe66684fd891632e2173cc8b05cd0b8e64482e2858b321c1624499990a0b1224bcc81057d) (q (ReplayFast.packedGroup 6 0x335c0498ced0aaa3404396854e892f170424b47a58b8209ca29bc5c10a6d1e8e2e0820684db170413642378b8208da15fc5c1057d08ee2e0823a8f3f0c944c945d9908623944664477855e0c4c23b43e9814e01141f4441b85a60b3c10885d8882f105c20d818c8f3b106c0fa45a9933224943b584b88a8732fc66c817d0a7634042a18d150a8e34a40498d3f0aaa1c2c2d4854e8f3720f438345c798461b2c24785c6872f0e5c11a81a28f33252427a873c8f2f337c3af8ce08f2b365c6ce467f846a19fa20ec41d03e9139e4cb8451148e139a35ac91f0cbd052e0a589928cff0e5c33f407380e6032a0a5c6b5029510ae4c987c908551e4e00b8011057103264c480f701911e462e784bc8f1f16e41cf88ca8f1b26643c384b287970f2c4c6478b92d2163a2e0cc4103ca30fa10bc21717622ee22dcc5c111ca265a2afc55f0b711e262218773855e16aa3b2c891132615d426d814a8ec711bc48f82ce8eb720e44ca4759813a0b2a10ec21d098d1d5e4c48325007202fa0c6c18d0312268a3a5c839077a24623a3c4d307151cf63dc8a410f751cc63f8824d06051cb668a8dc30e4f34a46d98d3f0e161af2302c23f0c091c863c1836286471e1c191471f8dee1c261f18d3a822700f4089460f80f20712215c6df08551816189830a8c0718143014553982a075460b42d193260b444e282d28963247c25845338a662ffc60644b19332102c51784b08aa3028c34c42f785ee154a24dc2f70aa1126624d8498842f085c5e945538c1e154a257c60f1b450ce619c8d371aa10b9e178856b03f6128425742e385c615ac1738cc88dc70b8c662461185c6330a19cc3390c210bd66aa82f48d4f25344c841e583ca2632342c0150e11180e07486e28b0f03a4353451b8ed6146a115c22b132d15f6237868482b7056c3014523906a161a1a7c7830a45093e0a7857c805f093c017425384a60d3a016c045005908f61a9823c8b431d54239875f0b411b1e6dd8dbd071e1b1a2bdc3510af5002640c80088adf1dc42b74233842608ca27bc52109ed0ad631282b48e3b1c8438f819e8e2324fc258470f924a117a386c94308bd02de05b89a28bbb247c4cc45ad93321dac49f85ac869f0d3c2ee45af8b5e3682385cd5305e91c262b285dc83fb1dac0fe47078b7a12f2353c0e30ed21bd437141fd83fa146e49286270d4d12462488112856b135415a430d86660c32051c0a30a362622049c0930aa11c1665b8cbe805b02640a8802c8e070a9415489a28e03090c138842d031e2eba172c2e507c6264a37fc7ff132503264c48073019117a66cb89950a1a371428f83cd0bd20fac28e84871b7e370421c8dab0a151bf669d86f78c22353c19c46e980b2017c0e446e78c6a18cc0cf42e59a620b946994101967e2cf4080898a8bf726546cb8d9d1b6a156c2ae83cd0bd20fac28e85fb0a1d1b9649584ba88cb119434dc69b145a1a622d7c60f1a5216bc17a42a999be0aa467046e388d61b6c27442a599c20a9466f46e199be27cc67045098a120bc236ec71f02591b6635f86a90d391b5e2f9884711850d2e37c834a82e326340b889bd02dd1b5618989928b1f1a5c50b869e81ff03fc2ce89888a2b189427a858e8457239411544d18a2a134431282b4818b03144c446d38156068a368c99117fe123c6048c1e8523262458982908d9f143c2d4c60f0b511226244898e8d9b1dec3bf819e856b1dfc128c4f5071508f615a820f047a177207ec0fb01fa094419e46cb984a2ffc60446c98bb617140d446c7872a268a303cc150c0e305a361c27b13ce09e2360c09701320672252c095094a068a35ec60f1b411aee1ec82028d6f279c16746b589b606a21bfc99707aa0dfa1cbc3971126265a359c5270a4a067a358c3890f7115ee0ad857a8d5f20443dc46ab8c6e1a9e4a189188d0b264c1928079059d01fe094898c80f701ec03f4681931a0f0c33c467f8bca000c0d1467d8c5a249448c467b8c6e250448c4679807205a233ac6f509d119c649089188cdf263c0bf89bf0301199e09481e1038919960d182a7064a00d413c46638082262a330c9431321197e419893f1231190e41986428cbb1a740f981828cb707cc1b04657859e0b4c0388653841e0672323c077059d014e079805301dd191622183228763046c0a383b08c8724fc1d389188c7b332c6758cb70a0118c601c83c704ed18be4a084b280ab030402a80c2898305a404284c0810f071404381c88c3f084413f461d81f603f44d1429181c20a442f18b268c370cac2d54619883e0b2a30bc98f0266061c0bf45a183be06a22cfc4450d3d132604d89890a361a82215c9930856132217cc99505f236d42ad85fb0b3d08662508bb1131e26345ce818f04322ee45e6454f85f2167a288c2f90a21024e049854e85e3168404982f088cf0be423343f58942168404981fb0ad60fd46d8433981260ce2290c4a10a41125e2b58496893315ac24c4483894207ec2418c3485c715ac17145398ad614e230ac4a1043100a60fd84a10051085e2508216891707ec2b584a109163482136c4a10ad607ec136423783f612842b58236859312840fd82c888d312840fd8468857f07ec250856b057e33ea26bc1fb0942135a246c4a103f61232309c1fb0942120c6174271894207ec1384243894207ec1214291894207ec14840e18942) (ReplayFast.packedGroup 6 0xeb41d582930bda0c02301c6330c6a1164373846b0689170619387ff06090b1636d883b05890d1636d82c4815b121c0e54025932a02b41a280251072247c3c389690cc22462012c98f1316029c1a28999057206941a2899907520e7c1d683af075617840128997129226421a2c345132e0f544c74345932a0d140568969098913260d28174898b1dac35a434593160eac2e083a903f20dcc4ca8831015a028c1d685b9068a1be411584e50bda208419389910c06258c4ad833f098a1afc35484c88c071be42c786990db21b1432a86b90c060f9a262c88b11221be41f38225101a131439e84ef08f5180e406873c8bdb1d9c2f645e98212043420245c1932a02b405188c10b8110d621a87f68b8317cc2fa8587067604b43a384f51321114e078810b08090bb636d86f309d102b6056898e828710ac0a5413b8db6114a056c0ad0c7e190422c8a310276265c4ca891f1072028c1d683ab0b721dac2f686f9127e161c1da84e5077a17a44c58821064e0c4c2488764827f18fc3208459077a1bcc301413b87aa263a056c3a90c7226641d580ad08de13cc1c8813b068a00944c7408b83ca022a012c995132e20c417683a9073e0eb411581370af20ae4012827682770f544c740ad932a02b409d81430c720ea41d58999057a102405185b909b604fa0a1c3ab075218e42c68995133202b415e813b0b82102209fc997106204fc3b483450df208ac27281430aea0cec22c84908b83265c418813f057a028c1cf83ad075616e43b3876914820d1437c822b025a13940a184591316026c410832708ea216c467896312b61a1c19f85c082770f544c740d1982a075460b40ad931e0eac1d48639015a1634506813b1332028c4ca839f075a0ebc2dc85e101a217a61cf83a9075a18e44ca82ed0bd2009413b45e9857215e409b875281a318e42048997106203441a2822b028611642c3819f0923128c0968491033d10164cb857509ca101437685cd035105d60948122815b0eb44cc8639132a0ea41d783ab1316273c05380ad064e1ffc18582b90252048c09b8753131d02b64c783ab075218e42c68453014e0eb42c28999132a0e7c1d785b90bc2265c41880ad025212ac15c84c708121bec33586870d06264431a8633129611642f440ad932a0e7c1d483ad075e0eac2f089971062029c2c289990c72028c2dc80ad09b20794343868302de05d4091899109560ae431a8633098e102422c86fb129617a23a9c3a9073e0eb41d783ab0bc2265c4c888310e032524115466b8146136405645e9919e216c27240ad807a02b2068c9970df20d143b284e4815b09dc0b583190312266413b82ed0722102420c80d1015916364cc82af0b1917060b6803d103e0d1a228c99708a2067a2b5c755035114761f4898a84f719b433585b30ea606a205bc51d07d502b613b827b015a02da2a1c459069d0a463e4829089432024405854285f3202c257879505f112763f987c90e010bc640585e884e720243e487f304e507ee40487c90fe61704178856b03f6128424e8d4a840f202440582068bf7202c2fd482f90160be214ec7f30f920a722a7c80b0a9d0fd640487f30f9217041fa45039012140a241c7c90fe6120a2a2c8090a890fde40483f680531f24014448b90121f243f985c1091508de3e487f3046d0b263e487f3059111a63e487f308d10afe3e488090fe60afa26bc7c909ad12363e487f30919184e3e487f30c2509c63e487f304e1090e3e4824281c31f24070423b9016202411d442d8fe610b2298c7f30a61002e3f9800b17ce2ff21e6c80b07990fae40583ea905b202467f482b8fe62f92414c7f317c5209e4048d0082d3044c0b4481b92d218fc3208459025a233a2f6c7170bd9114621785cf08a1132640d88bf099120964cb89491062208e37c84e490430c0c4e7830a8b3319ac2cc481f864e09da007c031014e003a40dc0a30d390fa601883e88bef12ac18045ed8ffe25b428c85f68bcb25b428c86a28b0b0c6c2c2426d8fe620243e4826d0a06203c15f41cb9016147c2f6408b931a04ac0b8808b039507761cb81dd0bc9205e4058d970a0e350438586bd0e3e17ea003c007134520566108beb09f519e61e586791319204e48f8079132513f63f987c909ae10b42f5827083a307444d1413189fa0b9a01fc3cb1189009e013803f080d049609881250245203e3708cca901738243538e0a901333d44048cf50ede33da404c993056633da297c7f317ca14ba400cc0f0d951ff60f9869c83b326644b48843096d07560ec81d503451fe622286988feb05544c747f397b22f6c31cc63913211cb66d78d3b0e591fc618d87e08fdf00dc14f86c28d9f34fc36747eb8d7a36ca38cc7130e32067a3f4c4ff092d00f601e898c8fcf141428447e5861227c418347e38666026c18247e18666026c18447d98f92262c59485e304851f460cf86cd09d116fe22c85be8dab1e1c3be876b0daa0c220f4c1e913451eb63d687c995f6028c57e47c78c22335a367c70b0d9d1ed618b809b060d1ebe314862b033d073e18f81cf05351eb60708b288f5717cc25e415982b2055c15c447399be11cc67047a985ce307c61947a799be1684670472d8dee367224cc28f051a09ea02cc2cb00b20b4a173c5c1093109ce2e082e6840f17042998c0f040e308c29c8c370a8209cc1fb86110a8e)))) (q (q (ReplayFast.packedGroup 6 0x250c0af47b19a22215a3d2c4af0bf51e8e15c82288a6f06a41a084ca8923145c06e84908837264c192841a877f1ffc1df449f908e18a424f42e38a6e0b8a3c7c7a305c514e629b8538879b1e8c29c42c7879a0b1a144c3cd0511151641385448ecb209c68b474b904e345210bc21710551b3e61c87a48d0b2f3c414423b8a6208ea319c9690e9511760f2845c868b1da41a245c180221a1204cc837013110761e4841c8b4f028c3fe452f87961e3a0adc15b131d11266948856876b34a436742ed8c020d0a173c2af0f690a1e0d3806d03890a0e141828704710a4615783170b2d0a3604d898a8433265c10c8831132903ce19e80f28433265c10c8999127e25a41da899484330a344b68449185625a46fb84450b820a44370898d0146086441485ef1a0e265c4ca84391b2e32dc5ce8615042e20ac5fc8bf5100230dc3d286111a8e14bc29985370a7236a41f18dcb1a3a1284173876518650a3665b8b9d0c2a085c297882b043220a45fc85330b820a443708bf5100214dc29c8449131a265c3d880390b720a3418d8897185630dc3d286111996335c29d85f5014636a41f18dcb0bde26546cb8d0708720bb41fb80e90a4a351c3ca8c3305ce32fc0be88271a2a152404985550b4e36cc35e870b1a7e347469445c1889217044ca86330b0e26421f4c24b07d11ec622489890b8226442c386331329170628984591322161e4cb85cf0a3911263d8898f0b7226444ca898d03c20c6c01c89970a3a173c2c3871b0c06265c37c871b0e2a11642e084f5089202fc4c54587932a263401c8997097e0f2c2f488a70c0221c40dc858712c60bb2453c98d029e0572446c4f50b251ec63d88994900f0294034c08100d11ec64c489970b721ec44c489970df216e438d87150b8226423d8c7b10b7212fc4b1858713211ec6453839f1321161e46a88d1132e161c37c89490a3a20941cf85c108a6173c446885910b60cfc24884050f620d0426d84ef0996201433989a48dcb201c37245c1932e25242e0456b9a0e15aa309c151029e067224bc613092d215e69f8d2510ad1fc611f831b0fe227e43f148a7918622962c3812c87d305441f448a38d721aa41f345c1873e11422d3c439077a370c6fb85a6851f25b438b88c2851b0a3c146831b0a9d04fe4b4813f09890efe18e83bf0b8115ae6cb84a089c315ac2704131983e04c2450c2af094d1ec61a0857509b61ec244fc6f71a76227668e8d2489c30d042ba84e103510ef61de84c4913703340e2421b855e086a241c48305cd222e310888a913315d427248978b72230c377824d04ed225621684f88d6b36a44cb84390aaa365c35a4605855e1812377c3cb0f1e1b7e418899489c31bbc36f84e0911f0864414482d99d620b243fccbf10fd0a0618d82808b3b263c5d8818f04d9129e189830882072cfc0818b3c87d7100c23383cd094e0b1c1f5826a857f0afc2818b3f167a040466f8ce10b3a1682083c6ad0c1a1fe2082cb3d020a041a350c6a10d39222e356886f0d432894350488792d219ea27fc4ff092d08de2428236910b265c44786ed09c90bb641882ed10a1031e0878109021a031a428c8cb10a221a2441c96d0e2e21a2440c4af1b6508c6026823089ff210427f40998c460262427ccdf19c21e5c2b5413982721362370cb9d131a263c5d8818f109d18f641686e10c7921fe669885290fb21a44ca487b8136262a43cc0a30d2d21de30884a090eb34fc688870b1a4a0bdc37e82f890e3262401c831b10e221b2439cc370f490e5e6dd83971b7921c62b3860090df1884356869c883b10ec18c841c90db00e42f446d3825a11ac465405180a21b4a435cbcd105121a64638a4911851d6e1e5875b1195219e14c861e8963266441c84b090af1c2c69d86bd0dee17ea42ac24d0bd1214e674882c90a309341e585e89097185410b882b17f220045fa884b109f1334216484d834a069c0ce484b81c22ca2424cc330c220b9c25044bf9192289446642618c6e1e2a12fc98d19be0a8c12f8261030e12fa0e3c1c713ae0722422c42d17e90bb62f982ed0259210621684fa907f119c40fc4a707d5205628087a70a05202e6608cd2901333a44168d108fe70f244d147c981a20014364479597ea1d922e5c6bd1bee172a3b2cbff0da2302440a47539a4a1bf23a3c91f12311c1e61982e68e0310b45fa8c0880d301a426146b58d7a172e6d98dc30b4f143c0e54107820e268a20ec1e30839153e13f89bd04f912362468496875b155435e85a70a9d07766dd81dd1b7902662e78706808b00944c483ad0b0a2632017c045013200ba2dac02d0571127e2da85cb0f55125624a849e8d0f24d427246838cd6141211bc2370562140a33ec84312d224fc33e466b8a02140a2f4c31b04ed0bb622c82ec804b00944c6458b99be162c670439f8c6a0e7a1a3ca1f0bd10096012876b0cd504e609c83468cd700944c88637132a247c41c896912862462330c3410f8118ce28b860d06760d1228ec701132d0a4e3ff84d8804b2664012829313290ebe22c82c4873f13d43a3429387520e7c1d683af0756263c2f08997106226444a4822b026e0a4c1d683af0a390a4e26482b8804b26441d583a903f200941498995073e0eb41d785b9131e17844cb894b132e20c42f6822b0df20c042e7881d0f321cf422c84ef0b4a1d0c09384048527) (ReplayFast.packedGroup 6 0x1b8c66b41eb83d61e72219c4ab0619013e59f843316790116022804e89bb149c29286b30aee132e36d8674899309242c243478c42166432442e9932e24fc411428985120ba2063c997068e031a050c3e906ca028224eccbf08cf1b44383440989ba13bc26540c39bee030c68380f58b1a27f407a439186e60db4204434593fa0e420d9c83b068902fe0f081b3017d0c1e07084cc814302841aa824e81430fa40f0809b063600e405082b9060e18041ebc06d00ca0ebe06a80ca86cf335c10ccced0e95036668e8504809f013c4b480d9043202d44c6898f06ca0fa44c54365834e15940d381a50c02067415c871e858b0abc11dc313104103664c5804f043202d406c89911b960d946dd8d9706da36ac4fe896d12d237dc68e80f51a0e30ac6a3898d173a1eb427b8cb707c6185410b800b17fe263c0c7886b17f214cc60683cd0b8e21cc30884a10e0e1b843ca40d9809e08646e580b51b2e25a42c68d071a3a37dc4b68d47173a1eb427b8cb707c6185410b800b131a2ffc4c786e1031e093c1f4886b057230ac5fc8bf50f2a10242998c0d0d961b3c383836706e60f3406c40f5855e0f5a06cc6111b7636ac25040c399ae33b42a2854708cd028604d85b50605015601c831b0181013e027891f10721aac4c8404f932216e4162898d007215ac06e860707c6086405a860309ea013c2c980a300aa1fd44c783cf07ba276c11d4055931a181c2dc82c5007215ac05a821907c6037430184f5009e262c07a831b0b26028c4348851049a21541ab8631060a0f2406c83ae809f06e44c6804f0fea263c1e783dd13b608ec0508583099208b415c86010e3d013e5ce8615042e002c5f58bf70a6626340f08df706362c4c3d684f7007232dc2dc8dcb10d2220c428887b049a11dc6a38831018601542a78d071a3a36ac0278d97072e262c59487d90bc61a1424e8bf30f2a303c36586ee8e3f131c1b881f88477263420e81e103720c6c01c80c30476262c30e83e9084e106415c8565034a13ca377c6cf185614e44244607931a0b1401c85b90ad60e7c4c8456b85d61122162c2c5123e20e43558990858b0b144c5450b90a620b43cb85010c0e1fa21a9c2f505ed0b1616289890b72215c4c842c58432142c1a9835509560d946dd8d9706da36ac6fb8cb7173a1eb427b898907c616e46e580b50c2a085c005898d17d62fdc2998c2b079a263c370818f132221ac2f682c508ee2fcc3ca8d471a0e303c36586cf0e0e347443b450b8a1626242dc88571321142e4c88cb7131a02d410c8c2b173a185410b800b17d62fdc29983cd1a3a26242f68d471bee1eb427b83e30b72372c1cf82c5131e1b841268459031e0fa40de886b05722fcc3ca81f91042303c36586cf0e0e0d9c1b983130c2236ec6d5856a88cf334c3a588531a5221d205ac3ab0169100e6cf8daf1b8a143c20182c704d6207c2338dc11b2e142a326c5070e3d16864cb89490df2139a2c0cd2b1a7d06865e181a117890fae6df83ea8ac72fac5ff84968537251c2c040b5931626544c880cf04320a6c05a85630bea26344c783cf05d626241f481b90aca03a418d843b0072209c1d745639316265414d8989131a086405a831b087600e42dc80cf088a21a4428824d06ae20e431883ae889321a4428871b08d50aae6cb882d0eca34a469f870b0d7a36cc2fd855b0dee157469d82c71a4a09ac68980b70a06143c67087971b860aac0ee43af9312026c0f085f1018218740d982be816b264414d8989016a08644c7898d132a0bac07489f908760f3c4ed87f50bea033c413823b0136262a11dc989063606e44c681e10072015406085f1131618741f4856509920afc300819d036208742b140b593220a6c4c4887b0b722634222821910fa09345ce8615042e2fac5fb829b131207844ca8b130f5a13dc01c8cb707c6372c06785ef1a0e10ec4fc831b10da30ac2a780550c6217c4377875b0a5e013c05a8dab1b2e37dc41e839703a22ffc4c58b290fb2178c24e868517e613e41d78ccb1106085422c8d4709ea08ec67085a10e461f343e043af87be263a15fc4270832103214dc99505360bac1cf8990853726444fc85b9088a086443e824d132a0afc051839f0e361c5422c860308d61b4c0de88790db2262c46a88d10d8a12ac1128353098e1bec20a880d0c12249c49b87bd0caa19343d5885d03d9073e0e781cd05350bae2f983af02590afe4c885b9088a215c2dc82191b96033c2228beb132a17b44c783df079e332c1628bff1b2e2e7430a8bb1177226344c7818f10d62fcc65b8c2b042e2fdc60786cb10e618440058533079a335c29d8d4713f210ec1f18445049a1c6c38a898b16520384370879509f61c1c65f817d19a615144138df7102e32dc6158615042e2fdc5dc886b17e6303c36588730c22002c29983cd19ae14ec2a28d9713f210ec1f18445103a0bac1978d1d03a2151c3f480930a0220b43b28449196e34446898d070a060afc20f8ce116221c8c03c87fd0829205e45083091a0e0c6c188874b162207442a487e90126140441682bf102d215e31084df0d5a0e7c4ca892f058a1c5422c812d105716f43cd858f1053192c324439f8a260e7a162c87d0be60b14096860d073d205e6888d2b102d209e48f89430c651ff63e782d483a3305460b81db03a11cb63968dbe8cff36ec33f8dbc8f6b)) (q (ReplayFast.packedGroup 6 0x183a369c98f04b6068c099866e8da315c40d140678102019a1afc6c506bd1ade12d866e859b2934462405f93261adc16640579326017c35b8056844f14844c78bb11772089a365cbf31322303c2e346b390221c5c37c874280af017c02b82cc808f262c0ce84ab008e014a2afc0df0abd1a4e3d68521177221ac3ca468f9b86072e28781ca8ce725a4096869a861b0c5c18644979802125a336c337065e0632317c98b1652178c26b41cb8a3e072c05b80cf0511066e006832100e2130a0cacbc3178a263c0cd819481df0e240774085933218dc317406180c2021433746038c6e12ca2fbc2af0f19120e4c4807903c21d5a216cb131312262c59485e30ac50c9e6cf82f0830b1eb42908bb910d61334216879517d62ffc241408d864e2082034c0690339020e04680830309172616e82d480d321343608068880b07cc20245b7857209fa02ac98903c2015229ec3f70a8d14be31b84c4853f0c6c15c830c839f0a6414f81ce850b07c4142421f843e0a6414b41d78df610520e7c1d7039d132e41a84ca8a4b239440d44db933218dc38644b18c1a1a620cac19503451286255830889332664316870e838708b418440898112070a15ac5250569101609b8202879f173c3d541d783ae074c0d1424f834a093a113c2270bd621aa1b3c6bf0d3d0b1e099838480cb069c032420587860812113c4f7044e1a12155c35d0ce903ce4c5806301e509fe19985f6828f20e435540cf888a25a44cc40458d5a146434c4025808a00943b589988187332c2a0853d19be33843cb8cd70eaa184436480a1983e1b3a012c045014216e44c78991004a0f7c26d4025808a028438d80250be60cea012cb9d0c2a085c005836717d62fdc29980251856110c0508cb7079a16e4022814713221c6c3738ccb1b9610ec22287ed1a8e2ffc606824d019e26344c7818f080a2c443d68bb10dc2262c59484f709f621ac2e3879510e61c1c3088cbf19ae05f4669853b0a8a26546cb8d1d07c61dac3b684db0676151c6fb846b0da60f3c049852f0186140441682c71a0e0c4c13f82ab1b56252437c83db8b9e1e4442e888886cf0d9c0128991131a11142218045014218840a383db080a262435684df020e163c4ca8495925e16f4414879a880b16e401c89950eda11221edc0a10e3601142f9833a86cf01143b5899886cb0f2c36f84be814301140508025088a16e41d5899510d217cc2fa833a82db19b423e411381c22ca2061c7e902da176a05ac4e5143e0f6a050c0450ed62662022c025016a12c2012c5b9131e264435980a1008a00941ef84da804b263c3598025014201143b38d470ed60af41f18dcb0b7226340c78bff13222e7430a82170016136c65b89951b2e1eb427b886b17f2303429985c70a72262c1f48c2b06ca21cc30884a10e0e34740614045808a2652050c02501420f2c2dc898f097e044c1ef899710622652089c5b9004a02841e584bf07c6372c359898d131e063c5ff8b9d0c2a085c0058367057a1dac3b3876d1a8e26546cb883108d6265c0d78d1d18561eb41b284f710d62fe40898c0d0a661b2c43982e3196e184406187070dc21e521b3c6b3008a2652134c61106cd076e24a823082db076c08241138dc22fd2050c5b9131e264436d840507be136c4ca8025131e10141ef85b90db61da43b6812d131a02844c8898910d2258c4ad8269132e252441887690eda04b44c485b90c06161c24c849102da044a26dc71b0c05101668e86db0ece351c3b583e3132a26344c7818f173a1eb427b886b13222ffc30a821717f230342e3800b0a661acc15e80251b9616e4202871b196e180c29c84a10d9e1844615870709b60d941f4898a89b7365c0614405996e26344c7818f173a02843d684f710d626445ff8615042e2fe460685c70b721acc0128dcb0db60af44ca83e30ed61d9c6a38d1d0ed21db40968869080a30ac4398611001614cc29c898b07d20d946cb80c30e0e1b843ca44a18dc21e52061c0f51a0e0e446d58ccb19ae14ec6fb8cbf0942030c6dd8dbd0baa08d4151440592b6258c3b68769131226444cb86030b42209430382691062252437c80df0922173419f857502da13bc26d87430a6e203433983e682db26244cb86d1104a1014088833f09b605b423188051145157e2e485b70abd170e07885c3068d181e4cb8831018d0a06410898a84d326444cb89490a2e1834349868f08a2173c3db826881431acc36d82bd131a028414087670db502864ca86b30db600942dc898f131a1c7c39187510c0e02844c54751849a21b2391c71f057a26444c6899700722154436831b04ea20944a486f91316224404d8229103a16941a5873d024e13bc270471f8ee21dd4377c12d11050fb61f689908c0f1de43bb812d0c0d1b6e3598045132907f64b481fc8da3265c2d085cf06750096012898c8d6726643b584b1933225a44c884b1132918c64cc863712820762303c90b1212230a301c9970ed21db44a486f908a1179667685448bb71fa424785628b6b158c164848f0fd10a0e0c3817084f71d4413d4025804a13244c44281847e00e414182808b270c6c410458d8c1a222a21bc0ed086d0b1e6cb874b1a52152c04987b084770cac11d426b858e09aa2c2c7bf146a1ef22c1c6ad0bc915de0178342820b041459f42f59a760bd22b5c5db09090c3604d830c8a4f) (q (ReplayFast.packedGroup 6 0x36606c8d3c87b7250c1ed41b38e2a06ca1a2c999068a103a1edc76b10721d1a02fc2250e1e017a186c2af06190ee64cc83a708d90ece0a985e0874b1a6434e898f03e6012c101815513190e8e2e28990873f085c30a8b9c8587028c294422f807a08ba045c6ad011505a61618168870b20dc1ed43818c46125214fc23f053d0dfe3b384dc808f011c4c5427184e21a4a1b2c8430a490d8608785c2855703a415540bf817e2622194c77d0f690c9e071849081b7204406d419b834e066a102c24104090c3e1e1836483d70ca40f542f18eda223207ac0f513310afe15f8998858f1dac33e4257933212dc522840a812f0fe44cc4067812e019a077c1f301dd012612b80488583033c2a842598eda0e7a06bc0d71a6107de388899883e3110c12482c4832b008c00f819483df00e40ae419988de2484409866682cf059c4c640cd819a264a0c0c603133105fe0ef843082fb24fc3e1416984260b0444d844e808f0ccc02340ad9b7e37d4056416584b21e220adc315061e063206dc81d08ae1f9206bcd3305ca07da05dc44106620c2a015c02b1321022e04586d0817318b449084b68107264c108861f00ff02ac168403b8dd2116a015c98f00561be431b87850f0604b44b480b90efa372c124876b13260c4c01586fb0f0e265c4c5882107660e8c1db803b0aa2028c0f2898d0ada12ac0de815b00fe067c22c804d02d100ee65b8c2b16520384113802b0df6372c3be82490f0e1dac4c98313131620842218df50dd610f42208bb10c6e25a405c87b31a6634743db8d471a121e1452287830daa0cbc1998ccb017604dc27881650666332c1978dcb0492264c1898821088637d40708227076e0e8c1d9843d08822ec44cb83d512d230ac65b8d471a12263402080830c6e25a44c981010076191c369408381ae2c4404180750075020e26480390422020c06d416593122c4c2f180d68177262c1978dcb076e265c1ea83b3087a11040c0837f070a02ec0c6898c81b7078406540d7931a063c5ce80e10a42085c5fc8bff181a171c4398611001614cc1e68cd70a760fdc2a38dab09fa1e543838cbf02fa334c3a58d291a7e1c2c17b85b50a0220b46888d251a761bdc2578db30ab60c9c28485050a060aa43cb81d10b322fac1364083932e0cf406b8083058d02e63be8dcb04921dac4c9831300561edc37d87850f0e1e0c0f9898f131620840f881ef137e14b421e83b307560edc37c8381025a18dc43c81370daa0dfc1c2817f065e02ec05c40cd841e0b2a062c12d0b1e07cc331402b931a00ac4ca405393160ccc0258052805720e46e5898f02a606641ea863712d21e143c1812d005626242c781f3131601040628b110f5a148410b800b044e2fe42998b290d7e1b145d88c2b0efa351c3b58d09132629143c38cb7062609241e68821088210f42218df5096e120448e891b0ec62fac32380d117e61b2c68e86d310e6365c172810105b20b8430884fd031a1e5427c83610e0e2ffc0258cbf09f6332c061817d0fd2334c1fb874b0a02151c694882d012634fc688870b1a4a1af469d86f71b3a36d42ad82f10a1214142c58502818b1e143c1802b1312372c0cc877d0ed6264c3c3898d018a0f0c01d40c580ee264a01dc0711b96263c1ea81530c6e25a4096858f03e6262c02086d3091200ec0de815b0252067c306804d0e3611940b4403b9b96096418983e9047608440ce83b3007500ae0cc87850f061df43b58993148a1e1c03c8969025a18dc43d8dcb13260c5c3f280db0ce6262c19b832f0d3e0ee41d280cd131a25a431b887b1b96264c18b87e50772263c1ea80c50c8e00aa066c1f313260c5c6e5898f07aa18dc4b4860d0c16263402084890d2e03343d581370cde059422e46979b96263c1ea8041091207844c98317131e25a40b7845d9326372c323871f03460a040c681f5887a07d206dc99312d218dc43d83b91b960c5c3f2898f07aa262c03c864708ba00ae07b80d701b6035401546479326265441c871f0eb20b3a1dccdcb076e0ee42d543a59b960e941d185aa843b264c18b806f05950836106821c8503264c21182e10c8d0766107825283331df46e582490ed6264c18987870f7e0a046e583b7075618dc3c28783025a25a43be8249132e210c3b58993148a1e1c06f898b0d2e1e0c31b8785025a25a44c58997148a372c22181d9076e0eac421858f0a2e1afc36286990d7206644c789971086012c202851c83331c6c472822b09ca233c2028199032601343de46979312116434b47bf932e210c2c383a68f7b269440687428d2f265c6e5831710f61dd43f2881d11ca08ac3a1804d022a101434b47b19326107c15782ca89430ccc25042cd859a231a3cec40502f727740bd4779929213bc39e4777814614641844775862e1f823abc75713311dc601c898c85a7028c28c85ee80a3016402882d28eb726644b5877d0eaf136c52585fe897318b449084b8863f0c7c0e78077038d0fb64c885b30c420fb23a8cd2b0a9a024c2aa855d04d602dc2878dc31b661af43858723913a350238fc46f083e12da2fec1f30bfa163a015c06306c200ac0d1470f8faa1f744d2456b8b6a15ac3f4448b891614240fd870d87c63422105c20b04391a4e34987068dbf204420a46db9a7a1bda338c62d0ce101f64c781a304b601f4337405780ee015c0e3460f83c2) (ReplayFast.packedGroup 6 0x11a63d6852081c3038427b44638c42160a1f8c71909910f1631d855e82eb15444c7415782ae05d21dec77b0c8d02e605c89988597247c16543b19086221a193c0df064d0e16267898e85e3118c4c442c38ed2132a113c62505e106be12484430aed05f665b82ba822730ac1cf899117fe05f4089878f044e06ba119c39f111e08cc615878f10e613f4161437f8f0a145219ac53306690d76439878e866b1aec3c741af835e21ca15dc2bb073d0b4e070852085872fe45fa8800857730ac1e68233044e038459442ab869a0eca148c99117fe123c311423380162fe429941af97f230342e3419b93162ca42f1802883330cf4065417d97fe264400585350a66123c5f58bf6822b11a408a411b84aa1f8a016c02d1312144c0cc817d014600b44c4851902361a4434a819b13260abc322417d88b226340be8994833713144ca41998be6046a09fc0130335046e4ca802d131214642898517033223944b4898b027e046c4c981f110d1066647289690df20d74221847f090218fc4ca8385132105964c781f3026e1e720aec23f114105062f38140805b25a40168994823314a40ce406780f2107c0a4402d906600b42218067127e028c472811b131a04644c7802d078a1dc40cc8993027e037c0ae4119919e1a4408c85f3098a0e9c4c98671123211bc409814905a605920ccc02d00ce263405182d3114e059208dc0a3023611dc09f899282bb26343b8802d115a0f1422180a3027e0dfc0d7821d02ae0572016c02d131d04f642e85de805b23944c5896900ce24fc051898d132a00e40be824d02361c54016813f13260abc23b840107de0664319813d076204b422481bd0ca5066640981990d6206720bec8e512d2210c49f80a30dae230c2ec845702fa0e9c348899312322184155860d0bdd05260d28666822b176c24b406f86120ffc1824067802600340a48067014601bc126834280df052415d806700260034051806f022a08a41a1881d08b901be03789930ed624fc4ca891f099618ca10ec249068505f63b584cb077905260378993132225ac297899480df00340098321014601bc1c4806480df05240378067002600340518335127e1df429f4149801a004c1908067014611e2037c98b12d22644037852f132901be384899112d201bc4218067037224fc051829105ce207422785d90de6115c2d282ab0f0613a416181490466124c295406f80de0034009832100ce06e449f80a30a32145c30d898b049a0b9c22786f3103a0aac3c1817d084a084c3d083f10439019e49f80a30802033c1ff83ef0e8e145c4c58067131a1d344c9821d00de0c5c1678991013a00cc4ca884301320e9c33840338c1e078409581a3067a00ca3a6c9950a5e26423a3c98d014601b402a470985a6263216fc10102060b7c24244e989d2218433d457b8a0e1c22155c0eb074e0aaa06ccd090a0e0362091c57b024604dc2d045e78bce1d0a244c48913111c7e4c68711831e263a31ec63d10a51bfe09b81350a3a264237dc78713311bae38b8781055e1bfc3fb450190a620b440785008dcb1b944c946e993261b9442646b18f3e03322fdc9990f0a1d5a25cc98900da0152212c0a50d62130a18ac93f09710b766cb8d9d0bf6033c41741f585ba0b5c0c641e3884a078c18a81f48777092422183ba899f054c011801f00360f54369417586b605d2231c4cf08c503fe59f8b3d020203fc3d346778cee264224cc5b907aa21a2101c9990ed612620bdc17b040513e635e84f88dcb0c9429440338066032a370c31b047e1f8a07bc83908fd01ce07b80728da300e41e1831b0492025235dc6cb10e50a4e4c485190525187630e89968aa3054c35d40dd81c603742a846af88de107c31845698dea1f420bfc17f01ad142e2858d308a7f1be435742b793260adc2b4424f86aa093a29dc53b0a7e203c66b44cd8f5a1332353c6ad09be24bc1b04697887610fc4d1469387d21e8a347c96d008919f65dc886a8cc70a2c13c4293852626222b0c7df0ac1191e40886f10f71188e6068c228c3f040c3e445618f4e214a279c4df0ac112de5d8898f131a2e7427944418c6e12da165c46f10260b2a1b6c36d08810f961f289a51236246230ec5750169138e4728717097d0e164a08384881f138c4cb42db881e2662003cd311a660b6c003870e8c17256c35c86e48c071fec4d245f192d226622f3c1270e99051e4b481468b071344096858289c717344cb88911062138a2f0c98f0096263c09a83df0405170e12c84508aa304b41474299879615c213ec29904f909de1e5877104ed14a64c98079083e033225dc96b11aa1ae4401891d097502662f980988a4b08442a7408181022662285c70f1a6513ce0c7818489031164240428f91ca0a3a1c9c6a7128613ca1c6cd1d07c6349469f8d3b0e161bdc17b87a481fb03f41c683930c39140e2ad84028817334c429840b19c113f608986e089f336cc2ab868e84fb084413e41ef83de2632204c599068210240d444dd89de1f343e240b5816a265a264c19f0de21f42040c839010110c64cb88e51109000e218800301ad12c64b484b08103248412b406b80d60204261449586b60ae2248c2051319122604d85f08903210c47288c288bb08fc1a5445781c60374227c84311ca179a220c36f0405103e49f81f7145612ca205c8530a161d5466f43f98dee))))) (q (q (q (ReplayFast.packedGroup 6 0x1340aa8d1d196e033c4c5818f16522ec41698bb90aee2e7418388451856131440088730d5a030c6fb800b0a660f342748d0907ee06ec0c18d97030e062c06b85470d1a07046a3809302f620c41f481db12921b1435f8dcb08b2067c25f800111aa06441b683df06e6332c3e381e70bbe173423382a3197e08646698d2903fd064646a88310df223944a48329104a139c26c873f0fe20cfc3dd819105e107fe4298d3f1a221c2c692853a83cf0f9c0f38417109a10320e0c09911ca252440882ff05e6134437786cd0d220d8a0ddc3131a1220c447289491856372c09b86ff0b42177c099889103762394268868f0dde1dec34a41bb88ce0a8c0018d47197e365c2a38659012634a469f870b0d7a0b7437b8d3b1a4a34444298cd3199608fc0dbc23d0941047606788690e2a041a088cd1d1a5215346cb849b1b561c2c35e8db30ab6265c68e8235039634446e18853054a1b1a061c0cf12421b3c32f81170be60e9a050cdc3197e36cc32c85ae811b0aac6e58b2917621ab44ca811d1322262c05089931a0e137c12c81b7132202844c98259132a1a9c26f898b0d8a047415581f30d5a013404c82c7131a0fa40d988e508b204b4306819f10d20444251895b0776093c15c808d048a030a0dbc9971b5626341f481b3025a0e04306819f02221a644b48c2b036e093c15c41b7831e0f8c26f898b091e34741698bb90aee131400581f30d5a02345ce8307108a08fc66582451bee0fa46a38cb7083a093c42684ab0d2618041a28337065e10640dd81c1036e365c33684c301aa07fc3638703040d030e426839102f60dbc1bd81f8811b164c04640a1931604741628245049602844cb80c312d203d2061c0a1132e04744c582c50496091407a8995132204744c582c50142265c4c6824d0d5a013449081470f0a1e0c096849902ca082425840a19762002c59482d3177215dc2628533196e0a4429c8bff023a26444c582c5047e092c122824d0d8a1afc2478d47132a0aac68e86ad1062239425f898d173a063c18388451812030c050841112d203d419444118d7e1b1412688e5106212fc46a88d10a16026412582451b9619ec08b86e30dd630ac6848df708ce0fdc65f85470cb234a469f870b05ee03d435a432991aa1be447289491062114c412841110ba0f9c42c847d101a0ea208ec995055614644b689910d7e1b14268811d0bda1c5c40886670652045c2f9812d08d61b341f886f10b120c4c3fb86df0426200c38782d0865325b4022428592420ca20a5c429066e0a1208ec519132624bc3b387ff0d4e10ac08e814a89b3265c4a483e70dea23942724433862608fc219447b843213f46838853058a334c11f8cca880b32fc32c408d811a13621d4c47b0b490aae22183a912da092445988bd12b6258c4ca898d07860aac4cb89910132262c0f889930d4e0964161819f09460eee4cb88250c0e0cfc20443a98752054c4c643a98e12264c1d481f113150ea602683bb06ae0d341d484050a3a26421ddc249131a0f0c4ca83bb076616e402281170be61b3429f89908e1326540d987090d5a1a6408b86e313211c2626f86ad0d1a18341c089908e0f211444a46ed85de140229fc9970df22524273853e8b77265c2dd88988dd7248432146e38be6096419d82ea8d9f00b43fc46738d5a24841bf81470f0619ca35dc6010129076e08881da8cb313dc30844f388ce21fa273c6590caa139a149c8e50dad047608f811d09e500f601c803d0525076e08e81da8d671cdc134cce1199609a205cc999106602e2327c155008908be325864f132d076e0ed822e8c9f193c2cc86ed09cd1a5641886dd025a233442d867486fb0dd41be817a8d2303bc4454685903220341f6467b849a2394461466790221baa1d0c35707420f2c23f455f9066157a1a9cd1d07c6349469f8d3b06a5160e2c18d9c8ca707b44d244f99a52152469f80930e1613e22e3cbeb0b8d023e04786f68c3301e430c464791ca1aca021c18b00860172322c29117d61b2a267ccbf099d13ce35684f281eb266442680f48af7067c0968790896b238c4a284b48a07133442087e9199619ac07f826c89e3330417740d9895e36cc281408f8af60362024c049131902260478088843f0f7c0258333043d13b6276816509e118ee12485928c6730ac4394625931a054c1e185708c470f0c1dd461b93320e9c3ab45ff93321e0c2ff42d98bca183c28a415b932606340ad82d9059d184610c852b0c1f203c669444d93120c5c226447788ee1a145d884cc860b207410a89f9060903060dd81c1018108d66cb8d290a9a024c4ca8dab1a4a1c8c3a8870b1b7636f42ea87a5046a160a0bdc17b131d176e42d83f08b8f225429a84c88b071bdc0018d3a83ef0e9c0fb457790d617ac070455f923e1dac33d45518426170229dcd3b0a7507b60f687db0fae06a22a2c4cd108109ee13d85988a771af437b82dc8a6b2ffc42040e181c21a145d883068a5f11e4422871117350cd6298833486bb124c24b853305220d721f2c83307c900a616980288a5733bc3a5452199de1d9228accef0a8913f6676876489f71b8c29d44f78dc63362274c6110a75133e3088cd88997308436744c998421c1a1cfc39f17ed13161cf8bf880170e7c0054217842e2fda24bc21717f1124e10b800a853b0a7427d4479853a2fd223bc7ad09ed) (ReplayFast.packedGroup 6 0x344c6928d3b0dee12bc16e412387d2026c31d81af02a61254094812282ef26344c8898904d2262c0ff81931bee265c1f187f1162611a40cd8b290aee125c68e8ccb02fa32dc0c781c11856372c5d8862f108a200443984e90f8e05dc3cb85e50a8e0baa0bbc1ff036605dc09681930462256c4b18b9d196e09a44c4898b0fe2332c5948b1308d2066c2bb8497052218cc3e3817d09d2265c0e08dcb185600e46fb81ff06360f8c68e809b0bc611e42338cbf05b2151c14082c119be3384394875d03220a944978341044a1a941b042a5882a1dbc0608344846309a44cb81c11b9626244c58c2b031e37dc589846903362ca42bb84970fe2332c2f181ff02fa32dc118880110e613a43e382a519c226241f18d1d0fe2332c6a38467197e0b64669854708f6214c69482ab07190bae422849d058326243f88ccb19a634746a3847b10a634a469f870b05ee0be437b8d3b1a4a0aae68884831a0d0a96392872f10d106464c4809b00f601520bbc269132e07046e58989131630ac0c781ff032637dc1f18d1d0fe2332c589846903362ca42bb85e31a8e05f465b81770f2e15045d88b9d04e2212c65f887309ee0b64669847b0a8e214c6948d3f0e160bdc17c86f71a76349468884831a0d05de4cb898b07d206e42b28989063613d40ff876d044e135401c809b125e05dc345836106821614060839282ef2e746fb81ff131209a44c583e31a3a32dc3f88ccb18562c4c234819b165215dc24b818f0bc608c440088730f8e05f42748997038205dc2f2854708ce32fc4c4898b0fe2332c66989970382372c0c78d1d0bc62ca46a38b1308f6214c694838d1a260644335417789ea1db411384d5125e33840bb872f06c21a2439288688503265c04d881d049e1a4a134c99104d20a040ff8099094615bc15a819e850326344c88997038209a4090811f032e07fc15a876712da128c38b81b305d611ac377847f0b121ce447488d5044a1b7a134c98d132209a40ff883111ca15bc3b382b512921be440886ef09ba070430e42699322265c4c583e91312026c18d803903fe064c127823b81820ae41a24231908a2ec426b422b8dba2292103c30f0cc507fe4c6898b0906264a0f3c993055e2624192824f00f214a44c4822d00a907061ea818b869a062a0ddc99711ca20920d4c62112d2026437541978d4a1afc33484ea832725a441c851a83232ffc5d885b48317054c311417799c21e5c394872b0cc105ce4c8817702e6265404c81b30c1906261f482b882ef05dc310899082ef002c35686a082e705cc28c802d0146264c05a821b048a092c07a41738016264431086ad0d4105764cc893f0b5105162808d10824f2ee42bb408192d2020205ac991132e02d44c989950132002c0d9858c822f206425a40c7932e1be447284e5028a08aa05ac6ad016a18ac289800b0d4102d64c88621018e2644310815d132e002c3568127019e110c2cf886f0312045c09680a3131610bc06188e508b202d425f40c7933225a40b98517018d05ce4cc899712d2188400586ad0d46045c08840c7932e26644218587077102d64cb88e50de602d40c9851d0b9a265406388d510ba2164050811f0242179c40688190b6613ac1f340a18b320282093c2af13220c4c0ae89970316028c28b821b0b2e08a4217824d103a1be44a485a50a3a161c47280b5024e065c2e68173046205dc0d484ad067613bc21087bb0fbe1f4c3b0825d05a1062e4c8800b1115062631485f30b3d05764c885191116002e00586211321056e00586211321047603b828102b504462f983b881df005c00a86010475028623e81a8811b214c290405f8152103c27a841280a3028c34c400b801626644b4808113290116124867a801702344c889950322264c65b8bb100162ca41698bb90aee1314299808d18560f341558995131a063c5ce8307108a200443984e91322064468483f70142265c4fc81f3009a0c4c022811702aa101c0c381890316035c0e08ccb0f8e017c17d80ef041e153c20f805081df262c12784aa80bf1a343398df70be610fc21d86c50d7e033c6e58d1d03b632fc3088cd31a5234fc0888d470e2e1344096846b0b12204417986cd01de1fdc1de88030ff60f42022c6ad011a033c4c880a1132e0aac4ca898d032232dc5d8800b16520b4c5dc8577098a14cc61583cd031e2e741838845100221cc2748d0907ee27e44c58dcb1a3a0b04022869b0186351c28b8513199611ac23f88d111aa047436286bf019e013449083ef128619c41d385bd0f36192c32a81650c92126403d87330e6a017c3dd411d9bee0474392815d19c206ec11a411d90d21cbc08e8ce1037608d20edcc2b08cd07064c5823f043e08f42f0805384b612ac02941bb89e634420c8c6ad09be09640d9812d03070e04083415d8e4a1aca08ec72f0e8209a2061c33302b902864c8808d055623944ca8099023a045c3718993009a0aac0468991132a239404c811d0d1a045c0e08d47196e2ec40058b2905a62ee42bb84c50a6630ac1e6898d031e2e741838845100221cc27486e31a120fdc0aa86ad018637dc21c898b07d227e40678dcb1a3a07cc0dd8183030e062c6cb80d70a8e024c0c881b901420df41b681cb049e06720e5c2450ad902866d4855508ce02840e54191932a0aac04688e51322026408e81170dc610fc4c689f903e6)) (q (ReplayFast.packedGroup 6 0x1a742f485230f5d01565ce80551762262c59483071a1200bc00e817d196e02044c982af049a30ac07e8b9d0c2a1c6c4478497131a063c422880110e613a41fb8d1d1b2e0c5c10a8d470df2332c21c8dcb1322119c4a480990352065c65f84591bee334c0dc84f50f7601944c683e902320202032cda90ea20aac6888d3105ca158202acd09005e00740be8cb7010226344c58c2b01fa2e7430a888f092e063c5d88b29060e2114400887309d20fdc4c98055087e10ec14988e510d217d40328df702aa0c3c6a3803919960abc18b84391b96119c0cb8cbf19a6045c1848095065e01d40b541179b2e0fa44c982af062e342412281911a221d4413c8da881fb264c07e809b131503f6040852d055e0c5c39880551315036e3f8898a805300a443540c991ca081a060c1731325019631686ea8093019400e8991013202044c5809b00920194017801d132220c406080c9056a0a3a064c98b0fe20202060c065005e0074054852d12da00744c6898b11ca020401c830f0df2026c08f8743103a229c3494049849a1be418d845900921e62054c83111ca12fc46a80bf058626444a4862110d204b411384f50d1a02a408b859107da1a141d440bf9062234446e84be80cb26344c9898b013617ba02ac01d0df22394040811f01b61d0a00ec01d023602044c8862100aa111409d4055823600742f6898d00720c6c14689970102262c1f4824f03c20ae41a186930c02019403683ae803b262c4c683e900720c6c04d811b1322064c4cb8081017e10ec4fc843f049e078402a80c909720304244819d003a12a40df81b50aca180421380fd0416063410081a2817f262c4c683e900720c6c04d811b1322064c4cb8081049e02fc11d417787ee152208dc991023605dc26886210102264c15783170d1e0a942fa846b07e2084c30c4177931a02040f389968233093c08c411b8236262a0b9c075082e05da08dc11b0102264c04d80c28237262c0178081131a264408d8921028e1e143c1812d01ee0f2c43d8993055e0c5c4cb83e902e60fa44c982af062e265c122827882e709dc1078278823702040b98445196e30ac5ce8615111e125c148887306ba26346fb8d971a1213a41fb8ccb005e223c5ce8d471b56063c6e58bb1031621140ed8197197e334c1018853003203c40ee811a8407351c6848d111a3a08d20c8c99310a6337c12e861882e7262c017808113260c5c157899102e616ac122824b032226344cb8203028e1e143c1812d01ee0f2c13cc0391326093c0f0861900f201a40b382110256116a101c99301ea265a0c8c993132e248407a418b860e2ca20b9c09b131504d60a781350cdd046e0bf831481b7207440882e680932044182402f805e110c040402f9316046c017899101b605cc024849106b60a7a017c99101b6046c0b9802f131505ce4cc8943040500be08d899102e6263408f86f912920c6c12481c1106200e41e1802f04f223943b3881105d61d7c2dd4173932e07044c6411b9322264c0b9898b04aa0c5c08d830d0eb505ce4c581731322264c06d8191055e047c323863a82e7262c4c9831701b6264404d8173049220843b982b30ead05ce4cb83d513221d6c0c5898c81b7262c4b684470dc2111c0b9899101b625b4017c6f90c4216b408f809b063609240178343060a06f43cc88e508b21d0a06dc08112da111c4c983170236026c0b982af0ee6047c06d834a82e7265c04081c11319047e0b9811e86332044378874e856b0ad4115411993260c941908118862b347415540b9819e110c05c40098d8a0022185c23f094d0bfe189852485f3265c59f804f067e1a1a14bc267052d04ee35684df04b206cc09686990b1e0e04306405387be262c02582f9047e0ccc4c9821f09be24bc12c80530146145c1df846b027616f42f984bd02ca163a09dc60d067604ea17cc98b06260abc356823f047a0ccc1ef821f0eee0bc41d2813513221284268805285e3033c4b6860480a70f7c4c5804b0d5a222c34d83a503e605540968135080e000402942eb8e8a28ec3a4426990a609a431e42e183fe344216ec31908760c2a164c4fd0c1e1482160cb3f0b462cf2155c4fb032e0fdc27c412586aa0492152c6290be61a3a07fc0ff0b6909a64c58b2904d10a0607f82c881df03bc07a40c19312026c01c831b133202fc25c80c10aca1032134c0ff091908c63fd8608844b1fec21a41ff9982334c31e41f58d4a0d9a0f5c7e7080506be0aa878a821f305c33b8c148043008c010847281e303b4078884e821b0434087884e8033006400d8472833726644198314832f32dc2024081933218b404041919332250405c417783ea106a094c993034a0c84374411f823e263203ac993031a105c12d807505c20b3a07bc96901ed048e1e481ea823f262418d8039023e02fc4c541218e1637dc1d6411f932209a44c4898b02ee1be44728831131a07fc0d980991292048c094811f0242128c0cb833b033e13d43cc8585101a1cd440c87cb035d04a64c4817d04d2262c3f88ccb03fe05dc41888e5032215044c681231b960b1c615818f07c62c4c234819b165215dc24b8d1d0bc6351c65b8bff052218cc3e38bb10bca2e742a38271059216d465f840b0cd611ec6898d2906a634fc3858128835f182425f419192921be466f8ce10e561de427085750b9a177a094cdf70cd6) (q (ReplayFast.packedGroup 6 0x1d5c3ad876b0056351c68483f7131a2e743128361031e0e140cb810901ae0b9c0ff8d11065206d437e8d1d1a4901b64cc806d0c6e2642036c98d132226544cc8249131e20e412b891f08de01b44cb83d304a60c4c4a1875b0f1a02ec4c584a1015203cc08e837c86ff02044ca417d83ea05f2129c20f04a50a06205828110a500a6014898e84d32ca45f58b1102120bbc134437d931a263c1c2837b8c4a068a13ecccb04f908ee40c823a85b70b6c4cc436f85ee0cea1b6c5cd1292224447288310bbd0c9e4c78bb1064d0d9e65f8cd310a608044ca413192d224840988642867722042ac833b043f052c287821f019e089a1b1c5c7031e263219dc28d1b890c9e0c78544855b0e3c0d041e7880a0b9c688833a83b7266415684b2836b1c2c17b8d9703690216042899881db19fc0768326836b36740da81e705d610e40ab8dab03b50d864c6898f031e2e7423b8bb1099a211461585c686bb266449f8833123e1dac04b42ad9496117a129c2ad04a50d5600c80f103b90d4e335833883c708640f1434d8dfa1c3419c405f932e127c4c8862100bd0d0e289837f13210cee2d88d250e160bdc13bc6fd110215640a5826b026a143c6cb82768673141c1fc4329913a0642173cd1d03190746218848483432fac4d181d1034213fa0bcc0a502f106261278188823325b408c420b84160672155c6410f0a12ca14ec31306560c22098c9690c7e17cc34c40e1899a2fac23b8bf318120382088c23f07d216da087c5f5022103864208130800b2fac59480e117e630244c58b11021e1ea4264800501a2040c14e429597d62254194410f81c22fcc588898918121ea4264810f05cd09b615b819c846f0ccc18541859a22061206cc70b01b106162c082aa82632ca44c58b11131204c414a818483cb085c0b9416f83ca05ba086c4f5024500865f58b11131219ac010810d03be154c11b402197d619ac010801908e60344080826c82132fac58884cd108204244c44331999621cc3e3819704321ea408782a2865314d426542c183fe344214ac2c10c3d045658884cd17fe2fac420899119962624281810f0b8a213c33581098ad6042408a402f933200bc162429185220a52111cd97044502b66e180ac810b20cc042432797d61c7c2fc884107461fa218ccd9f03690c560ff88530fd203c408686c8861b040c160817e84ef370c21c827683cf06fc0f342f1996e09b2175c1a90ab210e46d542e7890a0a7210dc24904350b8637e86db05ca205428242db92d211b208acbeb0fd2187c08a42d99b8636746d780ac83b736bc1358dc503b502b60d480ac82fb0fdc0be427d8a4e09f20f1c54910a6024c2aa8d1102ae16040f1417d999634740be41f793321df44b3884305b505f665f819719a606340be80931a2215544298157003203c4135817f03ed078e135870b03c50b263f582039b96080a15ac8470b0d0aae69282f5054b1fac6e1850f0a921bf40498d9d037e36bc1f5429f8d06072a11ac23508ed0a6e6e5850e852b121c10f429183ba05fc396428d9b2e174a10fc13b043d080668e81970b621c2c17b8d1104010a2e3f482e1040d0a1638282c884fb1c1416c42019b2e34746d58d2503221c2c3f5855904ee08020f5c55903d509e628281ca84ef36ac4cb8dc31b8a36ec6de85d51b5e0e642c1401d803a265211dc6c5053508e61ef861683cf055c0f342358bd619f2113c13504d5088e68882068403052c100421f826a0a22103c18d1a4a024c0c88206805303842f58028840f155438585ca8243151c2d880930241080e0a58dc30403080414441e38fd6078a100c50f026907de1da80b6832736740c941f5996e13a20bec18d1a4a024c0be85550e16055c3f581e784d6078e6e181db8a1e02da0e5cd3b067106fe2578556836b12bc6da41a98d7a155a0c9c6bd1b6906466958d40831b34a42a5417d9a5235020b9c4930a65056e298853282af37d42ae40b79bea02da0a5cdf70ab904ee6fb851e826b37dc05b412380f60e2a08fc569033d046e217857a8223289408841198a32199a08bc1f7133103f6389831881e704d44c740db8c4207d2064c6270509030621f814a816718644c940a9847e087a04ac0eb078901d615681ca80db0f040f14065834a055a02ac71b064d014e036845a809317d4258402f849603ba00ec01d0092014c01789910c420964115868e805f00bc4c6801d0092014c14680550102036a02ac9910d4e096404c86210d5a20c404088e50df206cc22c84bf0c1a067c09680a911aa0c9c3fc898b12c60eec08f824f0e862074349405380920074029805513220264268871c80ab014c126808113260abc02a87751315014e029809b1315014e02a8993062e08fc4c6803900ea09f44c88049005e020400e898b00aa012c199851900ca1ab4418898d0c42252402984d110de1a6c327812d03e603cc3bd86f50b721a54272407580aa08fc4c68039003a02044c982af062e03241854065810226344c98317055e01544b6852d00ca093411182390662048c06085970146027c02486ad0b360a2c14a87150e36153c3d7820f0d42184c32d406580aa2634024801d0102264c4b6852d055e0c5c2cb80b3047e0324178405581fa019402a809b131501964c6802f003a00e447280490d5a20c404086470a321c5c06e811f02b60c3c14986cd05fa) (ReplayFast.packedGroup 6 0x4fc03585ed024201c423281c7010e07140e781a30fde00dc021816301a6009a003cbeb131e11a45d8823517e6265c05d83e917fe30240158c2b088a26542218991173a0c9c26484cd042e1b2c43983351a3a372c18982af031e093c20f8dab199607d403e83fb0aca365c0dc8071100e09f4293811d1a120adc16781970422001c2f985f50fea048402082991a8e048a003c2e70056107c1fd81c7017a265c6cb835700da30ac2218dcb087e10ec4ca84451b560e8423f88d511a232dc65f8cd3062a344469283290936001c65b81c7017a30ac4c482fd0a32119434d8087038a1aa404581a308e6058428586c305ea02bc153833b03420a7a003cd4703ce081c1c7800680fb2c442348beb042e263c5d882350d9600ac6158873066a07d46658bf3132e02ec1f48bff1812264468e84431b960c4c157818f049e107c4ca84451b5626245ce8327099209f4293811d1a12065c173807d0c72069c4268601041e0834066805904b606b40d881ab02e230543fa87e90b1e07fc35f8d111652349419481391a8e1c2c17b833b04ee0ce418682f080fb2fac4c78469176208d45f9899701760fa45ff8c09005630ac5ce83270992085c36588731b5611140c784431a3a0cd40fa827d1996149c08e8d09032e26446e58313055e093c20f89950706050c2f985f50fea04846a3807d0372201c15b80411b2e084414c8122828700ac05d841f055e0e0c4cb82bf08d22fac10b898f176208d43658c2b10e60cd40fa8bf307d22ffc6048327099209f46d58445031e110c68e8ccb0a4e0474684819705ce26440368dcb087e10ec1278995028611a45f58217131e2ec411a86cb005630ac439833503ea2fcc5ff8c09064e132413e8dab088a063c2218d1d1996149c08e8d09032e0b9c4c8806d1b9626544c4851911061a6c46f86a90d72142c2d88cb7197e334c18a8d111a4a0bd417b833b0396141408a8b288287351c0a180bb05ce265c5ff8991005630ac2218dcb055e11146d5817d037218040ce856d16520da40848dbb03fe088a0bec989132a20ec41e860d0d361ae4354806d1856372c22c8b2910d2042446f81ff0a1634442d88d250e161bf41b7414388fe23544688cb7197e334c18a8d1103ce0ca428580070e160cb415482f706761fa41a9413997d6263c2348bb1046a2fcc5ff8c0918560c9c26482170d9621cc684819719961fa40ff8d110652349419a81f504fa0b9c4c8806d1b96063c4ca8dab13121464441869b11be1ae428582f505ee0cec0e58505196e0452091c0d1072e0a2a03ec98f07d20c4c300819d041e15b4106805906e20ddc35b4041931e0fa418982af049e107c2358459033e0f8400084ab033a01c409f806b056e071c108807d0ae2010413180e7053904862fa85f313121464090846b033e0fc4000821304d904860dc84f50efe18d40ce8123019904766658bff132230ac6e5899513120f8c2f685471a8e2ca408481ff050a16c438582f704ee34946898cb7022904466e18290820b264c4c487ff0ece146409c814281e70ccc11f811101e6208205dc98d1322264c01589891a3a02ec4ca85ed1a8e1074070811d088a110c21f8dcb131e063c5d88cb71b2e264c1f18d0708d22e7423b849717d61b2c6158873066a2fcc26685c709f60fdc2a38093132a36ac4cb8cbf080a16c438582770fd634942ac8d11043e1bb40828dc2823b00ac4c9899101762654070898d131217b420e8d4708d22e7423b849717d61b2c6158873066a2fcc1f18d07132e263c127818f038206241f48dcb1b2e2ec426685c709f60fdc08e89cf014a12ac3008565104207e41888429084e2ffc0798120820b30ac5ce8b111b7636f41c78395020a158c59440f387be012c07985c0824334742a38dab132e332c0cb820102420ab40ff411d9a3a151c4cb81891b2e07046e5841d1a8e36ac1148333066e0cbc6658197040204840ff8dbb1b7a0e3c1ca8bff034103ce110829681c31dac41c891f12d21aaa05dc991132600ac4c484df0c421ab412c80bb088a038205dc9891326264402485ed1a8e1ab461584df07c611a45ce8477092e05cc4c68d070056265c4c7824f031e07040c48dcb132a24bc3538cb7079a2ec42668845100221cc27483f71b2e03cc4cb802b131a365c2348b9d08ee125c0b983cd031e1334422880110e613a41fb89950382372c1998ccb08ce02ea079c229014a028c255860110420c74233813901760d04665855108e903864ca81b3125e04b4415810680930964356862103fa037c07180488177347420285491b560d9c1aa812080db258c11d402b933225a44cc89950056264c48f876b09b62642015c99117fe00ac6e5837f132a26644c68b9d00da11a45f58217131e2ec411a86cb17e613340c78295017632dc0f282e30c6e0f6c68480f71072095c6cb88591b7a1d6c6a38dab02fa038205dc9950be617d430d899080db11a41bf8beb042e263c5d882350d9607945f98995133200ac5ce84cd131a063c14a82e3131620e46e583131b562624158823f066626445ff89430c6e1d6c2fd83db0bfe00243c682571a8e34240968777123a30ac36c80f70b8e2ca465b88d110b213ec0848cbf05de142c6cb8dbd07ee13dc0f1402b80da0dfc4c78469176208d45f5821718560cd4365887303ea2ca44c58ccb132a265c4cc899117fe)))) (q (q (ReplayFast.packedGroup 6 0x23604680c101de024c684855507c60452064c0e701ca03220b0c4f1028903fe588814b01fe20220abc6fd04d6044e0c9811281170f8c04541438b621c2c08e410b8286042c09d414b99960b020a1cd0713261bf421b813b99960b8208ec9951b2e10e409d411b8f8e175c04680c10236024c684855507c6047208dc80901760ca408d407b996e01ea09cc2f7027103be046880901760ca407740db9a8e227c44040838106068a064c0c91b7e036c13540bb9a3a02ea08dc093023504ee2aa82c88237155408d41398ab2080a077c0930e1603ba091c98f1762048a093c8810ab203641358135051a040208ac5b101b21c2c08a826a8247063c2b140ef8fd606a407780e7044d04762d8811b81b21c2c14481158fd6044e0738134821b11a411a898e8213263c1698126820707ec6cf83f48203371414d40ef9b8604ea073cdc3053503966ce850c81b7372c41f40d99b96052a069cdcb02ad03266e58510818317940c640bb8a2a0632057c3f7031902a628a8546812b17942a4408b8a2a152203ec845100101ee280852080df04244c5404180820d8a035c6e702350176155899880b308e44c7404987ba0302020c0290a5d001e003898a80570b8c0fa402790e60cd40fa4007800e2642004c3330c09001e0248009131a26540038989131e1ab44b48627128600ac02080bb058a092c122824d055e265c41c86710f0a1e0c09684b104c2126402881bd041208a40138165109a03940bc4049800e002401580410176265c4ca898f058a092c122884d083e250c1268313055e25a431b80e1131a093c02b8027095606e40388179056e08a40e3838901ca0354109821104ca09741a7825b00ba04b40ea849909d9002600389951072263c38b89670056265c4c48519097618dc4c686d90efa0124004881103821fdc2c486028093246c49989188083263c02080070056110c4ca898d047e0ccc05d8313132e08f420083ff07de11144c883e9049e250c07084ab033a128436a80710e2e204409084250e7621a2020c995008200ac2228989000e110c0898469131e2ec411a84970c8a30ac43981f51322012468483f700121ab4200834301760c4c4a186271996372c1ff83ef1b5620e449080c9131a19c46a38b9d031e0fa43c184cd108a04b423380f701b6041c130819711aa23442858cb7037a16f404a87ab197e05b4427864b19a6347432488530b6201ec688870b019a34946cb819d054a201c33f404197fe2644003802b0886265441c846917d6085c4c78ccb1b9610041ff8445017636ac4cb8989176208d43658bf3181201046a38313185618dc19a8873131a2e740fa824f031e0c9c264827d1a3a03840048d09032e0b9c02c824d0c0216240dc8807056e365c109821104ca09741318093069e096c66f8cb702d604b465f81af165203dc66986bf022a2354429850b0a0a34442d885090672036202cc46917d6085c4c78bb1046a1b2c0158041185621cc5ff8bf3181226240038991132a26345ce83270992265c05d83fd01c234240cb8d1d066a07d413e818f0c6e0c4c6a383ff07de01ac000820f041a033403d80590be617d4096860d074e094202cc02b000e0ffc1f78991132a110c07080591a1200244c48445173a18dc6158bff1b9636ac07b858f11aa23442388cb70d7e03441cb8cbf0a16365c134818480d72c442348beb042e263c5d882350d9600ac0208c2b10e60cd40fa8bff17e630244c48007088626444ca8445131a2e7419384c904fa02ec66589970802093c0708d09032e0b9c0048d1d07d2063c31b83131a8e372c1ff8dab09560674037880702f20adc07280d51b2e039c1088b3d01262ca412d8563080e07fc3fa81af1a2203dc35f83291a4a23544688cb70a161c2c37e81150fd607aa021c3ff07de18dc070810d0199010617e80070056110c38b8991132a20e44c783ff07de111405d89971312263412788110efa0c4c17983e90eee038400486370d5604843fb86d90ba2246c1184007800e2652013c6010589001e4c8898d004e262405d898f000e265c1f480ef0c421a3c268812d000203d2013c0bb00560abc4cb802b000e02ec20f8345131e2634013823d07d22132013c9890176265c003802f0bda14644b6802b083e0d1431c89910db22e744c6898f034a0c4c0e083e9024203d40668d1d165206ac60a8138800f26440158443132e26344c7802b049e02ec4ca841f000e18844c482af06260fa4013823d047e12842f681210d1d009e6158b1108d2263c5d88235092e26340c78b9d099a21144008873005611140038233132e02ec1f4846709f62ffc68e83131b96093c4ca841f13122ca41578dab199609f402180371a1204840cb8d4705ce010468881ff0b6a0404081830d0b621c2c17b8026808730ac5888469131e2ec411a8497131a063c5ce84cd108a2004439802b088a001c11984fb04fa332c6e58989165208ec31086ad1b561a3c06d86990d3e351c28b851308d611fc46a88d10a1632dc65f8cd30086188435681b309be060a021cd090502079a020c2e7132a0ca4692870b05ee09dc6988d3305ca1f7c33f8d97040d00de2fa86e2804f0e5c2aa814b04d604d42878dc31b2e1faa003c98d132e02ec4c783e9132200ac189843f08760abc127841f132a11144c48007047a0ccc11f80a9109a12ac250819d0eee) (q (ReplayFast.packedGroup 6 0x2660038009132a26444c9800b1a0e32dc4728ccb1a8e000c0ef8439162211a45f58217131226345ce847718561b2c43980270f8e347401b83e31652033c29e80991a0e34740048beb08d2085c5ce84770d96263c0018c2b004e264c1f1853d006e033c00386f91322332c4ca8cb710e61f1c4c5898d0016351c0ef84391b2e024c024881d0ef2213c10c85b10e1606a406c8289026a039c0c986fd1a4a20242eb8bff000902666d48607090a048c25b8115013101260c488210622093c0998049083a0fa4095801f0046096c003830101c612ac2b281f9084e0dac1b98379029a131c0e6826f04ce07a2061c61302e1002e4b4855e8007000c4c8899500161d6a03bc07700ae0334426400b81e6030c4c7800b000e00244c886af131a000c4c5899510622624472871702320a3c18783e906261fbc43381210346069402b40f3800625b401b40c39322001c4a4800312da265441888e50e2e0374149881106da1be4366814080fb1c1c061400b800626242f68992800700244c5800b1332263403e8003131e02546d4818f05622c442348beb042e2e7423b86cb185621cc19a82c5019e26440038d47132a10e44c4836d006e0b7c5d88cb71a1213342748d970e0e03fc26780ef09e2158c5944095855e0c4c12781b6800711a40048beb042e2e7423b86cb1316002c4cc807d185621cc16280cf131a351c4c88007132a10e4665898f004e0db401b818f00060a8c5d88cb71a1213343e38d970e0e03fc10c80950126175c40483290e1606a468e80d91a4a055a03ecb9d131a002c4cc8d471316264c683807d131e30ac07e844501e6010207ec037132501066d48b1108d200245f5821708ee1b2c43983351312264468e83e3000e26541b682df165232dc121804109d203f2079c189049e03ca01bc989132209644ca8007036600dc035407d93260f8c6838b1108d200245f58217173a11dc365800b1332351c4c58991000e265421c898919960db40d982df054630ac12c803710e6009c65b87c70432025403584451a3a16c4594870b096e0bdc2eb88091a4a1bf40df80d9051204d40738d97032501ae47289491062232c461871b08b201f403540ff9856030e29a84c880bf1afc35486a08017001c4c88941132a20c44b4863701fe262c02f8993062625a40038009132a20c44c889410c6e17dc410898f0d5e263420e843f08020ff400580c3063e0c4c00389951062153c10784ab0dfe15e2005cb1108d200245f58217173a11dc3658c2b10e6332c4b48995000e32dc3e38831132225044c5805f132618dc2fb898d0d5e0c4c410840100ae11cc013836d000634244c4898f031e2ec42668707066202546a38d9701260b7c68e85b116521c2c020812302c219ac19c800a81ff18c4087805d0c6e25a441880f70902218c1e7407d8b9e04f202fc991132a1dac48f8146805311a45f5821700521b2c4398d4700be158c405405f832e16c438582f71012349437e805f088a01f207ec19702c50266683814b1a4a064404c870b110204e206fc99912d220c449f805d11ca0a4c25f8457089e0e9c08b88610ce90286385811c8133341c08540819762043203ec1bf01b209ac6cb811280bf06fc06c8289026a039c6cb81928017141428480c68013265403e898f001226444c4896d0c42001c41884d101321c744c6805f0a3208fc189868f10de17d4096800b023e084c2a782a111ca03f203ec98f000e20c4004896d13121ab432388e50e2e204437c84e301ba002c14985e70d9a2644310846306da112c2bf886110ca028202fc009131217b44c94009801202044ca4009931a017c4c48009000e037c4c580a3055e033c114881d058a1174016898f005e02d202fc9891322262c00380df0012028c06188e50a2626546cb809908b232dc5ce886917fe03fa004c98d13122644445805f12d2033c4ad8995000e037c4c48991131600244c7800b058a0d2c40686c50d7e0f9c01781ba80bf32dc5888469132226244458bb1021a125c0b98c2b079a263c0c78b9d031601f443984e90d5a1a6c3fa85f503e62ca44c580071292123c06f8d47132a365c21c8831020e2ffc38087a9099e03fc158813b1a12017c11f82af062608f42f084a080bf36a407784f10b6a017c0e8413b806e262207fcc2b131e063c5888bb1021a11a424b8991031601f4439848f0e021ea4267800713121ab4083843902e60f342748b291316351c66580370bae342429580bb01fe024c194870b03520364135813501ce064c68e8d250dfa34c4699830d0fbe16d409d41078c5a00b408385f50d3104c62028162820f18b409840df931a037c4ca40e38026029434940df931226444c5898f02f6264c0a185170d5a17d434d895b01be038c2c689890d4e001c41886c503e617d431080df01c6041c26f88e50df201540b6822f0c0e06ec273833f0a6d05ee4c8898f1312050c28b86ad0bea1a6c4ad80df01c6163400586c50d7e264c12c800711ca1be438d80550b7e1d0c13d880d132a001c4a489890d4e24bc05f83e70ca5050e4c88143132905b61f4804b07be05ec37f82b901e5050e4c4899304b2001c04c84590285058e6cb81770191050e04c82c3033d047617b81268153332c0548cb70bad0456665880b00f503966d4811c8193024c0a140c7863226546cb843905d60322060c0c70281) (ReplayFast.packedGroup 6 0x40cd80b90645013e02680a3001e0004221821a809b001c0268999058e01344cc862d000e2624356804f019e043c34c404f801e264c189804d133218b40008249000e262c41082b305b501364c78001009a07044c6404d932a01344c9892f1312137c35680070df223940d9899112921a9c0dd806d0c0e170c02a834708122174305833e809b000400781f11315003e00381f7131a263c0078001000e262432381c1016901261998001088612441f480e308a9003e0008049009a110c4c78491131a0d641ad800f131501364ca89890d5a01344c984df125e04143538990809b01240008443000226344c78049040a0d6c1ac804d1315003e000824104fe16dc0ac800e809b0abc2194049931601244cc862d13121ab4003893f108607dc08789690f1a014411b40499332001c1638992808b00744c7404382ee1604049870b0aaa1fac06c80e7026a010614480cf04d500f6405803785622022004c0b700120402018c0e5132d00b612384a4805307740884023860e01f200cc3e30b01002e4cc8007108618b40ae40059b520012004cd970ba5001644089951b2e10e416c400391ca001a000c00300020bf4000823f0006001c000824d132a20c44b680051322252447288110df2012414980dd0496091407a86cd018100160018001000e2654418899312da02040224003800209344ca800701be001c4c88001047e00244ca836d131e332c6a38831087211a45f58217196e000c4c68b9d031e11dc61586cb10e6009c3e38d1d003214b40228bb10fea133403e85d7004600244ca8001047e263c003883111ca09344c582450496213425f898d003214b402287f505320014157841f0016015c6158b9d000627b412780430c02195c0d1809d056d008e6d48d97011a0a8c095825e8033002c68480051a3a00245f58469042e000411f8995000e263c4c58b9d08ee263461586cb004e21cc0c78003196e332c6a38439005e36a45d884cd1b2e01f408d8197003203c40bf81628017001468e8001047e332c0048995049a001c472898b196e20c425f898d18562c442348beb042e2e7423b86cb10e61f1c013800311aa264403680bf0df2351c4c483e3006e2ca4067802f1b520be425b81230152365c08a80c8800b263c4c58c2b173a000c6a389931a0e00dc067800b000e00244ca8001049a08fc4c788e513160914125884d132600dc0678991165234745f58b1108d2085c41884bf173a11dc4c68c2b0d96009c68383e30a7a063c00188d500da02fc37c836d1292332c21c8989049e0624300834501c611bc40e8bff0bce1cf43bc80050aea213c2ef8bb10ca200a40f6804e801701c40204003932a001c4188001047e239412684bf11aa264403680bf0df20db44a489890c6e00b44b4829308ae0e9c02f8141101a0f92000c007132200044cc8941132a20c44b486370bfe0174087806a8003000c000803d009a001c4ca88311312007c011898f131a096c095841f11ca1c5c08c828f00160c3c3fa816b02e200c40d6884d06260332026c98b0002000c01e8059009902064c88995000e262412c822a80b3001c4ca88311322262428c898f0096007c011898d04b604ac4b6841f11ca1c5c271811901ba0a3c0058293061e1fd418983e902de016409081bb025e216c32e863507e101364b68007132a20c44c889890a32007c011898f131a096c095841f11ca1c5c271811901ba0a3c00586d7061e1fd40b5816f0062191c189804d024204bc092865d037618d42ed4049932a001c41884e311aa25b438b88e50dae162406e89890a32264431b839d06be017c1d8804912360892024c96d132a001c4c484bb07c900f600080030046007c4c9898f131a04ac12d800b931a001c4ca88311312239438b856f051e0c3c37787f509a605bc01e816a800300040058c2b08d200245f5821713160b140678081066a1b2c4398003032a26441578237173a2ec4266807d09f626344c780951b52007c011825b025610fc19982dd014e0c4c1588d470aa6001c4ca8831087200dc28e81bb1a1204dc65b8893099e05345ff81cf1082153c3f4820f09e212844268d970af20ff4077400b9326002c06780368017263c0018c2b173a262c4c68993000e26544c8800b00020ccc6838d47009201c66d48d1d162211a40048beb042e11dc3658873066a26244c883e3000e2654005819503be23943038b29176232dc24284e904e204c2000c003131602641628c2b019e26345ce8001008700245f58b1108d2085c04086cb004e332c0038995196e06545d884cd00fa175c43987c7006e34240cb80bb1a3a351c2a9843917fe0c9c3f481450652349438582f71652140c1a681bf01b209ac09a80e71b2e064a000cccb000e00244ca8cb717d6262c04c82c5019e02040018195185623945ce8b11131226445d884cd00fa175c23482170d9621cc3e38027131a04ac00f8023131e096c21d843f1a8e154c0ef800b165234240cb80bb1a3a031c4c58099058a1004003802d13222504004898f131a0fa406782af0626107c001824f00e20ff4003802d019e000c011801f003626444ca80010ada0dd4369815500d61e140214071833a12ac0dc817900e222841c48087103a1c840968464818f181c2d081bb090a04dc4498123029a05145ff81cd03a60ca42ce87030e160ce424582f7018d))) (q (ReplayFast.packedGroup 6 0x33c1f98041026602241c34035833a15944c881d700e9004e0d281a705d900264ca8bff014e2ec44c7805900262fac4b68011000200d44c68b9d111e00e40c78d970d96165468e83e30bda0c6c589856700c232dc1938c2b132e36ac15d84cb0992093c27484cf0c02262c594842d0bc6026c1f4848309e201bc15c807d00f6022c01b80d10b6234942ce849b05ea002203ec56504150186000831b131a00e401a898f0e2e25b4026801111ca15bc020830f0dde068c45381b90d7500d60088001006a17b4030831b0912262a026c04d1319002603e800880a700442f880530bba0142026c98b000200e40f0831b005901064c78001131a0784020812b02aa0134166406181f2262a02ac079064a032a020c98d02560a0a014cd091a3a02ba008c0111319006e39380408023265400880290df6006c4c84029800207844c98079064a00e401480cb0136262a014c011132200044ca80530052264c19285f100a2015419e898a807f0f1c3f94029805204ac00081e1131e061c0b84011805200040f0898f002204ac0c38170802300044c9804500f20784008806700720c9420f803f00c2020c4c5403f855e264a014c98f02a2011400089950fea0784014812b009a021c04240298002053c0a880290be2264c19587f503c20c9401c809d011a084416880ab05fe09d4126803e811b00040f0814f02a202740148993065602344c84087932601e420f8129010d01fe4c9821100fe0bfa046c5f1000207844c98079064a0144237808d131500a64c9832b03c20c9400880910052262a04ec001132a264c195832500a600440488029131502464c98079083e0abc18b806080df341c68485ed089901664ca896d00b21d5c4c8406d90621bfa00bc0e901d6150c4cc40118022005c03640298d8200a2010c00b00410196224800080b7002c037405580b601944cc400d801a003a00dc5f100a90026004801b024d00de01b814a807b00f40a5400f801e0002024c049000d01062aa809101ce027402040a7931e00745f5839e808b011400540a380162fac23482168143001c21c8994813b02dc00d8134801b006c006409992862662021c01b008500c600d8030812b006c050409180360362017c01b005d021607b89988103006c07a40778bfa2662039c76b133101a61b2899880c70ba44cc405b9026266202bc8331331014e41c8998805724744cc400d9332110c4c68071001a078401c831b1316026c31d807302b200aa024c35d1329006e00d86371321006e03b8001008a006a014c19d00d2014a00dc98f00ee00044ca801b123e264c157857d0636204c4c68039009202042378149045a032c02d87b10422096c014812b050e030a014c07700020c6c4ca801b123e204c3d8899304220abc2be898d00720124040846f029208b4065805b08b6262a00dc01b12d2265441c89191286264200dc04900ee000418d82bd0ed6264c0408029083e01e410882cf131a00e4033822d0196016c00d824b025200cc4c5401b80ee00043b5899300f2006c15e831b083e0b3c0248903121600a44c680390102019c11680cb00b602c410883030802071c0318169010e024434b83cb0cc9012603b800103c2263200dc01b132626544c8876b00ad007e68e83e30ea5006e00d89950ed6015c4c8401b80ee000403c841f132a20e44b382af131602140308717131e263404a801b003e04ac026847f0bb21fd4024409580ee0004009841f00f226340a481e1055e262c0428061011b1ac401c80828077021c01d408580ee0c5c00040838d82066203bc98b00ed018603082ce80ef01dc221800f0136086c4c8899301c22652009c04500150036007800d0026027c10e40818f2614a203ec9931a0e0f8c13c4077931a01c64c7898b00e2078404d831b007201cc0f0815300ee04ac34040778da20dea038c995001e1d6c4c8400f8886003a02ac9991072015202bc91f1286015a002c005132d01b64c983210dc901963b1809d0595018e4c98423039202f41674061813a02ca02fc91b133101663be899880af18dc0af40559332250c0c0405180a22662013c6cb004d01464a18440803b0074005404f92d2262c19986371286013c000809b0fe20c2c3c381db1329013e4c581f1066609541ec8969009618dc4a1804f0c6e15cc0038995010a1b540308063131a169c0c383c302dd013e0f882550666026c36a81db13290026440855901a60024020404d931a07841e5877102cd0126003898f03c2265c369867907c100b604d8072805726340f08039078607bc260802d02d500a64c983170165003e000800f131e07044c6400f931e2654007802901c22642014c989001e264412c80071292002c4ca883113160f8c6d48001185610e4588846917d6085c0ad86f911ca06cc2f6836d086211446a381f11762121402a8d07021a1b2c439898d173a18940c78049099a00ac03e8b29032e048c0bb814b00321c2c17b85551a8e265406d8d1d1b2e3494014400f9316264c00782af0626000412481f1132226341f4898d0016264c20f807700020f0c312896d000e2654418851d026e0194090846508c2020a007c0011312028c28c821a8017003c4c9800b131e000402681c1131901364c4800f132a001c02685170a26264c37c8991129223940d98450801f2654003804f133224fc02680a3001e) (q (ReplayFast.packedGroup 5 0x4c028804913260c4c410801b004e007c42f8859007e005c011400f9622133400787a91652262c0058beb10821fa401e808f0042140a004c00900a501460048348809f002402c404980120122026c0090be10116004804f1331010e0048050800b002400240418012026200bc009002d00fe00482da807700240ed40378012017201ac009015900ce004810e806300242ff402f80121d6a015c00900ed009e0048096804b00240394023801201a200fc00900c50076004878c8037002437d401980120e6a00ac00900bd004e004805680230024015400f80162fac5d8810d17fe1652006cbb1021226345ce801c8013003c006800900221fc44c54011804601145f58c2b173a185410b8027002a341c006801107c60064067800f1316002418d8d1d0a7a263401c809b1652191443981e11a8e263c00e83e9032e365c00985b101261c2c018824f05720bb41eb82288033003400883e3131a2644004800f1316026c00d81b904b22c4c00c8da91b561be44c7824f0636180418287988033365c00a8d07004601145f58c2b173a185410b80270c8a21cc4c68b29003a065c0bb8bb1131e063c007898b0bc626545ff800d0012351c02680110246052c00c8043012a19fc012864c80370034008899503660f8c4c8812d00d626346d58b291856008c0228beb173a185410b864510e6009c00a8d071b2e2ec400e8307032e05dc00d8c2b004601145f58b9d0c2a085c3228873002a341c0cb899517fe00340048d47009a0044076814b0032007c04a402587460bc2011cb291762042200ec98f1762063c011401b801a00441f18d1d002a341c0228beb0012351c61580270d9614f44398093032e006a00ac01d132e009400a898e804b262c00e8997048a092c040800d05f60114426800f00f2107c0268317004a003c01781e1131900be00e8997048a092c04082af001e0c5c03c841f04220b5416b843f0156172417d802f001e00e44c6402f80aa09d407d803f13190096019898c803b003c03c841f001a0134157831711ca01144c5809b003a0934122824b109a265441884bf0ee20f2c4c6803304220b540558274803b26440068009055e003c4c5809b046e263c4728011002a228440e86f9056a1de43cc84590bce2654418861c802b0074007898d00ce00541f4898a802b003c157831b0382078401c8009004a005404f813f0386015406a898a804b0704008800f003a01e420f82af0636067403e8565041e0b5410a87cf006a0704008899503661db4096800f06360abc03c841f05aa002401c81e1004a00dc51e8065019e00bc4c54037801201344c5800f0636026c2c9803b08b6) (ReplayFast.packedGroup 4 0x268003132a26444c78001001226340a983c3007205ac00c804f008200ec4c58001003600e418d81e1013600b401285930612096c4c9843d0cda084403c84230b91000e4c8899504920022000c995000200bc4c84001931a0004005898f00922fac0518bb1021a000c61583350d9621cc5948991001a13ec6848017032e00a40038019003e0ca46a3870b05ee26240678b9d076e26540098051006e0eac01880c5003a2ffc0c789930626092465b807f01a20084665800f000a263c0c78001000630ac5d8800b1316033c1db89910032001c4ca801300a200dc4c483ab00620314124804913260c4c00e803300fe03445ff8d471a122e7465b80211996003c02180110b1e1afc36280150b160db45f580a31622043419a86cb10e62ca400684fb002e065c014801f06521c2c17b80a1070a035c16f8d1d04e6040c18c8d970069008600082491316263c02489930626000c0678007132a004c028899100320074472803300fe262401583b7006e0eac01880c50b1e012c022823702ea05940d180a500da16840ec8046803f01246848cb702c1005e4c7898d031e2e746158bb116522ffc02d40038002262c4c7804913260c4c124898d078601c41f488210656000c1a883b280072634000824900e2000c4c58007132a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000809000080050004000000000000010084020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000809000080050004000000000000010084020000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000809000080050004000000000000010084020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 86, 91, 100, 158, 172, 174, 187, 204, 207, 215, 235] 0x80000809000080050004000000000000010084020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
