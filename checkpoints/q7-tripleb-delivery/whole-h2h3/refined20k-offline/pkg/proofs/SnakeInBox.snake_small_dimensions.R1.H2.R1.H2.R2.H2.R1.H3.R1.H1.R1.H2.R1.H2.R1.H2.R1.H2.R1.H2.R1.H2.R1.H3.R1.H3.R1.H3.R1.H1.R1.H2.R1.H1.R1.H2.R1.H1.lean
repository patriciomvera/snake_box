import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1025fd3f8)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe6dc638a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdcdb224a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c470881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbfd782ee)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x128649276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd5da4346)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x108e0a264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xeddd4254)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb6d66234)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1398c2)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x11018f) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x12789e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfcdf225c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0xc758723e)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13065927a)) (leaf 0x1ea39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239464869)) (.fork (leaf 0x12622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd259d338)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x105603262)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe9dcc252)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb2d5e2ba)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x138840)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10e18d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12e82c)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12c651278)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x10ae0e41a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x124e42274)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba354668c5)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xcad8e240)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x101147) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xe7dc838e)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x7)) (.fork (leaf 0x1762744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf7de825a)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x11e80c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11e23445883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd7da8248)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744c821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x109e0c416)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x111197) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12b826)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x122e3e272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x17e2ec4f89b)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x114621440)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfe5f525e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x120810)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13e8cc)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd45a1246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12a824)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb4d62234)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11ee36270)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1111a7) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfb5ef3dc)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d84a)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744688b) (leaf 0x142854))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xdbdb024a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xde19c27847)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12266)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x126645274)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe5dc4250)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1a233c668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x130830)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x134e6227c)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x102dfe3fa)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c738c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1378be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12d8aa)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12964b276)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124818)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f821) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b414)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xee5d53a8)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xb7d68236)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x11518f) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2043e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc7d8830e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13165b27a)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212422809) (leaf 0x123816)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea19422825) (leaf 0x105e04406)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xeadce252)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11a804)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x11de34270)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xfadee25c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d653278)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12589a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x20230440841)) (.fork (leaf 0x1c629451883) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1338b6)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x125643484)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214427811) (leaf 0x128820)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de39c678c7)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1368bc)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13466127c)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd219422825) (leaf 0x103e003fe)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14685c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1298a2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11be3026e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2023e440879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13c8c8)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13623c45883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e891) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x112a23)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf05d9256)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb9d6c236)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc024e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3945a8a5)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e22442)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfedf63ea)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0xc9d8c240)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d638c6586b)) (.fork (leaf 0x13224444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd55a3246)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x132834)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xecdd2254)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb5d64234)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe0dba372)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11d88a)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13b846)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe65c5388)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x117e2826c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x101dfc260)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13f84e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x102dfe260)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe75c7250)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac728e3)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdcdb2362)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x20238460881)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15226444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x14227c48821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10960b264)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xee5d5254)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x11b806)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12163b272)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218f) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe25bd24e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x113e2026a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x13a26c4681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfcdf23e2)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xc758730c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x130e5a27a)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239454869)) (.fork (leaf 0x14622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd2d9e33a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda19422825) (leaf 0x105e04262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb355f2bc)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1388c0)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x10f18d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x5702e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12e8ac)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12ce52278)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12581a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x133836)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf1ddc256)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x125643274)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be35c678c7)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xcb58f240)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x133e604be)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 7 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x107147) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x420740c815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x103e00260)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x101153) (leaf 0x129822)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12689c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b452825) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x87)) (.fork (leaf 0x17627c4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf85e925a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11e88c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13c848)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13623445883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9248)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844e891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10a60d264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12363f272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe35bf37c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114e2226a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfedf625e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x120890)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x132e5e27c)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd4da2246)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x107607262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12a8a4)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb5563234)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17a2d44e895)) (.fork (leaf 0x15229c52889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x111e1c268)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6604c)) (.fork (leaf 0x10f19b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf025c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f88e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d8ca)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdbdb035e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10ce12422)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023fc7c881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x126e46274)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe65c5250)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac668cb)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11762744c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15222414809)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1308b0)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1035ff260)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe7dc8250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc738e3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11a62d26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b3364)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x85)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf75e725a)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x129e4c276)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1922a444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x124898)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e899) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x109e0c264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeedd63aa)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb8569236)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11462126a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc8589310)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13e84c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x106605262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeb5cf252)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb4561234)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x11e635270)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe05b924c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3345688d)) (.fork (leaf 0x1101a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11161b268)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10815f) (leaf 0xfb5ef25c)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12de54278)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdb5af24a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19426845)) (.fork (leaf 0x1c629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10c611266)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12c828)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbd5732e4)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x125e44274)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1288a0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x116e2626c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12222408809)) (.fork (leaf 0x14227c4d81f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x121812)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1346614c0)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c336)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe95cb252)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb255d2b8)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11c63126e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x143856))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf95eb25a)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12be50278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622b41882d)) (.fork (leaf 0x14227448821) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x10ae0e264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf0dda256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe3dc037e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11562326a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11620c05803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xca58d240)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13365f4bc)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd5da4246)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f891) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1328b4)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xed5d3254)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb6565234)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x139842)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12781e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13583a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6b056)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfc5f13e0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2744888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdc5b1360)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023e470881)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x1be344678cb))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xbf57723a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13b8c6)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe6dc6250)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11862926c)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4781f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1025fd260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x13666527e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35601688d106d603540158027003e006c46c836906c90dae06a8027003e006c1b5837286fb196c3af40d5919e0354013801f0036234c0c1892702f90dde4698183124e05f21baccdd06aa337a1b9c8d3073a05f21b8c6c30d9a1ad21b7c6b312f21ac21b6cd3503c634da1b5c02b005a23641b4c8d1119a184425f86290bf90d9e41e867b10450d86398836086cb19ec41e817d10aa208a1b1c8df0f4a1d7a1b0c72f0351060e0c188d282a305440b081ac86bb1bcc37a88ec82ab05540d4435b91222264476435991be1d7c4c0875886af2d240e08b4a868304ac1ce8184867b1b944bc86e28677180446c42c38586237219cc67b1045020e04188d6866f2344308832e866b0f5c47043338cee0cc632486b2865f2344221883d0afd0cae24888dc863b234c095839d02f10c6e095833e8633238418bc87d10d10c4e2c58591057d0c460cf88d685ff1d044bf874282fb05f446942fd8bca0bce37b86f103590b7634888510dc50b6e27688cc85b30bc416bc3f107a50b561fa88d6857f1d9c15f42cd857a0aac164c283050a069a161c1910e8e0afe3b581ac857313bc46642a791ae0fc4150c081035d0a4e07280e703550a46447887d07b509be38b871b0351064646e874303221d1a134c26904de06aa146cd571acd08e611c8baa851708e45d4428984722e9a13ec239174907ae0f58ac284f307ac560427783d62afa139c1eb157909c60f58aba8417082c55a426d84162aca135c20b1561099e1058aae84c3082c556420f841e2a5a12fc20f152909761078a9284b7083c5484257841e2a3a12ac00b150d094610f8a2e849f087c516424d843e28aa125c21f145109261068a0c8427084c4fe4247842627ea10ac21513dd08a610a89ec83f3277c11481f913a1091611489cc8483232c22f42079192081a11fc1bb090e1c8c23f423b81b6233a11ccb9f00022e82111ca990a962a6a0bcc17911a5085e3eb87d90351084625188de841f2a2c0de8a8c84172aa4555812d825a234a0f6ca9912462a6a0f5cab703b22ae20f4c4c911b1033e53b8a751492247452540c394be030c530400b801629c452f8a6103ce002c10c821f14e2033c50f8a2f1482002c10f820d14e2033c5398a5714b229245258a3d145a08e450e41e79466246c51a40cf94c2297c50a8911142d002e11d80cf043e28c410c8a23042e284c1098a0303d607a40f6820b041e079c0058d651ac6264a005c00b1341079e0f389ae841f083c4dc420b8416271a0f6c1ed13ad07a60f489e683d708444fa40cf843e08641068213042a29145238a33146a28bc50f8a21142a285c50789fd13de033c0fc81eb139e27444e589bf01de26f2067c9df13b2276c06782228477087c10c820d14b629745248a4b046e29045178a2104732834502890d140d08de5258a491466245c51a4229845226ec0dc89bc845307ac4df422389fa233a10fca2503a2289a10cc20d042e2842106c219043e08340fc81eb13c2278c4ed89cf13a2272c4df80cd1379087e10a89f08433084c4ff4217842e085410889f2842f084c500421593d2000c4f5421393ee06ec4fc421183d208344f241e983da07a44ea41ed841607b44e2420b841e082c4db420f841e08446b18d6113210846005899e841f079c4d6420d83d207e44e941e983da07a44e141ed841607b44da420b841608346b08d5f131d0836005899c8417079c4d541f983d207ac4e041e983da07a44d941ed83da07e46af8d5d131907e6005899a83db079c4d441eb83d226c40f581ed1ab635644c441ed8016265a0f5c1e7134907a60f481eb1aba356c4c541eb801626620f4c9a703cf23244d1400b918a2652004c00912a2002a0f2c009129e002a0f1c009129a002a0f0c0091296002a0efc009128a002a003c009126a002a002c00511fa001a0ecc00511f6001a0e8c00511f2001a001c00511ee001a000c00111ea000a0dec00111e6000a0ddc00111e2000a0dcc00111de000a0d6c8cb118e23a20d5c8c9118a239a0d4c8c7119623920d3c8c51192238a0d2c8b70015066642c800a832319bc003417f8cda001a0bac643000505c631d800282c715a400341618aca001a0afc563000d055e2b0800682ab14d400141538972001a0a8c4b7000d05362598006829712ac003413988fa000a09bc479000d04d623b8006826711d4003413188e6001a097c471000d047e2378006823b11b4003411b88d6001a08ac469000d04462338006821b10b400140ef8856000a066c4290005032e0038427000903260038425000902d60038423000902be0038421000902ae003841f0009024e003841d00090246001841b0001023e00184190001023600184170001022e00184150001022600184130001021e001841100010216206800880ef0fec004407585b20022039c211000901c6106800480df079c000406b83be0022034c1390009019e097800480cb0434000406381260012030c0910009017e047800480bb022c002405b8112001202cc087000901160428004808701bc000404180d6001201dc069000900be0338004804f018c002402580c20012011c05f0009008602d8004803f008c000401d8042000200dc01f00010066002801b000d005e0028019000d00560028017000d004e0028015000d00460028013000d003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x2e5a123c24704ee0274550826a848f2b145654245848a09cc133825b153d09165628ac88453092c20a841b048e08a4122842089031ec446f410f837a051c092810e88ff06ec240847e895320f419c44a7837a0b94089810e80f306ec04b808100f1109621288d887eb06e41fa44a58f4a1ec43d783bd0561009646684c30049128e44d88a10636235a1e9c40510450c4644d88e111520c441e942d985b2238211fc4d3047d128646684eb12ba0ae21edc8d50b5a257c2d5413b83b20d4c0908187022e04ea1ebc8e107b6250c1eb40db81b6037a24fc5fd11b102560e8809489370f6c470449987a623821eec3dd11c112562d488d48923161c4684409800219120f1c1e3115d0016002867483cb079420440bb8176233223ec4e9119911ee27388cc88f317fc46c44778bf6236223ac1d1097511ce3a488dc88e31d7c46f446f8eb2237a236c74511b907be00081ee88d71d1c46e4469837a043a1d6c1bb00f102fe05f88cc816f02dc46640b98172233205ec0bd119900a60dc802883c307841d6417b82f6234a0b7c16f11a105a60b488d080db000c036416582ca23420b5c16b11a105b60b688d0825b04b4465855488cf06f429c41b38366235a0dac1b511ad06c60d888d6836f06dc46b44658b0a2342230c57f11a1117e0f288b488bb1d7446f44578eae237a22ac86b11c1114e43788e08013002445c44518c022362227c5a511a9112643688e0886b21a447040d981b2233a06bc0d7119d0f561ea88e0881f06ec23f425d8c062362126c5fd11b108562fc88d883cf0024207403f807e1124468409d84ba027453f8a8114ee29d406781e7013a29fc0678a7514ee2a0428c8a6114ca293c10a8a3303d228d20f3c8cd01da297c5328a4f042a28cc0518a34813b10d41268a6114be079c1268a5f089e10d404e821514a228dc12584150836091c1148421048a272448189ca889f093452f8435119a292c527809d0429079e5248a4f03ce085204eca33013a28d2226c5fb11b1059e0b388d0814b029c05281a68897234c0a3812502f10d0646781d5009e035a175c2eb034d010602080230681037606e88ce888b209c4bd881e884310844ee424d849a29a21d7c3af1a5510de1d78d28886b0934535441b8836282220ac415143110ce632876d18cd10c600281aa885f2e140ee8b82885b2d6459e8b348857304437c8c1288530aa448a82b2884f238440d8868884b13442fc44238c1217ea206c12b068d0b5e16483de84ab235c0db81af068e016c1dd405780ae1174467424f906e0fea124c48d0f3208de179840d035906060c088d2843f1da43b288ec84331c6438e820f85ae2382106c8cd017e240405d420b873e05041bf41dd91b2082c0ee88d2841718a446741ed823e04d435841eb837210ba061c8d50b5a25b42d440c18a861692054c7230e3e06a2005c1ed084607ac1058213154e083c12782490016083410c821f150e29d45448a33046e030451a8a3314ee29d45028a070152137446640c1941a28840618a35146629dc53a8a15142e030427988ce818728bc50e8a2d1486295c0618a6c8493092451e8255019e294a127c255019e093c52b8a6f00162a22211cac5159d07b65718ae108462b440f68ad28847084c551826d04f2097e5628acc8427097c211824d14de084c1278a5888472a141268a6914be29845418a77123e29d2126c21314aa294c11b821583f228e2109c1f9049228fa0fcc24d084610941098215084207e2212c41b1415108e20a8a1a8843108446789d908ba276a210c9d900ae276a003cb91000e2e4a20fcbcb000a2f32168cbd90cfe2f6a0bac175119e32641688c9a82eb32640ba8c9a87cb33ec41f8cfc875f0ebc69383e51a490ebe1d788e0883b351c0f28d4884a3353c0048d50849f09245218251082a086450f4249849e107420d8248883b105450e441b940a23541958a068833237c5de8669177d06be0d788d6882f15242d24415942a020c50b44138a5e14a40d64411886e13a2206c64f0d75102e3ca878f11d9100e1f2885f07b90ffe000822103ea07ba1fdc82712fa20821fbc5ab11a90fd625e8437085d0fce33d883510490fae14085e706b90f9e3a088dc850317ac2f782f284f70a0413d81aa87b30f6447043cf91c2226c3e8886687931f243e581a8878f160446843c58a2e06b21e1c60b0c12183c46688d1007a02e21e0c129035d0efe344868f03510ef604d88ce80af015c46943bb86a20d4c0d543b98e8623721d9c8350d0220821d8c353022e0c8a016c349124e0d0a015cb49038e2d2a012c48509d1007e2ca859111d900762c9859911d9006e015802d0036234446688d90c2212fc2fd401b804a006c00e88d3003e0e0446b43af9a4a349c43f88dc875718442fd43a990062014476439b8eb6237a1cbc7d50fa606a21cacaff1625037e06f88ce8717234c0c1892702f90e1668781e11a210e0e66e8cdf100e20240d64381919e03860ea80e086ef03844674211835a193c3a540db919e243c06d4083810608444674373986a312a1b2cca503be329a06acd3106e5007e01688d10056233400e801b003e009c01280d506ca234c46888cd119e036c0ee88d90c220cea1b6c36d1a750dce1b68d3882eb1ed446f415582ea05521b5c8d10c220da6468858102be15fa1b2c37711b2184425f86290c09)) (q (ReplayFast.packedGroup 6 0x88411381a68b8729dc28c8a748b83184c23045bf8452088c57384068b7b1e943c045bb825606022c9caf9031e164c46845b9851a335c2cd84f3096212ac2dbc36d095e03542da45b38cee19f40d444b78cf62092005c223096e16dc57285950b66002a2dbc247001516560c78ad08ac732c417c8cb284472a6454d8563044623522b1c11911a10a362b188d2845308a42ca88cd088e0a322bdc57b11b916d66a282508b67084c04e45538aa623722d8c813102206b21d2c3a5073a208a09cca7701da29d2077c13901de06a2018c031005116b629f8460808f237432b848f0771006e00d8047005116ae1ce837e8b531ad40bf86b282c3113c0b084948aaf235430985568b4f08140f745a38f3a23722d0c035005104c609a813108f5167e243844e820f0bcc083407d87e20f7a03dc07d00f5166e1ba8ce48b333344671424595f2065c57d41f995ce1072067c1f9019e0912187c30f068d1656146803f0451163e57c858f15f5063e57c818f15f5042e46881ab0a3600dc085459187f20fc4224455d868624e41a34137888204dc2ae427991a215142c7846483f7237432b88c503f5097e12f82788b17039c46745878fae161a2c4c83d1041161e3248408869b0e9446941bf83620d1c1a783bb069a06fc4754585846208b40d3409580fe02522c1c6e712e61ba22c0c04902f515fe666837509d6335467285608afb32342878c8e8af72eb432b8bae8abf0d3c2af45798caa1fb2083c1ad046e193c4ab86b8820329dc53a8101020e06aa2b9c3c907e515c662e8c7280f701ec1d6456f98e632122b6c1bb034d15ae029852c8ad30bcc0d6865b0dd904be230812f08c9159e66a8ce488530b2c21445658cce214437645639a0a0e946834561895a12ac1b684af04be035413c455f869a23aa2aec441107a156e35a89710d6d1566243840e8aaf15142274399869a0e641a344838906103a2aac4410d6a04de09b83c68423237416182bf091a08422a9c2bf035a193c23945518712082a2a6c8dd0caa22341dc4547919a1e5c22188cd091e184c23e4541911e23720a6c44f029a0fda29ec09f0142069a29cc65711b906d6030805f017905be0d98925036905a60cf819d0a19042e4688169124205ba084c10b021223aa29bc43903d5050e0a181a685cb10ec0f542e385ca0b8c0d342f98fb60be44704535835a0bcc32e86ec8a671f0c3e281a882a72374246849502a611aa298c7ff100206b2297c1410756234223cc1dd08f10bae41b882a85d30ba417541cf839e075c475452d8062028409f80288a57067c0ce81a68a53077410a4125824a11a2290c2f705ea069a28fc1651256059a28dc187031606aa289c83d07f500ce019814900511446265840e8a1f1e6446e450d846608d40d3450b8f9a1f3c0d445098cc21022168cce105a1141665f8cd28a0732fc667427d996a324413e450198d631f227fcc3f18b513f661f8c5489ef305c61644f597da3002125cbed180d08e61258238896b2d3c5b1442f96462ce2211cb23167d101e2038b1284af095c578442195ae2bc220fc25715d5107656b8aea883710642178b50883310642108b3a8833106420f8b248833101c20e8b14880f09c420d8b0084e3095c1388aec84af098412b8ad887cb23640a0842311a10ebe456855883fb101c0fe41f983f212d2122c1f914ca091420c8a7c84c307e413083e514cd0e161c283ae89630e1425844ad895a12c2279ccdb19d513be66c8cea89db336c67444eb99b233a2274ccbb1995139e65d8cc889cb322414544e398c631e2270cc6118f1137e6318c7689bb318463b44db986a313226ccc0d184513366078c228993303c61244c184ee2fe2003cb6f000d12f65b8800689772d1c5ae44b996362cba005c00b161912de0058b0a896b299413041f9896a07e451d44b5946e2942128cd3f04a109e669e825084db34fc6a1425f9a7a350a04ec09d15e9091e04e8af2801702740058af68427091c56d409d896a097c13c826d013a084c55244b5848e2b7a259c24715b909466a0825086db34cc1b643af9a460eba258cd21075d10de68f8436895f347421b438599f20e12256ccf70709105667a8414895733cc20a42d199e20b421b2ccef05a10a2e64b828a85133254144417599260d940ba8c9e86cb0d946554277977609da139cbb904e509ae5db826a84732ecc11c40079702001a133cb7f04cd096e5be825a84972de4125442f966e1086590841f9622107657e841b95d209c612b8ad484c329ec12242578832106c1388261153a29e412b441b958a2b1a20cca6307cb28dc5264229939608a2146c9c9045109461468251083a3532128c2511aa90a3614683e5083a352a1f2c2511aa50e161c28d0d07ca340a1c2c3851a2d105620a8d0b07ca340220ac3851a290b461688d0907ca33fa168c3851a250a2e145817519450a2e1b28cae85130a240ba8ca085130d94656427d84fa05d464e427d86ca32a213bc27704fa10645e4427d883e2f5a13bc2d117c909ce139827708322f1a13bc41f17a909ce1688be284d709ac1398419178909ce20f8bd284d70b445f04239847209ac20c8bc284d7107c5e8423985a22f7a003c239000e10bc5c74007800e2e72133c28b04ce10bc5c64267800e2e6a12dc28904b610bc5c5425b800e2e62125c27d049610bc5c4424b800e) (ReplayFast.packedGroup 6 0xf5647083dd12620f52343c8a908ad19de25f80eb09e119d646782cb055119ce0b082c28ce30aac48c82b281b301fc06c4469822611a231bc49507b6150431b4035806a029a337c119089d19b63c484c70b7916de33284b10b6d101e5878647083e0e542ca84068cd720d43e388208cd301a40d545018a022ff2332cd2d081234ba331c8dd184e237c38e8c28885b2d0c21642b985b6255415c41ed838a235a09ac1ed026a25ec35c4151889e054424a4125822604922e7c8dd0c9e0f9a24ccb351682173a1ecc8e107b212620a2c5fd19a9050e0a28142896b12d411c465f9692070c5a5465b856224fc15746598596026c15646578596026c15846538c8e233c530813904e10cfe1df858284c3191c130833e8c8f28cc0518a348c772ca459e863a8c5f14e460443e791ba1e5c24783e68b871a0434281a887b3251c1ec426184c2033c2e18a608577051c0a482c8856f0adc15d427b982209ec609461b84b62d4c5b3426791ba123c323425b8c5e096a003c62f09762d0c0038b5709822dac26c826706e614e426e8c0909ca307c2758c330c36158211cc62f047119463178266897b18bc25e464b8c5e001a323c8dd10fa0ee2017c8d5091e00ba053c0a7009e00a21a5c12b06951916470887d0e32115218bc8e10e420c5a321c4bf0c161812320c7cb09cd18fe3e5824e8c7b0bcc11b84410ab517362e688d48b2f2be42cb8afa8c772d5458e842e8bbf21e42ef46398922255c2324637863e046608c88d48c6b02bc06485528c67017c0d541c7838e06da245c8dd09160b0a2fdc12b0bf5176e1a688510635124e03f85da88ff124c23f463187460c6a317cb75039a2dca04ec09d15ce2bba29bc4c50a6d148e46a887d091e0464305844e8a3b147429181ac8aff12fc46744cb840207ba242c8d10c1215fa18dc3f10635063626584cf035106260c6818911d5103e242840e88af237c22b897f08dd00be46a887d0c261882010c021005e05ea30dcc4719ca317466a8c730c3a17f230bcad3084223445818b05031e2b9420e45d998de31c42198c5109f916b633488de8af7199c46f42bb857623aa25dc4bb16822cd2274c4cb099e085a145c0a308ed06fe22d858282cf06fc46b4031806223440dc8029035200fc2d64027864605b40b38027077509ae14584e884b7096c1354247848e2c1a04ec09d161113a62ec84e884ef1764663427384e615ec13b8bfa8b8309cc5fb453984e62fd2144cc87051110261fc88d6839b102446a861b039a2332204c8d10c2e235204ac08d0b81024604887d7077e14e42044019803202520a9c15311a9188e3cb86228bbb182c2ee43c587e20f122e3c1470b8d161e34085868a230e1c41f83fa8457121c2884033845600ca206c3f108191856027861488d711ac46e41838306234a316c53f08cd164e2c98afa884312cc210462b919e01fc06e45a9907a16a2314c87d0891188e24786228c4b10fc35c46238caa22343a646218a7e113a30ecc8505110c6647087d90631139e2a1846688bf222c22f42ed85da0bbc0d341e985960ad2051c0a303d2233206fc8cf01ba241c06f44e589ca139a30ac099027e00c22edc8cf01ba24241bb42eb8f7e2144175451998de05d62ed8c8102e903c60788519119d05be0b788d68adf31742b782888a0330444a08c1284fb140413e44d589aa134c1cb460f8faa207a16ec66705b9180e46c821512ce11422a0c54111a918061a981230ab9172e2e588cc8b8309bc2ac40ff8abe03fc08283ba8ac72cf45a9435791a2110c2e0433f919a292c2b1402b80560d5c475409585260252039c33f00e60d1a2a5cb490b9a2d2a08cc1190a9623422ffcc7319ca321466a82890bfb1764662448b891606b22fdc39d067d17e61ce83468bef135426981a88beb035c48980d88be7020c22b45ef91b213542f3c5e711b1012e02580da8bdb182c247847c8bd7000c0d545e78c1211da2f2c87d10e1162e33284088367235c0db890f0365135e26b858b0b95178e41e882a8bc307540bc45df8f82226c438458b898e13442c588cc8bbb2334304860f11a200dc05c45b58476016406b4515983610aa1e2c8e107f2237c395844881d714541e240e981d203ac475457f91a2152441b84608afb333427584ad06da335467284ab095e03542da4563819e098409c8a5e85cb133c22d82e4808f237443e804684472364263844c8427088c57388d311a22b4c0c7821315de2c0a146c28d0afd1586146856089cb15f4272427d8ac615f413e42d1851a0b421b2c28d06c905d62be81748967088c25942398af608e2135c57b04d509ce2bd8272898315ec26042478446091a12bc223042508a6114822304ad0276111809c8833088c1148418883f08a4111841e883708a4111841b16c5101e1118229080d09c6111822904e10986111822904c1033e1118229019d12e600584b8895b0a342564385851a0e12258c28d09611056146841489570a3425544e98ac613a2273c56309cd0a262be8288851715f4645828a8bb7158c65b45d98ac632e22ebc4c3098a06a22eac65711b9174e26184c5042d04a609484688ba304ac0db45c991ba06a42e486490771173e2168b1d164d17362f885ed0359172e05e88ff017511ae236897108d5172639287270351171e1ce812702f1060e0bd892d03050cae19588d48b8b))) (q (q (ReplayFast.packedGroup 6 0x90e5a98634827704ec0d5423d847a090c15547298a721ca23a0c8350cf6209221cc8cd098a10e207bc0f70355194e4668a4b0ca51cfe4bf83e68d67307c26d428d98b20a3227ac6550d6511765fe842b09e909b615e867084cf1e5c133425184da09421cdc45d12e60e6a383c4d10e0d1c0638088d48e7b150443e83d48e7700cc16640f981f229da39cc88d0d7d094e01e82528a6b0bcc29a46bf891a1afa0f4c09b03d11cd62e08c0880f3067c03c4701891e182c0b041eb83d61c02399c163057d088e46c860b04450a366398c6f0c3a0a3221cc8cd0f2e10e42f646af91aa182c35747318a5a0b32397c7c90a111cb6067841c8e533024393cc1f0c991c9662784fc8e470b241074701869a19ec36e453b813614ec15540b7807a0af405b410994ee042453a4289851209aa146c17505191a465f386908b0f19842c341bf8cf60d3422287d70fb2085c4698701037d1c8662f8c728d53160c088855a8d23092c21586da86530ca4191468d91ae00d40d382a7833e0a9a32ec1ed0cba235a33ec95f08e519b60e4855e89e71dac23842a791ae0754153448b81821ae2049c0b50126122a25ec27719aa0dd467284f30d5111d60d682bf08e9119e3ea846684e712f4139464b8c9609ca260c4bd09810db632584c084db0db413644db8cda136a328c66d189119363368c46848f091c348409d813a1a4231acb6d0ca11286582868c83230644250417f82fe23722a6c0a30c9910f621e88cc8a131c5c2844447888e233226bc0cb0c69025604380948123131c26b88cc8033023c0484017802e006217ec2df02820e242d542ef85de0bf20e5c3fd03950ae62a688dc826b0ae4466411f823e04d2172c67d05c9171e2e388d28b0f1c942c342078b5a081a381c03701ce062c024806c84731c0c11c4705872e1c1238fc3dd093916f63c285bc8827170c411404b919e039c02541ff919a11ec31a841283df07fc0f74713839a11da388c1b7006b089c01a40c181822352386c19d033e171220dc13f027a069a078c41b047100d609f803481b3233c07880d88e171a2c40f41b7850a1c2a02dc1af00b606da385c2c905da0bf231dcb350c751c266278c588bdb17b4466466f8cce19ba383c7a90d911c162e1858b035118663cb88390c31188e15f8622872b0e542114703963a106a30cc61908bd1c0633d818d0d3e0e920b6c8d106060c240b5c16d11fe05aa109c2130d19185e30b868c8d2b11444b484768afb0774228451d91c2085c35b43918bfa1a52193c2f905c21ada129c2bd04a5054e0c8816102a50c8626e8c5d0af9097e1b6825e858329dc53a851d0201079619389210641072e1c883e30582072c0f246ff85de0bb42c2852c824b04f409246fd807a0e4c15e85c504a51ae630585d708ed03ee32786f10d7103e653a80f901f51bee1cb84448d5b2d245a581c383861ab217ec13d05f91bd60ea80d68bd7070c2f546ef96922d2c2a581c5038610c236cc27719a9090602b82408d631ac423e441991a62b9c0c784188d272b4c46888d315ce063c36c45158d261452373cc050db51b9605182148207040c07f457d98e6139430e85fd0af91b865b586508dbf2c0c34646dd9046260c40f46db98361a4a28ec1d90a39096e5a9825a8db310741ca45698f2e15a212dcc0516ce096c5f8427b8d2609ec60d46d789c631cc272861d0acd17fe60f84dd0cda139462384eb18ba17fa36ac39516511b4e1ca842e886f20fc411425f84be0d9406ac43701a917fe2ff85608d9b17f468d86cc8da3310c6608c590a311b3e5b3825a8d9b335467286a9895616da07dc0fb11d5159e27585fd0ace15822b4c2f30d510fce3df885107e5153e15f8569035a0bcc4b9864f000907ae1ce88d28067013c04c8032831b06340d4845b03d514ee30a82c888cf14ec2a7846685fb0674092428185020bf2365c60911a91b263c286830f011b0e16482a8893b06a4115c49d045513de3e8889b0bc913d627a84f68b1719242c540ef88c203bc22746c1835210ec23046bf8ed611aa2fac5f5119d1ade470887d08691ad6341882a8cdf0efc1ee4613873a234a20bc8d5111a105a2abcb4903da2d2a28bc48108e1128646a86130aae054e0a981ac887b10f428b84a08bc719ec2f1436991a2110c41e836886470c9c19185410cdd1ac608f82da8d5f123c060c88d018119d62d187890555193625f84c70ce9142632685088a9b123c2a646ad83da06aa355c8350cf620aa2efc7190bbd00263d980088c6f1c5431b46a98ab610fc11b46a7903a10d229ac53503591a6e08a847a8ccb1ba44ac86ec896312c4671836d082a097c257c4af01a9198e1f083e311d5191e2a0888d063d0a3633282770519001e3318665000d15f6332857c8b7319942dc45bf961e191c2df46958cca0a322b0c6650ac113de33184f689b7198c26d43738cc60dca114c647045110663238b0f0831107e323841e8837191c587841a84e3191c13840cf8c8e033a1cacb0f072912e658784b880172c3c0058b1b16610db6332836c81ab199406a46938cc630c2348cb0f16311a365878b168cdb198c619465d80fe06c2223c797088e11f22a6c7970a9918de345866c8a6b197429a89590dd10fae3d784590ad104c609886e487bb1ebc22d86e28187030c31b417f82620afc0d6817f08e50bf61f582fd06b9) (ReplayFast.packedGroup 6 0x152c2f588d689ef1f4c27b46cb91b21b2c115405980b21ce603081b08043234c1d0812b00411cae3e3872a87370e6c46f46298c522362397c8d510fa123c24a462384de188a395c87b0869185611a82330a1a049c1744469846a1852020c18b0092039c01b804100d90ba60d382e908d118063c284f48b6f0fc41708600841700c410588d08ac3310c62f84e309ca13ac2db85608e4b01640b747178fa2214440f470b8fa2214440f470782ea081e3928c7083f701bc0fd82068d131a2439745bb806223421e7c8d3073a16ea00cc019063d05ae4688117030e05aa1b0c8e106c20f3a2d5c1410b551c16221861109e106fe0df88d8848f091c57c809d04ae2b4c568892f15f5007e00f88d0893b127446e457b859612042bd833c80a3014446743e5828e0f92057c0ab015d1bd63b688d08cdf1d8c46c40fd8f4a03f2043c0870cdd157e2af88ce8d7f1d3446c41ff8e2a07fa10ec74311b1082e10e820a816f02dc466458b8d7e2372133c26711b915ae39c88dc8127032404944f78e2e162a229c71909ed04a617b819d025110d64708453130210d2118c2310ad508ae3a288d880d31c6c1154011802a004403446c191b2182c3a246ab85c2103233cc6a117cd06be0ee81ae872332f41c8465b90a21aaa28fc3bb0819100e28f88d085ab0b5420145b591aa16d422743bd8eae23621a4c74911c101461658050868b0d24494834486d70b9c2a8410391a220f4221836a81ff234441e867880c7015c18e405f80be01140d8405d80c601740d840fd89021ebc1de865a810b03fc08180fd077501ae042806b01fd1a1e46886798a7e0d5a33bc6850a6d19be428866e8cb31c54383463d91b2182c3a244d590a21354385452f8a5e208a312c92b02f5115643d84548bf30d6c46f45f390a20f4a2dec2030c6116de6728cd50bfa18743848c74882f105c46a45b58a8221ec1ea44cb809206120bec17d035507c60f884ca824306ac1dd81208b4717cc1bb455f83aa124a2aac0570dc5153623c876e81b3036447041ed83da005a297c9851041142633c863c83f312cc4698ae715de07e2154c0a30551014646781a7014a01442da418d877e063227ccc590c3a31bc2fe817519aa33046728599082a16da25ecce5093f12ac2db418191a60604039851a88eb187c24f445d8b661422225c6f70c4902be057843f0ced03c659a80f08883233c04086f482d705ac46843f9859e0b1c0c443e5834e1434053439f919e298409c841e866b120404184f9119e026c07680de848b2f9c22e406995f22bec46982450881019e0348067036109e6470872b079d074e33d885103a508fe46f86670d0d074e33387af0dc503ce46783bb0abe01240e980f3047503de66684bc806308bc01840d987e20cd2018c03111c2235406c82f90d6e1c6446f40d98062238446a80d90e9603da06cc8d50c12036423b417d8776080c1a440d991aa18240be88cd091e08240be88cd097e233c16580a3006223541cf80d911bd08264668797088611ea06cc8cf00aa238438c81fd11ae102409581d501b61d4c03980d882fb028c46a8609006223841cf88d70256237c38c81fd07f2128c3a980730bf216b4102817d0062238446a88df0e3213a435b417d919e01540ea82930926036c1c083bb0eea1204041808100060d640a382bf107a05f20ffc6790b7907a622183c681af168c338409984de1c12018c0990062233430884c708ed00c60ff88cf00aa0264173839f080a0b2c04d855111aa18242be80ed006207fc467840511aa1824173855101320aec1f281e90efa1dfc3bc883d0aaa1db410488de80630dfc41f83870f0a1a0c2aa876d01ae020c11f8279050e237c108849d12be1924327803108ea0b242ce81bd0d8109e617384050aa20e7c1bf8387107e1e1430486830aaa237c3c28715041105f613c817c8413084439e88d683ff02643bd88de81330b9c202855103fe0e7c202852f0a9a233c02a82090cb20b2c04d828505062354304857d016202640d3844b11ad07fe466861108861e5c1b481ff119a184425f847683ff233c1658761050e237c46a8547091e028c0ff857d919e01542be823a8a9b235430487448a5f1014297860911a914be2978745119d14be15d852f0412233204cc099005114be15d854d0a5d1dee38a870683d30af415d81e88eef076c0f347758282146c0c247738a7a0aaa20bc487082d112e0ea844a8ee309e40bd476990fa084200fc769003d1dbe041875c8edb23542a2846502c60f6a3b2c1d1077503de470887d0e91036646780d901ed0dbe3cb844306dd1d8e30886288ec3153423b4733825617e2314c5d708ed11060c981aa85430754150401f8eca0afc220801e83fb18a447041fb83fa07ea06bc57d01ad19f61ed8465025e1cca2cccccd06ea166224ec211057e19f20a4c26f0939051e0a481468b1b163410f435f86be07823afc8d703aa1d720fcc1f90853165436f4121824217e200fc01f078d0826117842883fb07f410442eb8d160baa082c10500d91d7646b83f10eb704ac0d7475987e20d2a2e8c8d707e217423abc60908ed158e59385630d9d082e1c6820a83f310840fc84a08927233c07284928ea704841a9855c828f051c0d3474d8c121d123a5c71911bd1d26224898708691d1e46780e50c551d1623b896908a11d0e30584c708ed)) (q (ReplayFast.packedGroup 6 0x96c36d410b91a20e4c469816b0cfe1c3410d85c5044e0b24110853d00f608fc1f8812b02f20bfc17c83ad039a042a1d6c07306a20d341d2802d0b5a1a8433241058a3604140d542ff91b2089402182e1047e234c33f870d0b8a088429e840107fa05e446a82bd103e0d34206808507861a52157cc3911ba310c62f84e301ed05e646780810ebd02e60bc88d280d72c7403540b795ce1cb2035c6cf166a1b4a021c3f10e1a089c16483d90b8a088411383ad11aa0bfc46882210a7a171438681cd00d60774469875d0d82010c05b406b91a6235417f88d111b2073411386430b8a088429e80b7008600f415e80b9047e1c3416482250cfe109410a82af09d2207c1a6875d05c2072c035840c875b233c04088d30ec50bfe46c88d50c120cec46a88d90c12171438682270592077417f80430eba234a17fc0790456233a14cc53f07b508fe2e2822510a206ec37d85c5044e0b2446e821b044a06ec110853d0e1a19fc0448489091a120414c83d9047e237c0418565075a1a6434e88d506560b8439e82fe891b089410d88510cfe14bc350848d0cce237a246c6650dd2015c22088d288db200429882bf091a11b23b5c6df0b2a033a217c6d30b2a10ba0c9c51b0356064c28744f391be125c2794579908a15e2236c8dd111a11b23b1c8d70a561d7a1e0c19d078110462eb861108211d8634d849888af237c3d784568eaf1074369473f873a1dd222ac40907e2115222ec45d0351033e06784a115ce1cb2282c8dd05731954446873f057112e625c85048d1f16fc34d84bb09321a3a326cc210c99194661086508b83307c32844c98b8213223a6c5c1181514e629c84c88c6b2d5431a46cf96aa1b3a123c24716551ce61238b2c8017091c005409d813a2caa34dc09d165916fe04e800a884716fc211442f8b7e10ba210c5bf1651098613084208967098425940cf819e1082310c62111a5196e422874c8c2b050430a411f823e2332266c4cd11c1048e46b80670245179e2f388d887370e6c46f45f58bea233a0c1c18311a5192e3df865a88ab11544704127827a049a0ebc1d711b111fe38d847e84cb0d3413241fb80e207ea27bc68109ed021e04480868bb302ac39c459791c206dc26641f98d36292c13081f90d36292c13084b3013a2cb45af85d90c961b8424c440796be0984259809d03f2176432586e1080e165a3a6c5490a62195444687ec8e8704cc24e473b869a1032354c83d0a5d1a6e34d84bf14c2033c259809d16be07e42ec8b2d0d52192a387c225080a1cea354c4990dc11a6e305844c8bcf13142f3440795ce234c4678a610272101a31dc21315ce091c31d469395ce091c10985d916be192c370863a802f017400b450589761412347c6e10c951416282864a8c772cb424c463986321f5c2fb43f58d1e0fd2312c0cf0965165e5968b2908590fd622d83f488630bc42d540118aae00442cb84308bb3002c59684ba8453233c53081390451129e38c88de839b07341154127824e129a2b7cbfd180a1452292ca770a4a29d21c8ccbd09be13942b7839086fb0df446f41d78c1211da010c08511a6235c0eb812b004201641dd450f8c72234205dc50f0175163e46782cb0b1d0e6e3b5814b073512c666b84b08b77044434d458585de16122d1c70f000915462a885ba85a7237c46e845311a9079e11d84810b45076e0ed82d303cd0f2e15883cb0559058e46a88d10c1215141ed81630921163e467805508810ba627f85d8820f163c2cb81068287050c17445e180920e022edc81d062d16062ed88d2832f234c0cb843e89b7234c1d1812b0bc2075402a862488f72b9c123800b04262cb425d8a4b04c21a4c594842d0dc209cc26c84db183e30242e0863b0d9d10fe46981d50b01081e61d84ff040d047608e86e2823f10fc08f847a80771bdc3544023804600ec06d45e191a601541d185e0808f237438c80468c630814318444b8f2e112a230c225080a0dfa21dc8d1108a10ec230473981961732315c8cf0c5601fc39c45a9869a0e7436e41fd91c21c640fe459b8f2e16a20bcc62502f112f62fe84bc8783235c1f883c082e705cc5738af90e91141624c86e084cb015c132833c86c7020c1b144cd8a56083a258ccbd06ea166c28284b0868b080c1a883448993132426685011811185e3a68a61019e185c34987428d870b2c04d86c28e9b1d3452582610c2e1a4c3a1474d91aa2364305822a883b098420e474b87fa100447546c38b0a08c436145f580aa0b2c2fa45e191a604ac2f045ff8a72136460483730bfd158e59a8b1d16be158a3a4caef0dbd1d165af86e08e8718ec5af86ce8b53110c2d441e9907a07a2373cbfd08561b9a09ac48f09e103ae07581348d6b20d435a472b809a062c0c246218256015c310831d0db904d63058134823b047437647238e4623821d3c5c31041079e1d381e68c43015c1a681788013228c313884f001116be39588e089130efc38b44318cbe10c42a543318f2e0cc209ac48902690d5e46888450a920d5a0f9c3870c260dfa0f7c1f303dd163631088d486270c4c2c6425591ae04ac12a441791aa182420b40f791be313c2198c5918e631bc30e817504d603da0c1c1d50256060a0afc15f02c616ba1d5c3ab11b1048e09183468bd72cf459a44bd99aa13b425e41998dc606643754007964e12e40038b491696) (ReplayFast.packedGroup 6 0x238430581dd00ae235c095802911a202e41a684450ba611da014c5130ba611da013c007080a001c014867b03ba015c46b812b01720d3436e8027199a001c46f841100ae07740148c4f06ea32f446b812b01720d342158b5f15ce1894577876b0d1e0eb45fe84d90ec21b84676860b08ee087422284a90ba631ec5698d1b0e5a098439a86b311ba10cc26e84e509d6127c6728cd50bfa18746398c5d18721c9a013c1dd000e00a402b88d7025602e41a6867b05d2009a014c67b11a203fc2218513075620f42eb83d302e21b1c35e879711b9009e35c87d30889007635787010c45001e00e80070282077402b831d11ad001e46f802705c2001a013c8dd0c16238438c8587063218a2003c8dd11be18dc63d8ced057210cc3cb848f187200742158c4f15ce002c208862515de1dac39c84bb03ba015c46b8761075a04ac17783f117fa02e41a680ed01f60a1414182870592106c26b81151a362c7400385c517ce130426c837307221c9c3178b5f0dc1001e00e805703ba0e2c0c58ccd11ae04ac05c834d075a2ff446f88dd05720dd431b8c7b19da32f42198797091e30e42158c4f15ce10443128aef0ed61ce430580a7014612fc2d0802904da12a41528b5f17ce05740ac83bb000e01c401340fb91ba18dc63d8ced057210cc2478c390856182c39e816101f6346c3a2827309b20dcc1c887270e6a12a430b407180e20d0a08ac8dd091e182c43e816101f723743cb8507088a174c08a40ed83ba007402b812b01720d3446f88dd05720bbc3cb848f0c1613dc19680ed022a03ec1428283050e0b2420d86730372029c2a0829f052a07942ea849d08ce1094207811b81060d02053c0570a5a111c16d80a7091103ee42888dd0f2e123c39e848d12fe1c6c1f385cf02a213c406686a5072e12da076c4c509861bea05fc8510df5019633d866a803b2344305801d107a044200ec8df003a040c07f811a803b237c46e806511a2110c0ee80570a8e04d427d88cf013603b41bb8083012a040c15f883d03ba13ec02b88cf013603b411d848106ee020c46f88dd003a23843cb848f11a2110c30586870b66171c05f86370e1d02fe07d836f06e202fc238411b898a23743cb85d704de192424e40bf8e6e0542032c8dd0f2e123c46884430c1621f438c83b90c92019405f811b022a143c29f85d680cb23442a2815f0921007646888df0c16040c41e811111ba1e5c28388e111be040c30588d1107a044446e87970a0e18642478443078e03fc0ee805705c2052c1438553042212742a088850c92175c09a847f0736149c0d48409034a00740dc849b059201941c5414b91a220f417088df0206182c08888dd0f2e0afc2478337023203fc33d84430296237430584c70f2e123c41e867b0886182c25484f50d8e08f435e85d50c92193c32385d70a61052e199855b046e166c1b881350d8a052c23782d502a114c60a881348a0f237438c80be898f131c23b45018b1e1612207c09904de103a27ac0a308ed138e41a83c910410dee1bd831c897b1d4c0be44a18d5e1ae2136c8cf11ae01fc02c837681af09b406b43ed8022108459e4339966a2cf419c8634859f0fb4167877686531a2c31040118c360044035406f87fe01bc194447d97e205da06bc0d708f9123639e8672891313ec467442588b60522166c0430599044608d8111078d0a8636a82a0882329842838a5e87d314b40d343dd80d2026207ac467035903ce46783bb01ea03ca1d6c12b074602e21c6c2a908ed0d7e0a0871682ef1d340bb41358f2e04d2199c3330d0e175a121cb35167a235c121863500220ce658e86d285ff01ac008861a85db30ec2b042e990a2183a08ac115022204d2157c2ed0e790056467807f01ca0dda009c0150026233c149809b0bc10a9641f83388117235c0ea875a8113022404584108513237c627843318b231cc637828885432cf4035427f98ba137c63984e50c3a12f213dcc5d01ef311407b426196be234c468818f04261b542f5806a841b0a8446b40bf8ed2237205dc8cd041a02fc05d803f09e90186030872484b7062c026806c826b182c09a41c791ae0fa40e342278a1a0bf2006c00d0a56043a075c0eb1199088625a80110471081e17482068337066c1af41bb844a09b20bcc38d08c105de393864d01c31404602404b919e0b2c0254097919e020402a8293012e03820b9c34d11a6075409580490171023e046808f0cdd042e13084a115ce1072082c70d0b8a2364469817911aa04143048694820b19fc386821b044a171411382c9044214f403d823f11b2010c469840107fa0a9463d817905fe237c46a81f9037633b45fe82bd021609ec21584d9020a02141e18694820b10ac58e8ad304ae0274468803d05f204ac5af83f117fa00b420685ad069a05cc0bb83a507ba199424c8b27042e19e413f86e10bd630e468d862f075a0dcc3938105055e197c12d427b82162c745698257013a0bfc17c823f07e2234c09583990cfe1c3410d82250b8a089c16482210a7a01ec46c804308020ff45af82a518f605e446f88d503f206ec6768bfd005609ec1fe8401057a02141e1869484f700b420685ad069a05cc1d2866509322c9c33c86e10bd614e4317861b11a20e4c01e82f917fa00b42d68c3907ba19941b982170cf2346c1eb8bf10cc630140e4864d08060abc08b827a84b7)))) (q (q (q (ReplayFast.packedGroup 6 0x167a068c035054e148415e81d5013604ac1f885a90dba02e4039818102e606ac09e8123020a0b2406882b4829b017c0da8016825f195441a888d02da1aaa087c67b05e60ca207ec2f50c6103be5f38bfd15de1b7c34d8177093209cc190862f0a72317435986d681bb001446886090c7e093c3e48477106e15243f080ee815b2f9c17d400591be001420285ae8153034415840798c0e11d2002c00511be0b9c2d74005800a233c46e8079015208bc2a840a991be114c46f88e10152074a03cc07905fa237c03c88d70b5e08d41ce83f1081a05a4177830b05ad020611881ec80f3001446788d711be2344304854908762374446806900621ebc03c85330cce15e422e83570c5a060c3f9833c80f3237c03488d10c12152421d8079073a237c034888d11a218242a4843b0d560d541e4857880f32384285812e801b30e413f400591be16bc173800d05fa0012006c00511ae11a40ea809b11be08bc00680a9021e1434164808100f20b7424087af01fa02b406e400d801a235a03ec1b700f9001600285af11bd04be46f87190a92223422a8192800b0b9c46e812f11ba001446b412f91a21524304843b108a055a002c8d1108a18242a4812f073a0c6c2d6888d0d56195446f814d0dea19f41a085b1000900361ce83f1025605a411a823306860b24144800c86870e7435583f106160f7a1a0c12f029a1bd40d640418282075402040a981da02a219cc41d077a2b4a153c8d702560a9a0f6c5210c62069a02ec8d700be01740f6410f833a043a19bc431046608d42cb43338c1619dc086c00702190256261809482e305c4470432d80a60eb2194c5830dd616b42c041db88020fbc0ed430f89b6233a088ccbd1a36311462f8c730c3a17f42dc8cc102ea044463742ed88562ff431786b3199a0dd465e8d1b17e21b9c07082ed0866313c1c8429f90fa1c02123c83d061d07b60f683f6841b29845af8407083e0a7c13f416d86aa1fb20a1c65302b901f616f88d1028204ac295807d028608340b64157825e055a005c00b09762c74123432197ce2ff42158728863b1adc31c81d6861f1e142844301919e04e4530839f085d0a7e14f861a85f72fc437342f789fa05d413e8cc109610bae36885b882271e5422f402989662bbc096841f022600a216dc6a1048903ae46684bf016a03aa16ac7c9076509c6138842e81c317040708650846f1e5c11b86b084ff13240c3837304fd0a9617085a90616103214fc15d0b2a108a146cb49169609042f88534839307242014249899209240c3cbfd0e6a061a134c26904b606aa144c301061d0a0e1ba8cbd17fa33b42648735030e0dcc190424b97e6301428a424986e60e4211fc2ef047d09065a585d9169107ae46e82bf054906860cb83ba832715e41aa82df0e65062e22482df081201ca0c3c7270855060e05485af11bd055e44686090a92105c0a68156825b10a40854111989e3162066cbe70d22092c32840a98152234436580cd0222235c0ce819f1262233405488d1090a00fc41b86090a92119409788cf0cf604b446781d500ae0bac19484f5125a0de400a812b0306065c0398192825b05a41f2809b05060bec38786710b6a237437a8248819b02a406686cb11a1033605488df11ba234441b86090a9204bc24280cd0482118c1d783f30d121bd420b81a9025a1902054c0a90c9505de34d84990e8902a646e88df0222223446b89310152116c14f80690a861f2c41a865505c21fb41aa8733081a0d342b940a9949612cc08888d7163a02745af812b033a067c49888df086602a44668057119e2984114809b03aa1b0c3b58c4f004e09b45fe84b909321d140c38be7106a19ec21582e10a7218bc01d86b309ba062c2b18bf1180a1b6c0bb839d00e61cfa0bbcc7b19da019468d8c3902ed062e5a486ef0342004a0c3c19d0e1a1cc20bbcc4f02ee310c62e82890519061630e8d1b0acd02a646e80a90222233446b818502f2061c3e5829f11bd061e34584d1025607aa0c2c8d70256233c0ea826d033a067c02b868b11ae233c0ea812b030a061c0c58035004e0b24082868d0a420b52054c683106a180406686550f0a1aec36386c50d6a1f2c3e485f701510b560f881aa85730af411f853a841b01ec28d41858dba0e740a0818483d714a4136881e80870bd417b804282f30e74178817882af14cc32d410d821a1812002c2f300090446466883511be235c1f888dd111a19540f582e10432044446b83f105c208642b58655111a20d415c867b02ae235c095820d03aa09b43a0861505f9055e467829f0a86139c3f681570fea0d5439d83ea8223234430485490af204441aa846d0e6610341a687408573049c17083f1074608c416b87230616177c20641eb91ae0fc417c87c70f7e0f5c185840d03d50a96243871b08d50a862fb81fe853f1a242124179828205e214ac2e1057608f2136c057069a02e211ec39d070e1182021c0430ee508de22586490bad06e6470889b0c8905c60db83d882bf185c5f840a981521b220aec39500d5056633d815881c701fc07140eb819203aa0acc70b11c1054659a82a0822710842ca86d4821f044c087414b846206da08ac7610d1e1b842ff40fb85de11040d340ed800e180a053c6d5067101c6117840506d500a659e8010804f233c04d8014800f001c013805711ae07741bd4027804e) (ReplayFast.packedGroup 6 0x100443e858b00ba2b4c210842d0dc2194c1ba8ccd197a31ec5fe842b080e136461c837308660b841f8812b0732072c62784dd09ca13ac67682ef031e026c15e810507962c74163815d0056061c62e8c730c3a17f466a8ce509560e1412880d506ca1664660817518de3164621824b083212d2069cbe706423174639861d0bfa335467284ab070a094406a83650b3233040ba8c6f18b2310c3738bf1163a057202ec2e1080a19ec467809b107a0f4c2c48067074a160443280e5081a16b402e40d1800a003c05d8c4f080a30e46768a4b080e298431282290ed61a6c5af818f06ea333446f88dd086631ec65e8d1b093203445308625149608a43b588d7000a2c74593800f16be1a6c05d84990dc2346c2028c3919da0dd466688cf0272237c46e843318f632f40338ae70aae313c10640d1963a1b845698b27028609fa05dca4b001e235c09583f1000a0b84467809b11be237421980bb018e313c0668375199a32f463d842b17fa2d7c53086250b7e292c114876b0d3612ec46782ef004e2f9c1b684d902722b4c210842d0dc218bc35984dd09ca13ac329818f19da30e41908c5d18e618742fe8cd519ca12ac1c2825101aa0d942cc8cc102ea31bc62c8c430dce2fc458e815c819b11a41ce82fd0e6601cc119807c818f072c33d83f105c2233c0ea809b107a0e94206831b059e0d3c04285ad019a1624467812b073a05041e7818107f218aa05dcbfd08562d7c53086250b7e08a43b5869b0976233c177802717ce0db426c82e118f6346c61c849906e61b84190804319da313c1c8404388d20bf41198596804f026c01a82cc801f19ec46b812b07e20b8446781d511ba237c4688609107a0e94206831b00e60d4c2d68293001e040c07f8443078e010c02b80270341010e467809b05c2075433b826f01a20eec001804900260afc11d80830a2d003e46788d707e20014170812b11a220f433d83a500e610341a982930136313c18d85ad14c22b4409c88df11ba10cc5258653001e10142c48407019a031a007c8cf11ae234404d8ad111be23742198c7b0176233c468883d0cf60e9446b83f105c204ac039840d06a60a4c18d85ad11ba237c062858900861c6443288cf013607540f38049009e0eec166807f001e1d8a021c8d1000a07e446b8c4f15a2237c46e843316be010a05dc0bb0e3221f42c58c39000a0dd46668cbd189e237c2198bfd0856298431285bf019e1a6c25d88cf0272292c210842d17ce130426c837309ba1394275865307e20b84095883d0cf60e94039840d06a60a4c18d85ad0c122d7c19d86e106423174639861d0bfa3354672805d10ca06944488b350bc62cf44268ae700222fc43738c4318b231bc0ba8cc10b3210541c2825101aa0b44281827d09fa091411c85930816041a05dcbfd0856298431285bf019e1a6c25d88cf0272292c210842d17ce130426c8653000a2c7461c842304860c8405d8b5f002103460e887470902043a066c8cf03aa237c38c886503ce01740248764818f1894067869b084210b45af86e1080a33b41ba8ccd18f632f468d8b1d0846004461c827e80bb21f446f87190c1204ac1f882e1119e07540f3805700920eec3a38481021e151402e40c5852a06ea021ca610c4a033c34d88cf0272292c210842d0dc2194c04d8c7b1a36010c61c8b1d052a108c67682ff049102ee1ba8ccd197a31ec61c837309be13942758d1b17e21b9c6218c5f18e6313c27c40a9874612f2053c3890a1a16aa033c2e10cf620f425483a502e6147a032c60904550186304822a800b19ec002806110a21b72030c8dd00c2237c34484a080870af402182ab0e1a083a030c8df11ba037400285af00ca08c41d1883511ae03f4295830f00d201840338943104219ac17c82a501b1019e00288df0b5e237403283a311ae0374187806900c219ac46f85af00ca235c06e823101fa14ac1f8817080c31a142e183c90a8604ba022c061036a172c022816e80cb292c46f88dd086603740c780050b5e33b45fe88d707e204ac5af80a900d21ebc0338a5f166a019446e88d70152237c002868900d216bc05d406597ce20d432c867b0856019441083a518f6138c68d82f915ce133c22d82e500e60ca419c8ad30d26084c31d86f1014e054426c82c10c5e2fc411c8c4f0d661b9c12280cd09ba09ea05dc7af106a19ec41084e305f21f2c22d818d0d460ca2033c8dd11be0014054806911ae04ac2d783f101ba026c0ea88350cf61b7441083a509c605cc17c80b9081a01cc26780d3018e1c4c0d880670c6602ea054cb1d11be237421980a908562ff452580dd11ae101c26c8be716be12cc0c782290dbe1a6c573839f0daa10b4370862f0d6605445f886e701c2137c59a8301000a19ec41a88cf11be16bc06e8b5f02560fc446e868919da16a436e8065104205cc68d82f90f9601cc15086ad18f6313c25a8c5d048a03da054c8df0b5e037446b83f10256233c04d81d5057a00f40a680c511be00142d7894301ba233c46e8689106a19ec1fd87cb054200d41538521057a075404d812b07e216a436e80b900e606040b981ab027a048c08280a8818b235c46f85af07e204ac467809b03aa0af406e803d029a031446f80050b5e037406888ce818b0af40ea809b11ba237c44680dd0b5e19fc345853b055a06f409e8129078203141df81190786)) (q (ReplayFast.packedGroup 6 0x10ac109869b09321a3c37084d90c5e1acc26e84e50d8213ac5258ae7083a05445f886e70b823174639861d0bfa335467284ab070a094406a83650b3233040ba8c6f18b230e4621402b82a2186c01582c714be02da00dc0650019003e627801b001e1b2c006400f800a235c0218ced11a22d7c5698257031e10ac5f38bfd06ea333446f88dd001a10cc63d8cbd163a084c04e84990d821b84525847b001e2b4c0a88ae70839003e61c84dd17e20c8427286e718ba13ac007404391a20fc4170873305fa08d4119835100f9009e2158bfd16be2f9c569825705c223441778375199a31ec65e8d1b041e30e40cf80a719da084c08a401b989e006c032800c803719ec00288d7187207e415e8b3511be00343d783f106ea0b8466688dd086631ec65e88d115a60bbc0bc803d0726095c58e8b5f004e04141668ced013a297c1558731027e006c067871d00ae05ac24c8b2706521b8459e86f10d321bdc37c854b04a6186c0fb827f0356346c1e88267008900ee68d8be718f632f45fe842b0c5e1acc26e84e509d6127c6728cd50bfa18746398c5d0b821b9c30b8bf0801f31cc30e8c430bfa316466a8c6f19ca05d42558cc1070a166412f400d91ae233c0ea809b001e124c02a82cb0476163c006803b0a02052c03882310dfe214432b80fb016202cc0f782930a36045c33d8042807719ec01d40438d5210dc0b2403b801e237446880310d520032007c8dd001a00ec007867b080a0ba429780ed008d003e58e842b17fa00ec46b800f1496101c26c8b5f14c21894202800d0cf61aa456980cf0d36233c09c8421085a1b8446f800511ba250c0218be70c5e1acc3298ced031e114c68d843318f632f40ae8bf10dce038426f84e51872310c62f8c730c3a17f42dc8cc102ea31bc6278c58808f237c27b85d70cce214433d86770b061b8c34f8047081d010e33d82e905de214415e823f072600d425285650df21a84129841303ea15b201dc8d7001e001446f800d0cce214433d88dd08a6233c0ea809b0076182c2478619008623841738389080a0cda021c0ed0cee15ec2c186e30e8e1be43d6870305020b840218495107e209446f82f9072e1cf404a811b036d010e30583db0232123c24a854107760c9201dc8cf11ae003c00688dd11be114c01d82e70085011e19a81348077292c467800511ae003c177800d0572237446f8453086632f4676803b15a6194c58e8b5f031e346c61c8c7b08562ff45f38a610c4a16fc114876b0d3612ec1b684d9119e04e45698421085a1b8431786b30642137c272815d17e21b9c6218c5f18e618742fe85b9198205d46378c4f18b100ee676800d10a220f425b8005197a31ec5fe842b11ae003c5af88cf05de003415c8be714c218942df82290ed61a6c25d836d09b2237446f845318720dcc2198b1d09321b8419084df09ca2c9c3f8803b04822cd459e861b17e21b9c6218cbd18f6317c639861d0bfa346c2dc8cc102ea1c24637403b8cf6237c46e800d10a220f401d8be716be114c68d843318f6001465e854f189e2cd40648c5d167a152c639861b0c3a2fc42fe86e705d5003e46f800d0cce214433d88dd09ee234400780ff091e1e5c07685d70e0a19dc3718335081d003e468867b001a1aa4467813915a2298452580cf0842237446f800d08a6235c0028b1d0846234441e867b0be630e468d843318f6031459a8271189e2d7c65e8bfd085629843128ad1019e1a6c46781391496108421685bf09762344329824304e613641b9832109be13941ba8c5d18e618742fe84ed17ce00440078ad111a2233c09c8a6115ce0882007cbf1048a1a44622820705ed003646788d703aa026c17083f1001a012c24980a8801b235c1f8800505c204ac1cc88cf11ba237c00781cb00ba1e5c05d8401001a0edc1e685230666019c1708393008e0c7a033c8df10fa1c6430c860b0cf604ac1f881d50e5e1c040e3808b0366020c2f881c10bd202542b488eb042e20bc0ef85f90bc9003600288d7001e02ec2008c4f080a33b44a18b5f08562ff41ba8ccd14c2189446788df11ba10cc63d8cbd1a362c7404e800d080210140e5867b02560fc417088cf03aa026c41e83d300ce0e940b9807f0e8e0b1c0b3400d95a6033c24c8b2709721b8426c85eb018e346c5af82ef03960fc4170812b07320dd4666809b18f632f415e810505620b1c015861b0019031e5f3862f0d66137427284eb093e339466a85fd0c3a31cc62e85c102be1b9a05dc00f11ae04ac1f882e1119e026c46e80bb018e03345fe842b11ae003c5af88cf000a0bbc0138be714c218942df88df0176237406382130d3612ec1b684d9189e2b4c0c78375199a10cc63d8cbd19da1264370862f0d66137427284eb15ce1cb40a88bf10dce038462e8c730c3a17f466a8ce509560e1412880d506ca1664660817518de316461c8c428177298431285bf000a0b8446b8b1d013a12ec467800f008633b461c8d1b05de009c46e818f08560dd466688df086631ec65e8ae7189e03ba02ec8d7001e2d7c002818f08562ff41ba8ccd14c21894467813911be23742198c7b197a292c114876b0d3602ec202840719da136461c8373189e137427284eb01a21c6443e858b00ba2b4c3298421085a1b8406988d7001e2d7c5308625149608a43b5869b119e04e446e80bb01a2237c38c8005080a) (ReplayFast.packedGroup 6 0xbbc09588df0e2a0c9c34587a501361e1415381cb00360fc41cc83bb081a00b41a683a10b5a1bb413286f900f60a9c37e81f50d1901ee0fd81e50a820f8410880e903b2036c0d5829b04020fa203cc1dd08a1004e004801311a213540eb401391ae004a00fc32b02c1006e1f8800307761034016834d0b5a0472009c3f10256237400488df0e2a0c9c34588d10c1220f400d84a9074a214c2c08347003e16b41dd8363002501d629f850e80db16543a4403b80760942035cc4f00d3011462c84e5008e13ac30e86cc80cf13742b884e50309007e468801f0a8a0c4c287406580961b32030cce504a212ac01d405d97fa1364215405791a21bd44ab8162809b09dc66b404b8bfa13b2023cc5f18e9011662e84e0807f16fc25d403d9a3612b201dcd1b095d00de11b88cc80570d240c5401589260052007c0891199002646f800911c2003c22988dc801f235c01583a3001e002447088df0d7e234446e81fd0e321adc19384a309d214a413183ac8057002447088dd11be1c6418c86b7006e00140fc8a4b0966235c00788dd0012238446f871906321adc19381fd08121f5c01d84331a3231ec5af86bf04262b4c34d849915ce1074370802b1872313c141403b91be01a41df881b0bf616b438f402b8d7e0982007c00911c2237c007845311b9003e46b88cf03aa026c095800f0056012c2c7855f074617d411883bb05c60d1c1a281a3027500ae00788cf11ae002447088df0076004c381817301061be446e8719063200ac30580950a3a043419f402b919e235c007803b11ba30e4525804116be00aa01dc8d70256233c0ea809b0012238446f803b05be0e7446e81fd0e3221f420484a303161a9c21385ad002a048201dc00911c2237c46e87190d6e0c6401b88dd149630e45af802a806f182c3eb8628805707e45308625045204b43b086e10012237c219800f031e346463d800500560544627828280572b9c1cf400f91a2003c015803111b900ae00788d700122374013c39d05be2344304812b119e075404d88e111be07f438c887d0d6e102425186a7084e062c40c87330b5a0d4c14980150776000c00980490106036c24083590ee20afa00ac747002a12042aa402183d22342007ca610c4a2b44067876111a22cd4467809b0272235c00488e11a32001446f8b5f03ae1b8434788dd18721c6435b85d3001e009c025855f0041009e2198c7b189e0a0a010c8df03fa0c9c20480a8801f298456880cf11a2292c32983ec801b20f409b4009989e235c01388d105de008420289430012003400788d711be237403484f700560e8c1f882e1045a08142d3834b060a0c340e68403007e214433d860f0319002629e88d1001a003c46b88df11ba01a4202802b187208c41d18b5f08a6001458e8ad304ae027410984990dc212e45938ced0802250c17781cb031e0fc41708d1b001210cc63d8cbd0a56069c1eb807b07c200dc1f083a30802250c46881cb05c20af410d803d07260ac4162818900761d6412c825303c20c540e4874a806f2f9c29c837309ba139401b87590b5a080c11586070c1a182c5258ae709b617ac20e8a5f00d62fc423e8c5d18e618742fe85b9198205d46378c5918861a4407885250202042416083a9071e066c3b380448043235c01388d107e2001417088dd11be003c229800d008e0e8c0a5823107aa13341168020808f0b8446f845318722c745698257013a2d7c46882ef031e01a4627843318f632f45fe808703a61ebc42886670cf610ac1cb83dd042603b422c8ae708f62cd4332828d08ce1264525841d09ba0bcc37081510da6139424b84f3030e12d422b871d17e615bc18880a719da209416d8110808b193c2d1403791a20c0c18483bb010a00dc12d840304ea19b201dc03d06a60d4404282688057021c05f402780c20032010c2050b4e0c1c1a5401b907a1824089400f91ae04ac17083f107320034007855d01fa16f41a7801b11a2072c177814b0462020429e852b00f602a428d804d006e0084200808500da09d40e783ac804314ac46882ef07e20b8416b8303061207340b2401b8d7e0032007cc4f11ae04ac1f8800506ea0b8466688df11ba0034034843317fa1ebc007809b0142028c5af8a5f0c4a006c032800c8037234456982ef036e033c29e869b09321a3c370801b080a0a8c10a8ced03ba189c30f867b08561364010867b0f5e04ac170839303ea0ffc12985ad0df20ca41368664804300ec1e681bf051606bc18d80b90c1a020c2d6805706b2066410f401b91a2237c46e800d00d2001446b82ef014206dc051809f0f5e04ac1708433014e1cf401082ef0a7a02840db81cb122a1ebc09582e107e20e641c9810503ea0ffc159867b04a616b437c8075065219941a6826d00361032010c0270cf601e40df86e5051614a4206831b0c4e183405c83550b5a015c19481990de60a041ae821f06b6078a00dc34f039d003e5fe8c4f000a0dd466688df11ba00342198c7b197a003c2028ced16be006c4688ad3031e095c022801b001e313c15e83fd080a235c1f882e111be2374006806900561a540df83c300421032015cd1b15a6095c0028b1d013a0af44a188d711a20bbc08282b103f2063c5af840519da10041fe8b3502560b841f8839906ea333446f88dd086631ec65e821309322c9c3708b3d005630e413f404597ce))) (q (q (ReplayFast.packedGroup 6 0x1c2eb825c802b01142158bfd0056235c01b8b5f17ce29242598b1d004e0db426c80250482237c46c88d5119a234c573801302ee005401288cd11aa236414f88dc802b010c676821d18f6141400a8562808706740cf82f1014e040a01dc8d311c20564305867b08ce040c1b0835f00d2018c33b403791be236401f88d4804b00ec46f88cd11aa236430588dd0f2e123c21c803711aa236446e802500862384173802b11ae05a420288d302820e24309837e806f19ec27b82e9008e09bc01b85d708fe154a021c2d300770194676804508562ff402b8b5f17ce29242598b1d004e0db426c88d315ce004c04e84990e8a18bc35988cd11b2237c66688d511ba30e428284330c6e0c8465e8c7b09be0dd427284eb008600ec67281450c3a313c2b8404391ae237c46c804500862352032c02b11b2235446b8057033a067c03288d3080a089a032c02511b9015e46a88df11b200fa029c8d315ce0192022c8dd11aa011401288d8808b237446c88df005601b446b819f033a2334022840511aa10e430588d300d2014c27b8047011a1ae2029c8d3065a07b2022c06d05c200ac46b819d033e233446c88df11aa182c46e848f0f2e234c26d83a30256233c07584bf015e09740ee80b900ae014c065804503d9007646a8439119a182c24787970caa047c446801c80db237446f88e10e32235446c88cd0c161adc2e9844c80d307542bf8478807b1b642778069007700f4255803a80d30dd46724065831e1d5a030c2d50cdd00fe47088cd11ba21f4247843903fa1c6421a846b042e174c3aa84828057236401588d5007e233446f88e10ba610d443e88dc8057235446c88cd0c1611da012c8cd11a2110c305879708720094015404d835216cc29b404b91a2233430588dd009a123c3cb843910fa08242e4813300e900fe02580ab11aa00fc46c88cd0c1623742478797094e21f40a9404b91ae235446c88df007e012c021c67b119a182c46e804d091e1e5c253887d0dee00dc2dd82e106521f64021404d91ba1e5c283403f91ba00fc46688d9009a250c46b82e101b21504380403f91ba237c46688d50a0a30e4219848f11ae2364026840511a60184025821d18f629242598ae700261a6c33d8ced16be250c30582e1093203643708541064200fc1748099006e07aa01fccbd17fa10ac5af8be7149212cc4698ae700261a6c01f836d09b20dcc26f84e5003e1874627857080c3182c2628677000e093202fc7cb1041015e46e82bf0f2e123c2a981ad050e1cf42e7404f8cce237421c88cd0f2e123c305885108ce13dc2c1833d04de02642eb80250ab21a5c3a88472809b012c46c88df009a234c466804f05ce235c16c828502060494113404f8cf6233446e879711aa123c173860b11ae0fc410c829101260b0c17985690b7620542c1404d8cf6237c46a88d911a6013c174804c809f292425988d315ce004c34d803f189e33b446f88d9009610ac5fe88d517ce2334666837511ba30e428284330c6e32f463d8b5f06da13641b9806706421b8424c404d919a182c46e843909ee02642eb854d0129012e46e88d511b210e4466860b0f2e012c46688d511ae18f426d88ce8097234422180250057234422180ff107a00ac0d4404790a21bea022c4f7087223343058797091e02bc07580f50291010e235874f10e1010646880ff107a0e9a01cc4ff0e0d00ce384804680371c8427f861d003500c662780448037137c28c84e5003500b646684bf0c2210f2015c6810661009e04e803e80471ce424c401b8096330401e804d00c1005e1ba8cbd199a01a4628843309be1c84011401585da237a009c06d0215003646f876706f9002609583f1081a01cc33440058012001446e84d103fe237a002c00511ae237c46e800d001209e420288cf05ce1c543d2868b0cce214400a885100261f542f1401591a211a403881b7023a1cf43c2801308ce0842006c00d11a2233c00288d7008204ac0ea839d11ba002446f8715064e026c00a84050085005647083170bb607f443e85910946206c01581210b5a0052006c60911ba002446f8715119e0014006838911ae11dc2f784d30a3a0bbc20282a70a1a10c2006c8cf0012237c00288dd00621c54345809b0c6e18241ce83270036235c013812b07e210340ff80730ef200341a98293054e001420288d707e204ac30488dd001208f40198295057a051c15780010bee14fc2c683db065602f401c83bb0386005a006c00d005a18243248057093900b62fb853f0a1e065c1dd81d100ae091a002c8dd0012237c00286588047139430e801e8037182403c40058036233c00488df11ba1c5404d8637000a039446b807f03aa037c14b829d051e172c193812b0e7a0f1402f401f997a33341ba80648037002446888dd0036237c38a831d11c1006e46e800911a21824467809b000a039446b807f03aa04ac1f88381009e1d8c0d8800108ee071414c85f6800b002446e88df000a0c5c47087d70e2a0c642fb81fe800b001446f800911ba1a2c174801389ee0a82002c013119e002446f88dd0e2a0c9c46b81d502560fc400283a301fa16dc2de817d012e106c39540058012237c3d288d711ba1c54193868b0036233c04d8013054e1e140ff800500921c0c073802305360a5c14e828f0a5a0abc2ee8091003e0842002c00911ba0014467801311ae) (ReplayFast.packedGroup 5 0x234c0ea85d111ba1d740418095001604ac02d848f0c160a9c00a8179006a148406083bf0011003646885490b49002636e85a902e60022005c8cd002e237431b8c7b11ae234c0ea801b0eba020c62785d1091e182c095843307e22cd461c8a49096632f41708399004e2b9c00980230016009c00d82e1119a2374247860b002a1c6443e85a5023214fc00683b70d721f5c33085110031003646688dd11ae234c0ea801b0eba020c04a80270c1621f424785a50a7e0efc2a28637054e012c00d8015119a05e409387110aea15dc41085c50ba6035a005c3d7163a150403b83e3164e163459e800b080210145af80f919da1b84347805d06e61374272801f0c3a15c40c380290c3629845a583f504de0032005cb3511a629242598ae70026235c58e8b27167a006c170802300160dd463d8c4f002e23742198c39199a005410782950e2233b4568841d048609cc02e837300ce061c5af8010801b1ebc016800d0b99009e00d82e1119a237446b88d302560fc40ea805b091e182c153801511a200d409387110726069c2e281f503e20ec40d5804900de02e2012c48f0c161a242454017919a009446886110036235c1f8801504360b2c46983a30256075407e805503b6009c46a817b05c20e64015840d033a0d3c10e80a5055a005c0ca82b6804f009446888d311ae0e8c00d81db01fa075415382cb119a18441fe82e1081a00ac0ce86cb05160144013402b80360e8c46b82e102560fc40ea88cd04aa065c010402781e615f2012c4db11ad007646e858d04de11aa00dc8d511c2233446c860b11be237438c86b70ba611da00bc12b00aa02a402c80e2802b01142158bfd11b200ac00a8b5f17ce2924259801d163a009c1b684d9004a090446688d5002e237c20288d315ce004c0bb862f0d6600fc0568bf1180a1944428836715a6087463d83f3197a040c67683cd015602d41c18b3500a612d41228c4511ba30e4219801a803b236446a88df002e2334012803b11ad005e022842b17fa00ac00a8b5f17ce29242598037163a009c1b684d9119a2354202821d18f633b41e688d315ce004c0bb862f06ea1acc00b804508562ff446c802b002a2d7c5f38a49096600dc58e802706da1364012824111a62b9c00981770c5e1acc46688df080a235410e8c7b020619ec67683cd199a007441a8c3b00be0c84030803115a6185c0568c4300661874135803d0072091425a80531669005e01f8bf1015a038402180171872310a021ccbd199a30ec621806a807f234c52484b315ce004c01282410ac500de46c88d511be00fa00ac8d311b2235400a802508ce011433d88df119a182c46e804f09ee)) (q (ReplayFast.packedGroup 4 0x237c46a88cd11ba009400d88d311ae00240ce8015119a2374247860b00160004202894308ee11441da85e70986001c009832f06d200840208797041203fc026864902aa1d0a000c01b11ae005c4698009054e067400a88cd11ba18dc2e282e1001600341ba8cbd18f629242598b1d013a2d7c305843318723334627800115a2042c24c868f0e8a01741b980030e7a0a546768067030e158c5a5859d065d000e61c801711ae006c0048b5f149212cc46e88d3033a0004568810b0d1e2c7404e84990e8a01741b98b35164e2cf400a8c4f06ea0a9c2e28c7b119a123c30581d5025610cc1f88ccd092a163432e801100360b841f888dd002a23343998295077619c40018799001e0642008cced00ce061c0088ae70839004e17088d703aa04ac1f8868d072607d403780c306460c7c32e83bb029e056c265400f801e09ba000c01b05c20a9c00a85c5119a123c30588d702561a3438880010e7a19c42c6844f0f32175c2ba85ec801b233446e8637091e182c1e6871910fa0f44301829f005e023c338838d000e0efc3cc8481012605fc194400b80360b8446982a711ae00240ce8015119a23742e2848f0c16075409583f111a21a34388839303ea07c403780c3064619741dd851b087d002646688dd091e182c005888d001a233400d88d707e2) (ReplayFast.packedGroup 3 0x46a88d30002001446c400191ba002446c88d311be00040058667119a182c003801105e200540bc88d110a22374247800d0902003c0518225052a19d400188d7119a004400780a311ba001c00a82250cea1314305848f11be1cf40c8897f0039004646e88df000e000420288e1113607f2006c00705ce003400a800f044a0aa415d81f2801f2364466860b08ed003611188cc80172364003800b080a005446988dd05ce082a005c8e10002237c22988dc8013238446f80010fa206e2003c8d511b2237421c800711b2000446684c3008d001e46c88cd0c1611da001c5bb0261000646a8001119e1b04466400191b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000000a0000044440000000000000000a0085000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000000a0000044440000000000000000a0085000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000000a0000044440000000000000000a0085000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 84, 86, 91, 101, 103, 170, 174, 178, 182, 205, 207, 235, 250] 0x40008000000a0000044440000000000000000a0085000000410000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
