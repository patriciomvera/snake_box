import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca19431825) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10614b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xcd593242)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3344684d)) (.fork (leaf 0xee1bc34867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2e45b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b43284d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11f88e)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4d88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x102159) (leaf 0xb5563234)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61dc39853) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5b036)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb155b2b4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd159b244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10f19b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021e43b869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e29c4b837) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3382f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239454869)) (.fork (leaf 0x11218f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x120890)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc60881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd85a9248)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ca1d434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c69873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc05792f0)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c434831) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xcf597242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1a433847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0xda1942682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d239c54869)) (.fork (leaf 0x19e27c4780f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc758730c)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c66891)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3446684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd214424809) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ce38c63867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10218428821) (leaf 0xd2d9e33a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1111f5)) (.fork (leaf 0x1422744d81d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e42c839) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xcb58f240)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61b43584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c470881)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12581a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1b434865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233448851)) (.fork (leaf 0xf61ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x101147) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c52865)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xbf57723a)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19e32c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a228448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xce595242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1a433827) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc53837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43284d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629c51883) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc6d8623e)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21a432829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb6565234)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2944682d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21b435865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x6604c)) (.fork (leaf 0x1c22844f821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd1d9c336)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422744d88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xca58d240)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c234467851)) (.fork (leaf 0x1d61b435863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023e478881)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xba56d236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x5702e)) (.fork (leaf 0x14227c4c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x116a2b)) (.fork (leaf 0x102a03) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x122894)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1b42682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10d18f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc8589310)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc78881)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61cc31833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124898)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 6 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2e45b897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ee39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc4d82302)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb4561234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0x106605262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e32c6388f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac678cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b23544a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xda1341680d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x121812)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61bc35863) (leaf 0x12c828))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20238460881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea394718c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4778d1)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdb5af24a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1b434865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11d88a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x420740c815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xcdd94242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1a433847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b43282d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc658523e)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x110a1f)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb5d64234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61dc39833) (leaf 0x132834))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee19c1b827)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5d03a)) (.fork (leaf 0x14227c48821) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d877) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61d439833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd1d9c244)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b859) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3b47586b)) (.fork (leaf 0x11518f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc9d8c240)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f478881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xda19426845)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd8daa248)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0xd219422825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5602c)) (.fork (leaf 0x1822844f899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da39452865)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c69897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111a7) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10815f) (leaf 0x122814)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1a433827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2dc53837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1111d3)) (.fork (leaf 0x1da1b43284d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc7d8830e)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e26c4781f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124818)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a23344684d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c53867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc4581300)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a804)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda19416825)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0x1ce19c23827) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da39471865)) (.fork (leaf 0x19626c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c456831) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x105147) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbfd782ee)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1de33c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021c437851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2540e815)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a22c448889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xced96242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc758723e)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21c434865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc29833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432855) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x6b056)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd259d338)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e434859) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xcad8e240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e470881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac71863)) (.fork (leaf 0x13623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbbd702de)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae35469853)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5a034)) (.fork (leaf 0x1822844f891) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023846e8d9)) (.fork (leaf 0x10317b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1be35c698c7)) (.fork (leaf 0xee1d439833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba16c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd0d9a244)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x106a0b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239464869)) (.fork (leaf 0x11018f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x120810)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21a432849) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x20230440841)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x10f18d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11f80e)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21e434867) (leaf 0x12a824))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4d62234)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61dc39863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x121892)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc35863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39471865)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbdd742e6)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023c4768d1)) (.fork (leaf 0x111197) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdbdb024a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190c325867a861b227c0aa41dd83ba2a32185c10302720582183c86510ce2a92181c655164a194a084c10902a90c0651e8a4715490bfe20c8af508350bf654b88e1168a236a17dcd0f0462344217bc8571672215217ac7f31381027604e8a910bf62a5a179c50115310bc60b082cb0f9e2172175c415083a01ec227815a85d32a340b784b903790b9e5488a4d0e690b960b7843c85c72a645128a0c85a7075c54642d190b22cd442e42cf944a289c1a142cd92de25c40aa42cb90d2218c0b042c9901627c442a42c391d20b0a163c3a7071e0b16193832902a50b0e476816085732a4429282b38136087a157c5250a4e1ce2153c11f0242056a151c889111a0552112ca9104522b8c112429b81362a445268a96853314543874297863e0c6c0a942958552077a010c17515120224046815b0042009408d42939e5a3cf20e7c1cf1ae10a460e78d6e851f073c6b6428d839e35aa145c1cf1ad1065e0cb8c888513065c6434285832e3212141c197190509de0cb8c808333066463d4275833231e2136c19918ed098e0cc8c7484bb066463941a18342317212dc1a118b509660d08c5884af068462b425583423152128c00b189908fe0dd8bf4842b06ec5f9420f83762fc2105c1bb17dd081e0d38bd2836706cc5e1420583662f020dac1b5176906fe0da8bb283472e940df81a3172d08060df8b9283eb2a142d541f1950216620f6ca830505077e1d0838e83a3045454441cf9aca00046b341bd83a62a3200eca890222007408b41b792e625d40aa4023952a0b5c01182de83572f2c5e681a98bca2a3a0d2c5f9152d0686628817718a506666378c7102e305c4546419798fa05ec63f41858c3e2a4a07bcc3d1876303c56b40ed984a03dc613400b801630dc6128c27020a002c0dc81bb186e03b45f28bf5180e002c0dd81a7186e03b461c8c1d183e303c6018bf3039e2f8a082cbf915aa2fea076cc27184a2f6c5658bdc8017074407681bb17ee06e45f481b717b206cc5e48105032e06640d081a5030a002c79d8f3916b1002e0058b66830b06145ba41a583522dfa0d0c1a5171906660d08b9c832f065c5d6410583562eea076c1bb0372069c0d981b5181630345fc8bfb17ea2f945f38bdb17ba2f545e18bb5020a068c0cc8b95172e2e445c280ed170504165d28b9f174204140de41d1837606e40d38c211846303c0e18c0717ea2f9c0e7cbd317962b1c5e641c3981e2fe45688bfa837f06fc5c08173170506fe0cc8b84837b199c54441bb97d605e45f641b9834e06dc5eb41a7837206ec0d381a303322e9c5d48ba1172a2e5c5c88b8501d62e0a0ddc1b5176d06e60d98bc4836f06dc0da81ab177106de0d98bc6836b2ebc0018bb083672ef40ba8bbe8357065c0d38baa832f06840cb8b9a834306940d08b8a834b06a40d28b7c835306a40d58f391e6e2d5a0d5c00b16c906a60c28b72834f065c0d18b98832f06840cb8b88834306940d08b7a834b06940d38f371e6a2d520d3c00b16c506960c28b708347065c0cc8b86832f06840cb8b78834306840d18f351e662d4a0d1c00b16c106860c28b6e8333065c5bb819903423cc47978b4e8343002c5ae4199830a2daa0cbc19703323ccc7988b508333002c5af419796da06165418b68801729fc5ad400980122c5c005418380122c54005418180122c4c005417f80122c44005417d80122c24005400780122bbc0054005800a2ad4003417b800a2acc0034179800a2ac40034003800a2abc003400180022ab4001417780022aac001417580022aa4001417380022a9c0014161950a2a04550415b950629fc54f415595022a1454e415394fe2a0c54d4151801629f4004414f801629e4004414d801629dc004414b801629c40044149801629bc004414794d2002a0a2c9fb0015050e3da800282831ebc001413f8f56002a09ec7a7001504ee370800682731b64003411d8daa001a087c6d3000d0436368800682171b3c00341098d46000a081c609000d0406303800681ff181400340fd8b8a001a07dc5bd000d03e62db800681e316d400340ef8aee000a076c575000503ae2b9800281d3001c2b8800481cf001c2b7800481cb001c2b6800481c7001c2b5800481c3001c2b4800481bf001c2b3800481b7000c2b2800081af000c2b1800081ab000c2b0800081a7000c2af8000819f000c2ae8000819b000c2ad80008197155400440c58a6e002205bc533001102d6298800881670f6400440b187ae0022057c3d3001102b61e8800881570f3c00440a985360012053c2990009029614b800481470a5400240a18526001204fc28f0009024e1468004810f0a2c002408585120012041c25b0001020612a800080ff0614002407d8306001203dc17f000901e60bd800480eb05e4002407382ee0012038c175000901be0b9800480db0554000406b82a60002034c14f0001019e05a800480cb02cc002406381620012030c0af0009017e056800480af02ac002404981520012023c0a70009010e05280048077028c0024035810a0002018c081000100b603e8000805301ec000402780f20002012c0730009008e0378004804301a4002401f80ce001200ec0650009006e0028023000d00660028021000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e00080150005003600080130005) (q (ReplayFast.packedGroup 6 0x141e2838a988b131cec54845858e6e2a422c1c713151d16063888a8e8aff1c5c547457d8e722a422bdc0070f5915e600087b68aef00143f64551830615422bac76d152515ce3b48a928ae305e4306456f91b62a5a2b6c8e3152d15ae000825e8ad305f44a94567905a2a522b2c82b1529158e0bb81568ac305d404442d785ae2a52015c173005507660ec8a8c85ab0b5454a44cb82f6061a0bfc17f099507560ea8a8c8397072c54541c5838a2a2a03bc00300ed07060e08a8a838f071c54541c983922a2a2afc171150a1b122aec1770d4d088e1118a90844308845484253800e094a113c2271521156e16f8a9485bb0b7454a42d985b22a522acc8231529155e4128a948aab060c532455390522a522a7c8df152d153646c8a968a97283c54c454394262a6229ec00914d514ee5058a988a731dbc54945378e1e2a3a29aca11153114ce5068a988227044c544411182222a2227fc4ff153114c633d8a8889ef05d42e8445b8cfe2a2222ac771152509663b58a92841f1d9c54941b580121562082c45508b62a8a020c041151502fe12c80bf188a03dc61d8c3d188e1a246138c2b182a06d45fc818517f502fe27b820f184e3094082820f184a13dc05f81b5182e2ff41058463035608140df847f04022e3c55d8b90820b303c60a8105036902fe5fc80bf17f514a671383b71c51149e3b48a928a2f032406381528a2b2a340b181e103b90fa61f48152822f045c5444503938a2cec4de447f88fe2e8a107c20f185d0cae1958f0089f70cac77f44f7841e30c20d5c1ab179d118e2318bde89d72a3c2f084e689d3209c54a44e7951e1d1438943059bae0c146ec44e19a1e1d24688410b951e2a443a1871702161cea26dca8f154a12843a3871289b3389c4778e2889af0a5c1d28394899f00140ad44cd9a96070c6a444c99a3a347c6878d111a062bb467d44c79bae21ac6ec44c58e6a2a4216dc2db152912fe3138766897709cc1a144b3858a1422257ca91044e087c222804707a9017602e85a915111126165844902c1076e0ed8a8c8957070c3ca8a8d1512130402d81bc894b05ac54644a1943e286c5524495944e09cc20a448b87262bec1c642e791d6239c552425184de113c20c424f84e6144c20a4215952217dc1734207897a063424941c39526070c1278a8c83871e7454441bb8bee19da0dcca9501f603f441141a782e615f20d0ca950fe6274c4164199951e1c5c5968712832f2a3c51180f58d661c3a076ca910d821d0c39b400b891612540cb8199036631b40d08215040e002c0d381b90376313461d8c4f17f2070c0768bfb187a2f3431940ed97a62f9c0768bfb17f230f461d8bdb17ba03d432f8a8881db2fd45f18bf3181230740768c32840f081c601825101ee306210ac25101ee085460e8c350016313a24acc8b1929122e6538c9884b7322c64941b384b6122c1078c350366085460f448b9896083c6178c25184e312461e8ad91875083e0d98c1b1832070c0dac1a317fd06ce0d182071809068e107848b092a06cc0da847f034512560d58bd08917118c5f0447f88fe2a245cf85a9174111fe5cf805d174111ee6ab80071ab111e66c880051b2511d66cf84751b3e0ab46d04475952a1fdc6d04337866e2a2473083c71cc50cde73083371cc511ce76883cd1da511b678e81831e3d08fe79280091e4d08561038c09047e118c0dc8be4840f085423681ab040d11b62318be288d72a5c6c187df1b09087e10f8a9088d30f74175446782ca07840ed4465951a079402782d288c72f6c04e8bdc88c330ec61e869b0d2e05820ebcdd11bca379c6eb8dd91b962c046e141d3951a074c03881d688bf05840bc815a88b32a645118a1288931f0c416443b8e8a1d0c165426980020a94134441b90da106a134c26904bd10ce4e28b3d137d10a638a8a8e883721cc0b044118fe6274c4e1440f90d62a52206c80510160e3a204c70d151d08ce18c831302b508b6119822d1545101654c8a0b1682284a114c229152110062818a9887ff2a64524896714150ff64af896102a90fee3f983a715290fce3428160814f2a5416f8023083a1054053807b02b5021e043815a87b7200c404815487b302f4544405d80ba2a321ebc49b07ce10521eac44f08a2056a1e9c33715110f4628983e50a110f3e4e987fb137d0f3625589dd15290f2e0ae82fe879311440ae8418878711440ae841a877f343c11c8d10877b1a7434f8aa4877329341748a90805f00bc54543b791fa23dc0b043af95be07621d6c75315490ea616588288717237454b438992d625a40aa43878ff620921c1ccc519b10e062f6873882330464544414387be050a081c8e316462382080c1030202194a1beca8d03ba2b841694379860e209a1b5c87b06d50dde772817f1dcd0dce1f2850686db3acc75a89a7135205821b5c68712a5046e544824702350da608d8a88822b2a245648114834b0e44581838c813b02740d28a8886cf37ec70643619cde05f473843399e0e0ce2199c33315290d7e5828504867f1cf4548433d87ca13fa0c0c1811e210ce60c08f0e866f252c54b4335948a28ec55241438a26141a084c14302110cce4208839104d0cc635f8154865f0d1c57a8348865b3acc2298eb486573bec28d8efc862f2a544128b3910450c5647c8aa483033c2c0c08f0c861b228418643119512) (ReplayFast.packedGroup 6 0x3aac75d86788d4b35cc13c8d748ce711343394215949a17dc10a810f0af91a863a086a08c672a443a186328d4715740aa46a18e8e2a9234fce1f1c69022e04585608d2b38d4724469387822a22348c0590c511a3e16581610f9e217a346c3a5071d1a2e74c86879d563aea33fc7dd13e2217a33ec35702b519ee76d84c31db919e62dd85b9030216f412d8339051119de082815a8ce7112c551466f8faa1efc4af85788cdb1d140b0466b87262bf41c7466989d22cc42a946678bb613da0d0ca95059605843e281a08ccb112c25884448cc31d142f8857c8cbf175c27b4651827604742c442078936081a327c6850615192e43b8875154918b63168a908187030406181528c93030406186208c8707f40fd860a8c671b042c4453d93e614f20e5c9eb139a271a0e2ca8b038a2b6c0e545c385961d3c2e141a78b0e069a0c7c18f02a518c61f183e102a50fe64bb83f9153118be0b082cb0fa2217a2c0c6b70b0111262248a948c5b17b43a2833f165e15f21f4c18d15150f9e0e18574875f2a341d782d284930f9c1f4424184820924551462b84ce15aa314c0330186062c015414382862a62313c1fd03f6054a312ca95006e1852311c26b0ad505a60b485628c430fdc1fa81528c3f07840f2815a8c2b2a5413984a905ad184628985088977146c14b83a10975183e545803d03ca071a306c62109ed182e15d82bd02a518264b1896502a9170e183874b059516d64b185b38faa15e2231ceb708c516c67488ea8851b3a0c72b828c8b5f38b472045ad88d638722d5ce011c3916a67008e168b4f37746f94205840a371a2d1cdb31b8d11ee6d98dcc88eb11ec23a45a19a2a34a22cecd151a5d166e22f8cfe8b3333a467f459799d2341213bc27719b1164e64e8cb684ab095465844cd993a32c21b0c3610b6a3a921b0c361099a16cc742436186c23a4a266c4cd051a16c472c44cd88f216b4721447988f216ac717447988d616a470c446b88d6169c701446b8516168c6fa428b84c613346ef4263840a11e46e4420588d60814131828b1af511ae2358db4840b164410285a11a811646297859d1a5514be239859b1a2d11ce22f85991a01117e22f859719d5117e13b859319b509de13b8591198d09de12a82771965095612e8255193d0dae492817d06d50c4e18c887110f20c4c22f446d93f21b321bbca630b5d0a1e29782868347068c2e141bf834630ac0df8473188509760d1825d08da30b2195c377065516fe1bb85be8b7716ec2df46079d623b02302ceaf1d81180e7588ebe8c033abc75f45ff9d163a7a2fece8b1d3917ee72682908bf3389471d45ef9c4638ea2f4ce251c71179e7118e388bcb37ec70745e19ba637a22eecdd51bd117566e98dea8ba737546f545d1850a36fa0e7cd35039d173e69b81ce8b9b343469045cb9a1634822e4cd0d1a45171e6708cf48017002c66945c5801633422e1cc2b04b9068e2e181a31801170e5fe8c16847f3c5411f42899e2608fa13acf151e31096e7898f18817f02fc65d4201817e32e2005c0bf001632f20d9c201194102fe2e1825b051209d405f81b318d5170e1008ca48b830804651423f9e2e08fa0c0cf0903010cae77c832a8b7f3bdc19544fb9dea13ea2decef309f50dde76783768b773b341bb447f9d9611fa2dccec908fd118e76384628b6f3b1423145b59d1e0d862d98e808523397c148428f9cba0a3a19bce5b06c20cdc734436186c239da2d9c5b10b66395419b8e648b670d8473945b19c7e16b671585ab9c2a16a66ff85a79be2168e6ed84cd9b8a11e62358db0850b360414242839afe0a0a136cd7d04d911d66bc826288d70a2c23a84791aee11ac6c3447988f2365223ac4751b45073e6a381ce84af351412b420b9a86082a23dcd3f04090a2e2d0828b08f634f42668d4c88f711ec6ad45a19a4e1676689859b99fa1666673859799ae164e6618591995e09de12a8c9a84bb31040df425588e6164413b825d18c630fc12a459199163232239cc2908db2ff460941ab972206aa149cb8f035508fe149823f08da3c8a11fc23f1e550a4e149847308da3c82239c23f1e510dde1bb8ee308e63b621bbc3771dd911fe23f8ee108e63b5a23fc3771dd5118e2318edf08e63b52231c3771dd10a4614883371cd90a461b08e7a851f0a3c19b8e6a851f0d8473c428d851a0cdc733428d86c239d2142c285051a11ac6c7428d88f23672142c4751b550a0e141828508d63632142c4791b350a0e23a8da884db09b4141846b1b150a0e23c8d9884db11d46d3426384c609b42358d8884db11e46cb426388ea36920e7c1cf04c613346aa426388f6358a12bc29104ae13346a9425788f63582105c28f041613346a8420b88f6357a102c28d040a13346a7420588f63572100c201050a02fc633826c8403322c64841bf837e0a0c131825718c906fe6458c8e8357082c23181ab040a06fc100847e85bf2594359855c84bf251c54b408780022a5416f8023010e097a2c7c1750baa17420c1c18314c90f4e5118a2704e610721e3c58f078e0f4a2c7c8ff0725055e0bb83e302b2055a044c1750172026c04444bf897e2a4a24aca2309290dce54c851306e50f2e22883ca80130024535458b83861e82282ca8f0e2e2c8438a418782f611440b281e102ba061a280ca990a0a2c1c2804115822a046227ec4fd1531))) (q (ReplayFast.packedGroup 6 0x3ae423f45cd8f2a083a2e4c5cd0b92343c6888d0719f62bb467c40ff8cae03fc32a45ff830a15ca2fec6b915210a4614885fe84db0a442fe420b841609b2100c201199902fe05f8cce8bff1cd42ff42858e6a3a6a141c2830d4a0a146e047cd850636f23c7c2831b750a3e725828e8a5b2a5c52d852d15211b9e547878e8ccf035433344bb944a12ea18dc2b106361b9a3dbc9290f6d1e9e44587a68e27064c38945818b022a3a10ac21515211f2e1f086e68d931fec364466f8ff619ba306c499079a10ca2dac89f0b69176e2ed860c80670154019429d87ea0a7233bc871046621e433b400992860022334c6691529164e2e085928f8f2a2404c81168a6b289429a47c5949a14d23dbc5e30f6d1eee2c685648f6f1f2451988c48207040c54b47b59c920a3a171ca9912ea0b8a3d9c3f912ce13fa3d8c4a3089610723d6c7ad15311ebe31181528f5b222c51286ee8f53222c3d447ab8d6615722aaca310aa91ea60db87a7944a1dc21f5c3eb07da054a1ccc3c1073104665448117157e04622fdc5fb0bf902ee6d78db6806702ec0c580328f4b2a2408b8ac106d11cde71883378e6e391419b47a19c4e0d74714412d987a30ec096868915111e7e3ca8a888d2b387c34a828e8f3b131c54a479b9bae2c046ec45af8b5e0a323ccc96b13791e2e3f983cd138d0b263ee82c88cbf2a4c1078b270a71059e2288167088118662fa865e895718642eb84aa8ccf0a8c33342ad855a1fdc54a4789814a056a345ca9119f213846818d1888cf39242de828f087b16e439a868a877f119c54641cd807207940e642fb877e0bec551409f887a027c22246c7913222740aa44ab913a17d427b44a5894a12aa14ec32304ce0a7437241058246049408282a68993347c2648cf91a05146628c86c702c10b6e68787251a2107e654a82db15e20b620fbc1f703f22a8a0afc15f15151e1e39a8e988f0b2bc41a34781897210f23bfc4b908891de6138876e8227044456681128ee3293450b476f86962b141a2405180a204523b6c77b151d1dae3bd85e30ca91da65128a168ecf2a5413980a68ecb1f642bc41dd809e07723b0ca23142d1d7654882271592088a0ecca8d03b22afc0ed475988ca2a223abc24703791d560ae8451083d1d460e8804302211d3e2a482948d07370c6f08de3098e36bc2d143f38d060fca3a5c123024a2a8a39fc0a902b50cf654c851306791bd675086010b7606047558ebb0b7216f419c86f48cef05ec0b04071887a111c03886768e7b061422a46f7924a24b455246db84f21bcc2bc46a795261874293429385261b6a0d9c595195a2a345458c9903d206cc65a8cc88cf70a4c3534679852619e21b0c6f70cf606ac352859506c117ee37b85fa851b19ec37b828c88c70a4c23145b7852616da19bc6f7066d17062ca85c088eb1a9423a426d8d4a09b2297c595035614bc69742838d4a0a0a2e8c6a50ba108062ca82008e7716540d940bf8b2a02fa235c1ab0d4a16542358e1684c7165435281ab04c508160d585950d4a08122cdc5950356166a239c595035611ca145c1ab0b2a1a941458df284ab06ac2ca82548b2316540d585908e7306ac2ca852f1a5109de2ca81ab04ed09762ca81ab04b903de2ca81ab01ed117e2ca81ab08be34122e3c00b0b8d16b62ca86a5035616b22ddc2930b750cae149832a8b7f0a4c2df447f852611fa2dcc2930b7117fe33d85fe8bfb19ec2fe428f8dee0a3a148c6f71c9e0a4239bc67b1d0d1cd633d8e888e67185c30d8154896b24b42aa424b8a5612d41e2824b0a8e06d2398c6170c3606da0b6c16d0ac51ca62648ce319d91c963b1875f02c11c8e2488ec28e2f2a3c38ac74503311c4e25c816b037907760ea8ae703b91c466eb83131bb11c3e15282ab02a51c3654c8a4d0a751c2e54b8a4d0be20e2a384c3a5065d1a2661e868918751c1e0d58595195a09da381c939121d1c060b781da860b0c1437fcdcb1b5a36da37ec2931d5a1b6430385bf0b721bee0c085bd06721bd2379c7ef0fea05522e2c9d3138d002e2ca85c50df632ac37c86f300151bee100800a8df307a464b467b9cfa0fe473f459598be31840af8a8a852719ec54641ab95161be40d5859505251be654a8293008a06aa37bce531ca20eca37acf1b047d1bce0d980be896f12dc24944c3898612e44e046618cc22a42378ca4d14b6141a019c03300551bbe54c8a4d0a6916063758b1f0b01013654486830bda14c2017c02f009a00aa376c4b90925160654787430b011bae54787430d6e10a2374c7dd133d060e4eb81828dcf09ac37241398a6e04e42c146e5850215aa1d9c92f07662a52371c03700551b86054835d02b51b7e54a82cb02c21f142b343098612056a284c5250a11025e04b808a8013291c00446dd952e29342fb854c8db73ab430386790db30cb475d46d79d4e3ae20f9ccbf03e6330236ac1710b11146668787511a210e0665684cc837f14642a841a395220b2c21d838081ef068c07b81be8da700b41a146d19b6e372a0f4ccbf03d23302220c44115ee1112367c25b05111b366728cec8d97048454446c992e61b02363cd0f0eaa3442362c57d021e1312004c9f300111b063de85788d77130c54646b98442111422683d5089608bc55146b5856e0ac40a946b190b22ccc42d46af8b4a2162354c04f03a91a9e750832d0c02) (q (ReplayFast.packedGroup 6 0x24860ac815283eb01740fa490b92160f6c487490b8c2e176438e857490eb375c43a8dd88b4324042d0441988322c3420946a59bae376440d86a48cb3196432a479b99322a2c5468cad03d2242a341c8d90f361a0a48fcdcb1219246e71a85fb0f6a1e1c37a49199a62095a48bc77b0ae9238654a803f11c1244e1fe89c492233324467490f93822d1c4de490d9bc22362485c4cd0705241e7028e1a889324a4224446f88de3ad2481c38319dd208e2818823138124061c18598844701d411145ed879a2702026c5ed00991b3e36788ff8b6e23e627d8338866b0cd450b48b799de22da343c7871de21a1a45bccf90d16340c45b48f79a5a082a479c38319de340a343ceab1d7616e437d42dd952a156c55e82dc8b23164423a44718c021e1c343867888df11bc238815a88930b2c22448ef8b1a13a2208c95513e21042476c2c30d1e05841658b330f8615da475c4b91519227636187aa8d7f1aac35f855c8b3f07ec44e437786ee167a2f9ca3114562a922edc1550be6176a474c96714921da2473c5a30b4d23963de876491c703c40b048e1952a0e9c16b411382262a2246fca99144a14ca436ca99063a21b246ecd0f03723442298ca89128a17dc298464b9bae192c6ec4243883a106428d82428cb303ec32c48ab8bc603d651980f49153246432a47c18bea17621c6c6130c3a0e322d9c7c10b65116e300878708b521ce23f86fa8feb17ec30047d18372056a2dec32b09f616f2334c9d30fe6272232bc8870fa1116e7558e951d763a9c32b86fa809b039c07283f308b62c7402644498cd21634224462f8c5e0582102c2050b4d1a9643881608cf72a64285851d0a0d16f60c083390d9d16562de833888f3142c2878aa2851b22ac142867a835722a44398cd50fea0a3435281ab0b2a11e472046f591561bd2149c8ab05251bf645586fc8e0f3354439870691b722ac33d4679915619e21b0ccd510e622a43fa83608b4f22a42d3452f90e6335429745e5915217921b3c8a906cd11ae454887319aa1fd4235420590e63354102459b90e633542cd447390e63354239425590e609522c8c87319aa164239cc87319aa1ce213bc87319aa09da07bc87301ed0e0e66a838288bf3354439845e8b8f33542e3400b99aa002c6708cf68b5b22a466a88730fea16b20c0c8ab03010ce6455833891b322a46fb48d799aa337a467ccd519b923364548df89173026411047d1900a22e2317c7d10c5e2c7442d48c385961ac201bc199006d108620e84210a0d230654c850715d613fa45fc61307e619721c6ca8907820e321cbc38f15a60e5a336c7430cd9158e0ac8562806f160c282851b101d00ae01b802a8487057c29b4129848604a43e348bd8a2e0e3245cc9190c3a1c0a145c61d0ee5098e66a88a910e6098c2d388ad05151bee45585bf0df5001e0038aa2916f346c6728598916b3354439825507061be413b459d8b3a082a458c9d312ba26fa03fc0a900fe056a457ca9509520b52456c79b1b8522ae781852d1e0922a66f683211bdd229e68484c8914b2a241ea875107760f14339430b951e218c43482cb0bbe0c2c32d48a39532259c2a1465b8cb22c6432d4693830a184c34981a483731d2411b8a9081fb2a540dc80fd16761592185c5370616160a44ec15902d11ca65488cfb1a0e1ca244cca990a260c7427f433d9532152418e833c912b0e9c43f443d9c6a10f20c8c7871d55063e0c8818e9127168423a489184e62242022c04515152246289841c911f09cc2ad488584e6104a441c39515fe0e4a1c8c3c1017a0e4243fc3c1017a0e5243ec3db0d6121ee39a889b07420e5212ec25d10e72fe40c28bfa902b33bc681881490df1e3c6e7486d8a260f9419e8aeb0a0d119e71a8466887b1ed421e4861874a02f41c948598ff61ffc0aa425d84ba03dc3448c26909f056c13882ea90932a4c3bd85269087057c2bf48419bae08cc6ec483f9bca075c6eb8dd9103636dc43882db107b082c68c8d2c8cef375c33b8dd890770f7c12747df82ba114420944e789ce1f7a41bc159082901861a180610695082e3fa820a88eb1fd423a42578fea095a2e7c7f50b9d073e3fa81ce84c71fd413142058fea0812145c7f5051520ce28983df083920c6526853a905f259c4f889c681931fcc54a831d07421032015c0c900aa00aa286c50d0a221f9a416c5110aa120ae54c8a251116152a414c6130ef61dca413c9610f551b3668e84c909c21b32412ca8f08761412411c3cd12f60fe420a47258e4a2a3a40fca9714ae17d42a6481b9bae21e46ec48159a36338c2cc4427884e3a82407c41502bd08e611c8226901b01ec20e42e58d7627c417245eb81321e922c7c5eb0b1d202e0b8855c900f1b0c2ae480189820b923fcca990e6a14ea3fbc51b0a26150a3facd3b0dce34e205fc0bf195a32d23f6c61b034d1a8e30486a28fd72a3c51285e302be1dec29b44d1863a1a321a4c6131511024e28d84d10a85021604280930691028e05480a3069109f613e856a85cb149417247e9951a06340de47e783ce078c55147e592ba285a2ecc5d909ed153654b854d167e15ba3f1ca95074209cc01147e19932164c5458cc9199607a465584cc8d730a7c35c47df827205823edc7950c261dca3ecc73505290c5647983148faf1f7c54b47d38fba2a5a39ac8a3152d1ae61d083968caf) (ReplayFast.packedGroup 6 0x1fcc3f5882282431f5436440cb9c4238d2012c5130196012c091802502422a3c5498a97026a25b43bd413587be2a2c2a884271de20cb47468ec31932309c07b8593098e370c6d68d250e7602fc0058ce319e2172413a85e119f6136454586571c7a2a340f489110e5224643c78dcf1bca17943cd881511ee36dc6e5890d122e17a42fd86010b76060411f85950b723aec75587870f6a38d47088e1e82432a4c547804b02461fcc06583df004a1aec54b877b0bc6155409a851b09d604e422482cb079a2734090413595262a3c0918a97009615543bd80cb0d761fcc1ef89c110460f344e6815f104a0482091c4c11519040623d84c7121903e675c84fa8197012c35d87f3121d00960258a93152e2a2c012804b0d76274c3f989c0804b0f7c2548a8f160e14fc35d80cb044e1dec2aa87f31382273440c8821004a130454640258d62195c02e81211522149428987b10aa21054280842302be05640fe87a304d2141432f8153038603e4061896d127e1b8c1d38a89004a06740cd839506d20eec0ff812281f3114c02e85e312520c0c32a86531512061407c83a1072a040437183bb11da06740cd86730ebe04d412942418846090a0dcca910056054c092c1fd0571048e129867282432a3c2f1877b1252090c32f803708a61e443cb87470e8a1d0c55282e711da24d434c8568822b06e445c8a908167295429e40ad823e048c0908124804b047c01280b302462542025ca9300962a3c3bd81850ae5012e5498a970cae36bc6928c990e7602fc5458339151e338c67885e30ef62a442928cfb152a136435d8ec3073a0f7c2548a8d195a13040f48cb51b8624443948ced1232340c3c78dcf107e089c02587a30a261402025ca8b07be2a5425482271b5e349464c873b017e338c6788cad196a2a340f489110e5224643c7800b0b9209d42608dc31b9e174c2f28cfb19da340c2588e3d15222c1c29f80cb015a238417d811512da012a08acc0f1a32045412e88f70f3636dc2cc8dcb1126090215cca91048e0ae2120c5a311b1089e26a87eb082904562588ae107be2a44292853f01961afc28084270a36142c23c84190482057c08a822680972a241ef8a910a4a2c1c29f80cb09a607f40fd865f048600dc0e18423084a19cc118856b0442054c04c804b05d5045611884088097029c097804b06ca04521cec5e30ef6243c40180f581ea24f2056ca95073a0e5405682dc867334946d78a9515262a5c26c86bb1d86326439d80bf00162a2c3728a8f0ef6178c2cf84e1184e03dc2c98a8d0f3613040f48dc31222195c6798cef1c7a172468484c904ea24643c78dcf0ba6338c2cb883f1a32179447b8db71b96242c74683df09520cb412180370792109c3a18711121a245c2f485fb0c0213843bd8d2509b2197c2b987210c3633e43d485991de2224c2dd85a30302169c19c47c18e361c62372c6170f811afe1968e8d122e1afc2f487f48d7f0cb477885bb030208fc2ca85b91d763aac3c387b51c6a384470f4327864e1b92026c04d1511173e4b586be8507173c14141cf839e0a0a2e8c5cf0ba109d60e785d08303060413a425b8302096a2f2c8cd0bc9245e4668e0a91af233470442018402235a05fc0bf11ad095e6998256919f332c467444988922a5244ec93b15250e360c2838c8d2724cc54945b3911216ca333c61d0d25033606686668db7035c06d86da912f0f740c6849b0dd90afe15682be8b3f245c54943e187da167a1d5c53f075503f64ad889c81f703ec07e431b87c20c6a389c71315191b2644b86c883db1f5c0f6407f80ce01fa03bc039024207940278076887b387c21e47b787121eda4c0c31d10c1245648a870292fb21644e0405195120484028497b84be153a335c31d074a19aa3cfc0bd0f3e1152440c8810ad122562d185a71c0d09ee13d856a80570aac01540f581ea2a3a3d1c1fb03fa1c3a2c5c7a30b151ce60c5818902a511d639c847487230a7c1d38895160e0e42015c18b005511be2378eb288cf349447b43298652119a023c21f008e089a233c2c507d6167a19cc23f1c0e0ce4710846692f334642ce412982522a224bbc31d1295253e4a788148a5f384470d41df863a077a105c52f041515662b28b3b0ab125c654886c30b091ede42c88e502a9155649489d70aa91e3616187b687070e0c2cb45558f1a155235cc31d0d7116f62dc85b70b7925be2dc84fa88072a2c2018407038f072455b81c6836706cc46747e18fc2233a4b6c539165215ca46ccde311b1245e3098795122d25960e1853892172a3c3bd85e3146614dc0cc86b31215258e4c589851385256654c81b711bd236e3c388da8f2719cc3c9495399c62a3c2d382631bae376440d887105b50496092895187be11e4175494f925e34624a6ca8d195a07a4131494b87420e524a4c33705220a324a3c9d70f1a12d248dc5e71c3e246a367c1810d9d25061d181be8f2711e42a84133987a04cc61d45c592ba171227dc32b0b6e060427d8275067208fa2a8c41d15b6105a287c79308a90eae253850f075608f42a8462987da0fac35a8628927f00fc25483a70e1e0b8249ec77b0e6615ca49dc61d12671dec22a49318712140a497c4e119f516862d084748fa3343c6888235846a1f422cfc1890b3d24ae1238110846f343c68882db046e08d42674927900a243a491c2851d55)))) (q (q (ReplayFast.packedGroup 6 0x1604199408593ba021454781710ef61eac399857285fb0e5c2a485430a3628641a188e304e62a520c1c95d1d862a4c32f87951512284444d888b168a1cd41d4895d1d862a3454988a1113e197c0e187951512226c5a287f3141e060c154802b0336152422c8a8e83072a4c32f87f312ba19a44f5818313a61e443cb8b45034e1a8c0d085f1062a15bc4f583150be20bf449a8835154a13a43a986470c9a15c22b7c5730ade0c542f88935106a2a9427487530c6a18ec2b843a9952a0e8415483970a92150c28d827306850cce13c83a8834f186c0d385870665284e24d8ec28d47228444f86a30619284644f8ec3151a222c5a287351516283424d8a0a941f05dc38981550e6601740d34a0d9526197c3ca8a8903863b0c02b808d00762a3c3bd8573030a1ccc3988369023205dc02a860b02a6225c3fb826b06ca0182505cec3151a063425c8a930cbe070c1df8795151211940d48a8f0ef615cc3998731032e0f743fb884e91c719a44f586f690bf1ccc398863f1516217c0af855d0e3615fa42fcec30e4608f411d819707ba19cc17f4723874a2a340e48ec303c6065c1ee82ff0ce606fe2a081be81473b0c24787230d19021605180850885209e1d2808f0685154e54a8ec30aba209c0af86ab05fe0b2c3fb845310be217420a89b304f2154c2bb88e283432a5416587f311de0682504cb190aa51fb63ff87ec8e832a54761843b0e821d1c35889b313d627cc37b84e8940f150c22c851b109d105e1358416907f20fc54949ff95261dec476422b80ce0124115401f83b6007c0de49b5936a27024fec29b13f72b940ea49f9830a18741ca49f7874a21fa4faca990f8a2d24386454b9446152a4f7c301152d02260478088911f2a5424c888e93db38842fc85fb0c0216ec0c085950b7227a675d8eab0f0e1ed44f3c52f1c6d279628d8a23118126160e1865e91f723d447d8aa488d73a841428eab0dad06ae23585af035613646fe427d930a056a130c26104f909be0ad826f05d5278e4a788f693272a5c49c81028b6323e42d889930b6d2786719833693bf091c2f549dd951a187c0ad816503b1276e0b782470455276602e885493ab07840b181da8117025404549cf893620da4ddca230c12285a053c061014d15d654987750f2215d2179c2f3153126de1da84a6936b2d2c4df47858f0a0d124b5c5c1151a32b465a896a936333b43948d090d9926be01d80490689201649c88050fba21524d4c06700be0d121a6c2730699253e12e85c1196a2444677845f129e2a3a495cebb0df716e437d48bf951a076c04f861e842b2a443ca82148f7721a43dd40e381c6163445f453d88e614f223accfb08e91d36544809b1255071e0e38a8a8dc70f141dd87e68cc71d342e1412784be02743318a89017a049c08c41f39b5a1b8a0f7ccbf19822a340f981ee8ce30274338811080f31dec547406f80de01e40ec49a78ef62a3a4d2c7f313e226920c1c783143a060a4d2c7dd128a21524d0c4a913422a52253c4a7037d268e18e87f893431fcc1e6849b105d04be54483d50ce6013c122812f03a1267e15a86668daf3a8474b8ea71d7a1b5a179c52505e526161ea827f088d24563f88914901b1e1c19b8eab1d2a3aec36b440595320b34202430f87660e5a184c30f06111ede15187b68ca3203420a4379952a1fcc1bc429b8386261210fc29b043d093612681b4827704ec19f8650933b030c1c74405949210124cdca4d0772091c54847c58f8a2a624ccc16f0efd265e399857283df07bc0ad42b3848e0aca29ac535153107ae0f58aa2932b05bc221496592ca04424c9c32d1d71261e12382e88daf1bec23f85db9d420cb436b41938546176a03ec195032501d603a807d03b126160b881bc92d70e0437c891092a31e4429c493f9522149449dc16f043d0e062c98381119d06ee3ca81ba92670b343b245eb9512047c2f5444182ca114422048bd878222f20c9c19302a524be4ae87708993338c67684c9151d242e544811f0f8d23b62b98b290a7117563bd861d0ae513ae2758a8e8a33370c2f085d51bae376440d8dcf10e21e3c28c88e19a32095a466c6c3100e261c4cf47c194661acc3e088269173061c0ad46ad81ee309c2cf437792ea25f215cc78f057107d61bb81f48d471af435686a28513038435b82889157274c3f989c28813186c204483f8c261a4a412c7910b11208e2fb857c8b6716cc54747f59412140a3b5cde50bc917163f985c48e23224c2708a8e8b372a3c2cd87108ebf131c6d7471189c2224a371cdc3098e239a364c3a7072d1afe3998692873f0e7c1dd83928d1733b43454327952a1fcc224419b852e066a11fc2b1064d06060c0823e8a9f153c599838a85171dec145413982722a3a2d9c5e30ef600da2d3c51b144a230229ec59d125e082a147ce31051d0e6605e83988a171f346e7408983fa022209cc5e30ef604e2282c23d10590cfe591833e89f730f41de8c3a89d7178c3bd85368993165c4a742898cda1c6212dc25b051111e6549877b0d4d109e34588f6884b057c2ae44099252161c3b543c9961e13fa1ceca8f0ef622aa19cc95f0b650c0e07b84cc8573373c113cde511ad07fe70885a8833b0c740cdc3a1072d04d64b086ad0d7a1572091c90d11b2206c2d182db112500962408024809736b408040258d762a4c025802509aa) (q (ReplayFast.packedGroup 6 0x2d67618a8d031a05bc25c81db0386197a055ce290f4219f2050c7cf05ee215c438855a80f701ec5448a93134e23b203dc89b1d860aa444583a1168a1cd444f83970a92121c23b8481091e2a4c547877b0cbe15cc0e187310e66150c28d83d3092a057c03d82730aba0d2c03081710152007c0ad40799446150a01cca8d00f21f7454980390bfe1db201cc0391526197c3ca8c2700f21f5c761889b152a0aa439a888b07422a241cb87cf014223247148e1111a62d1444f887b016a05c40b785850782370c7618a9505520e841cb85491dde03dc4b58477195a34946d78e3d1bfa2a2c05584610e862a3a055c0ab181e060c0488a0a816b2a4c3ca8a8907763b0c24784b9090e15042a381db0f02110c05a87e7151502ae54581e9193203dc2e080bf19e633e468386cd12321e3c00585c904ea373c2e983670bce3a8445a88b711ee36dc0eb8dcb11ae387c71a87b50522166c2d188d91c0a386c7188337050a3aac30386d70b5e254c2d440a18386197a01cc07911421cd444f80a10071028e133834281431f5c7618a9301420614544820f018e070c3f98a0f0a2e182c1f8826b0ad5028654981850b9900e65498039113e028437385730a72045c39940a1913e228401c86e71d86226c545888b0e6a2d1403c87db151223247148e111c7a126c0508ec31516126c44f888b0e6a2d145468a0d141502862b985390e66070c5468177031a1f7426383dd0972119405080c50a8e150457f80b70146303c02a870910be02ac26b40c59136227c7618a8d0a72070c3ed888b168a15cc39887f71512126c1ee83cb031a12e4232884f062a370c39a81831b5a186c0628c0f10c20e7c1e2885e80732a4c01c895d00f2197c33488470fda0c3408bca8f0ef602165478a2305be1acc38d84288073021401c8c0f1d862a2c24d8079119238a4708889b1c7a222c4508b450e6a227c5498a8d031a1f7426383dd0972028405b82950dda36b415a8dc3018a1fb402e89410145031603c8ec3113622845498a8d0cbe1e543ee832d1d423a3471e88c91c5238444458dfd1a4a09744b585c1017e33cc67c8d070d9a24643c78dcf1bca235c70f8e350f6a1e1c7558ebb0016172414185dd06ce179c2fd860107ba126c1e58c2703d232b45a281b70fee213c09688b5116e23dc6db8dcb121a381470d8e31066e3a542ed847f0656060447c8a8f19c6118c2708c9906c102de12e8a9312d6170405f8cf319f2341c366800b0b92349448c82831d862a3425c83dd09360f2c1968ea10cbe1e546138a89031a32b47468dfd0a82152477780a300ba016c3f68dc3036e17843fb8367109e179c0968a0d0bf622d40c18601116e36b447b878f1b6e075c6e588d7121a387c7028e351c361ed4718880c81472a4c32f879503862a34169829b03c6229417f815f134e15cc39987310ab90286549865f0f2a2a247618a8d031a070c3eb83dd09720ba40b787dd0fe601543c08995141e084c10e83d5141a158430587ae810b2a2c7618085031a2a32042ca8b010a3b0c0508483112e2a32050ca8b0081014e02982d280832a4c020865e810b3b0c240848f1526197c020c1c30f2a1d6201ccec31516126c03c88d30fae226c44588a1168a1cd444f83a50146220c01c87d70fba02847618489093612344db82a909060ad415683bb078a2a3c0208ec3091a26dc24d8673016e05642058407010902de0e481e31519010617f8443088e05640b8821b0c1613142c2808f03861c2454680b70dc607141be804100ba1d02050ca8f15122a4c3ca882880730e3c2a38541090e12043118a8f01423b0c24d8a8f074a045c01c81730816101c3b780ab018a07dc0e24173839a2a3208bc173074a045c0558a931d86126c3bd85730e6618fc3914173865e02441ea40a185fe0564050803902e6023c0a9802f151905ce079859f0d950286761849b05fe05740ac815f1526028c1d2817305e23b0c24d80a1083a1fdc17e42f182b6024403280f30ef6167c0d78573151207643998731101505ce197808f0122054c0ad81730ef206dc3fb411788160574203876f00c21cfa042c8270c1501e65458a11168a1cd44458183152a222c39a8b45152628440c180790e6215cc3bd8a8e80f32a4c450889f0cbe1e54546888b1d8602141ee818d0972070c1df8a8908ca284c5a287f7109e05e444d87f30e6a284403c8a8f0ef615cc0c28733062a045c0bc87f70fe63b0c1ee818d0972097c17886bd07520a6a178c55306ba0ccc1a341178ea201741788279068a26bc032811685e32a3c3dd856f02be1aac17f82cb05e2058422984588adf157435e871b059615fc31d856483070e840c14459918e15da1d4c2cb00ba2172199c36306ca225a18aca890782016c3a840799d860f74549865f151a063425c81c3077e1e5454484650f221e5c1d9832f03062a543f98925125a283c17e87f70686213c13580650092145c03c88830f4a0da42b9825f00ba18f442a89eb09b50bf654987310ae61dec5474183952609cc1a187f7151e1cc42b9877a810b3b0c44d8a931142227c32f8795151228443c8879711162d1439a895d03060ecc17e83b312ba3b0c549865f151a06340e184b90f2a2a2423287910f2e0ab415d82bd09120aa454a89d30cd22c6450789f113d6145c0a986f71432150c0428a9502f202542b084dd0686) (ReplayFast.packedGroup 6 0x54437b88808f8f03a4392468b95121f1c04c868a8abf1aec25c890e821f043c2af47bb895209cc41b83a1050e0a5c05345359532222c29a47af93f606f2316c7870c591e9613c85568f3f2934411421f8a5a293410f478d936224623c0c61d11510e1e4e987bf070d1aae29684e50a7517765478a2f0dd507160e280aa889f1aac713411784fe113c08b45d38ba617744568dce8edf338c4d844c98ede309c07b87e10f3613223bcc2c10f6d0836106821102211dbe5478a930ef60bf2266c25d09991a0618e87168b8717dc4a28680875b1dec2f18a330511052e433886502960eb42e147598eb22a5236fca950e8610ec36f476d85760af4233411380b60f04089475985961b7e47786de8eaf0c740a1467d951a05bc3ab446788ce189c33e4753996a24423a5c70f074e26723a0cd25123113262648d2511ed1c8e3cb86a08e2f1ad44fb43d782ee0b7c2ae81531516057c1eb40198032006c00a85130a790b6617782d8820b2a2408281188e03144c54c896707011bce549879508a9197670288fd0cb91bb66838d1c8dcf26ac4d68aa48dcb370c263891e8cbb19dc486459d8bc619721f9c3f30b391206525848085a3169416845538aa62a622cec77b0b39001e7138e2906a6001c47d46d782aa1efc26b46cb82023812360c77b0ac51afe54887950bee1b1235eca8d00b62a340b584c103791abe54c852506b919363268a988d5723ec71446a387b615aa049c52d01251a460ae84128b3b177c32d44bf89321bb222ec4a106490e0628d851306490b6e54a83b1007e185213dc499097a124a029ca8d03ca014a132c2cd0aa5082e132827a83df1c1c671859904ba0e042648a8f0b3a082c46e82db000a07ba22bc1c3048e12fc5444105820a115c22e874a8247372c48681231bb1165e6718a8f1a06165c67d862f8d5a1e6a316ceab0c0624aa0caca8d032a01541ec423d8a8208f20ddca89128a06ea308c31d0c210d864b48360834718b431981a30c5d010e021868b80c6088233eca8f19c61a2a326c95d0c99153e2a78a968cf314a400180aa8ce3265c5494669951e28942f18582848709c422782428c13182454c46618cc20b2a331c2a30f191826304864d94460c92312c3fd0cd1158604680950ac1173615e82bb0b9a182a311c3cb0189181e28d85130f8917564f589f30d4117360b5824880670af401945a387760e6c4414563951e177c38b42d190d20b42124c1530492158a1ebc26b07ad150e28d84d50a85162643486ae8b0f2a340c5824700aa14522c0ca990a260f7c17941678a4a0f7c0b34577879a12644da45718de61b022b7ce051c4217e42fd860113d219e22b5c96713e226f22b3c96713e226f22a9ca490a75048e486812310e2375a200c33703ff07fc719433990060ce21e4ca990792100229ec3df018b056c1ea80c48a57126c1e54505952a0aa43f144fd951a12e438044d7952a28242b34495951605740f081c6805f00bc0a9448995320c341ff4075831a1bb2037c07500de104a0f8c0bf0e763262022ca95008a07c20d3c1a7152912064ad88cc88ef14f4547420b84ee082a231c3c104be1f4c17b427784ee253a22cc27713c5038e07080e2888f266c546440b8d7e2a4a144c0e90511101e06b893287e306143cf40ff927203fa0a5c14b0cc50f664c38a8c87a7277c54443c793aa2a3209dc7bb1529047608e813a876b221c48a41bb83762a221d4c5d515250e3e1da850486d71e544144361911223921afc88b11d105b61fb81fb02d90d7654c835f09f90c9654c8543168a14ca05cca15153102261928088811702e4045423d847a26da19fca91067e162219ac1c30ce10cce15b869085fb23b454942f1943e251a11fc3f5047d0b0644686e485370ecc1e340ab8156389a143ca950742189210dc54905520672109c015002207ba107ca930ef623b2100c51b092a2c2c44241f7850e0b020ebce8d11b5073625083348097012c54a41c989b237f42d441c582f614a20dac8f1126e0daa08bc44715c6110a033c2b513ed00e67618a8d1516019c25e80391522045c54789fe822f2a24123805b02de1fa203dc3e5040d019e5498b45007201ec44d888b11421cd444f8a8f00ce2a2a05ac05d05d1019e5488a8d02de2a546d68ec3016a019c0e1865e80cf019c5488ec3151a0634174805d0fee06dc3f6406780ce257451185430a920fbc2848643112d019e5488ec3151a0634174805d03c2079426387f31b8638f424d83dd109e05e403389f10d620b2c2e781550fd9019e54681e51d86126c0f083dd109e3a34548818d05d2078c65681e9040233ec0da852b0a42045c6078a0f04ba25ac6798729037e018413581c5151a14ac29081bf0a82225c305808d03920cbc0338d0e839337f46568a8d03d2080400585cb0ba217841b38c990e7632d44888ea10f420cb429585210a4a384477785e70bf6180408b8c0f04ba1e6c40a82570f1e373c6f288d71c3e38d43da87871d563aec43985db1d2a0cdc7188e1b1c0a24346e58db71a4a23da0e2c7e706a20cbc046815300aa27fc54441b587ba12e4222818300760cbc0b98547112e0d8c0da41bf87460e6c3f3403b80be00ec110418380ce0124110417387460e6c339411789360e94048832f06a21f9c11e81be81ff097c4a283d9110503161388550816f205c165881301fd))) (q (ReplayFast.packedGroup 6 0x35c3f78a970b6a1f5444f80010a262a541f78549151a01f4165870b1522114c44b8a8a80fb2a342898a9707de15240a08827074a01f407f856d020621742968a9100ba0f4422983b903f6115c32d41418a262a3c549877b05362a341f78549030a184c54481410d5a2a4214dca930ef615ca0a0ca97152a293438581030716058412f829b013a000c2c6811909d21a6c1e6865308d206a4032856482432a5c3ea889f09262a543f789730af1036e2498a9502422a5a06bc493152a1fbc54b85b50faa227c00080d70282280c06d86db1402146c54b8a8d09722a3c18e817b15260fbc2a488b707de152422988b4916f2a4410a874315122a2c44b818d139e182c36a85170a7a01844d788b682832a5c44f83ef0a9222fc0a0831d0a262a343b88a9108a622d245fc493152a1fbc54b87d5113e25cc2bc46ad8d5a142245bc08d06c60d140328118916b225c54546dd952e251436e4841899a24044498dc311ce053c131449389320fbc4758493151606345464813952a144c1d088128d5b06543134443923a1ab221fc43f161e110a32dc5491339193e2c185370c9e196a2dac7bf0b6915f62be88430b091b2615486c8893f127c249479d90821e72456ca9505520b6a3bbca99113e1c322f2c76b1112179236aca8d08ca07940e186d503b1143e30987770a1d0d463f381bf06a20d1a454c47b02021e3c7028ea113d92236113878f111322b46e5405195120f0402848878d762a34123816f009e1eba12ec25d119e32b4266426f878609ba3d7c7af15191a666718a8f107a1a642708cfb12010d3e1a7861e910b1c3c4428a8f041d22160448a889107009c49f488184e6144c4134341868a2c0c1a0487392221be407b4861861a154a2ccc9010df2166242fc6bb097a2712412c5cd0e51205626689008e7f2244328873e8ff7340c47047e98a92182207bc0f7119e32b418147cd8b26240c3f48c968f1b309c31245c78b8e1e323e3c5c10b9a17243b288608f7717042e685c90e52218236fc7450dbd1e3e6f388d68f0b379c48b45e59bce17923a7cde5122d174e3e685d28e0f1f346e847038f1e174a12bcd1b04ad1a6668d88f683e307c4679400b83e2002a05fc0bf19e1173605f8cf28b8302fc00545998e0e16622c9c70719dd097612e85928ae309742e040f781ee164a229caff08a515963c2856485b32a5414f82d9072912fe0c685cc85431eec54a426584ca2a6213dc2a104f511de1ee84be81b7036c2b8427784ee11da0f0c96903c10e6614f8398827704ec54a411382262a2203cc0791531055e0c481568b1f22342c74387870e2a520a4c699029105460a88a8c86c31fec1b0411d823a2a42366c0e10f8d1ab63f88702839f1ab43098c2701ee170405f8d2512d61d3c67981cf0ede2462356c77b0a4d120669281f1152233e424086ad039e25ac366479b836607c442f8815104a1e6a317c1f103661d3c69281cf1232217c31788148c33228430c478d8b921e32430c919039d1e363c681ce8d9b1b3448c485f99e61ca241fc0f70b81209607b8c2706d520566798cef114d20361f780748ecb2a4467c84e10dd91d3e0058cf30b911c46186870c8d9b33cc68386cc8dd32a4c312c795107d120667c8a910016172c2e484e119ca33c21fbc17702d606241fb83db0abe22fa23ac45300e911ce1078a8e82af05ac0ab443788e611d20f9c1f31529101e6e18dcb0d05075e74685e90bf61a540eb433195120f0440642238aa22a2a0f0c8030ec902e632f882513e2185c30d82cd030a088c30e8613164e078406489bd152e2a2421b89c9063a1d3c54a8a8b0902124424183cd07ca1c4405c81c308ca0cc40bc862286631f74421805d10b6204416584070661114e321850881731f7416686e908a602e2240c9f1059a03244e489bd15160f341f28075151910de0c282230c3a184c30b861b164e07844f88a890c4a205454a821b121d07864f88a970fba0b34544854909ea13cc27784d50ad610cc3518503055a0f340bb8a950a72070c0f082cd152e222c3b48a8e83c325dc1d0881309022a2c5488a8d152a0e8449f816f020e02640dc862b04ce021c21b81e103a9209641285490c3a184c54483c10c2e186c166818510522a544f8850290872a340e1817113f920d61f086b490530a7c4bb48258cce0ab415a856a904706a44214207840e2a2a40ac1850191204e54a8273063a029a388c9670fed11d63888474901b2a2402d874c8ab3156454a44cf825a04cc2678460901705640e345b19d1a3a5436c85b9065616c40c04249876624141c9418f831e092220cc04f0235088e5248a9680ff004c0ae841900fe088a172c2e5151919f654684c102de19f4123805b13f51aa654682470d51101e06d830d080d07fe6fe85ab03fd03ee54a858d01f6194a3f4c1e915191a0e341890c8fc32a343f3818d03b10e661d383988cfb2a3402d84c10cf91f4e54986670ef615ca140c28110011bde54c88a113e904ee494813a8a9729242a5435586aa000c37040b985fe057c2ae8155061a1b6c20e851b0a2602e233bc2ad056a0aa454a82cb0cfe2a5a2b2c347068a0ecc13c856486ab0edc54b414b9522052c4128306869f0d541a787e689270aa42a4849282a3063400d8017002612e44ee414f987a30ec09686970ced05361568909072905260a7814d0292) (q (ReplayFast.packedGroup 6 0x108629a8dfd06ce3bbc29a81d71bfa089a007c00f001a1c3c0cd43f784f209cc26b439989721b02182c03102210b7e30e849285bb0cc441a42a38f6e0a8c2ec42d7830a15ca12bc9d307fa26fa128c25706f9008654b80211532193454a877b04e60e84128879515122a2c254802b054215cc30d87310e220c9416782010352057c2bf82c58e361572150c321063e0a5c3038631106d0a4e3718392850f0184311427d80ca0cba128c77b05fa09440108a97038601745458a9102de1ebc35d8a8915322a54015864d0952099c3bd85730e620c941c089bd144a080415682a102b210c431884bb005a0aca133c48f05d1098628284b30fc5094654a8a9700421dec02e83a91516098454881c3005605bc3d786bb09720942130c2fd1511094654c864d09521dec2b98731064a26f410082ad02b2066a127ca9907fe259c39a839702630aa42594023888209f2010c02102622a2c54b802304a21e540e1877b00ba093a12bc61f0a2e0c52128c77b0bc60ce43e0893c849f2a5425483df04e6144c3aa83a10a8a14fc583834f0a3e03241be838506ea0a9439c802712c904c6011805d00422a2c54a84a907be1e540e182730a26093c0af825105420e141ef8a950952224428983a10a8a14fc58380a905420dd409881d084a316cc275871f0e3a22ec459854e849b338c4d84237878220a2116c2a50c55021e0af883a804701740e1823708ee00840118a8b0ef62a541d08a9102de1ebc25886bb0a8a14fc58385250bfe249c2b982fd121e010c30d861715120ab41fb891312ee06e41e683bb07ea099c3158261010e0b5c211861f0a2a067c11684ca84830e7449e42378046090423b802100461dec583823684832a5c19c839d127908de54a83a10a3e06a44aa84331312262c29b40c9952a0e8413980a903ea01fe3f1878905b9008e5488021152a070c3bd805d02de2a2c3d780230bc601162548273107600940af88b30a6d008e5838a9107c22a5401183a10f461c3c441851e80872a24548809900860da2011ca9507422c1c0fa851f015209cc2548813050e0b7401184ed09be0fac052802700fe056a010ca95008a03243ca8a89004211dc3bd8a8b046e00840648045152a1e54544819d15160ab454b877b00ba288c497889f0abe210c16f8670846f067415681c300ba243c2af884d108e1ebc0b5870f046e178c0cc871f0e3a153211bc31d07420f7c28f802d1131032602e81c300422a44545877b02de1ebc2af85ff019108d667d8d030ade095a0dec523078a0932054c2730a260182051c1b90352028a022c61d0ef615ca010ca95038601141398513037a1e545448235033a0e8418e82a503ea018428f83df151612a42a888370ca21cfc054870f0a2e00f4016802700420b5211ac77b0c3a15ca0dec3df037908861d8808f0a3d06f654880450a262a5454582a1063a1e8c28440818a160c12022cdaf195a002c33a883f196a21cc0f885c9037a2a2c69282750ef62a5c2f180810cae062c11a876512321c0c54a87951512062416282511de233e40f484e11c7a136474684771d863844671823719da109c6db87070bca179c2fd82411c3e38d43da878705263a5419b8e311c3632640228303044224046e1889302462252120c74f121a06746e5829f1b8502061ef877b01020bf45444081952206f42f18a9503861dec02e816f151612a40c4818b0f5e06e41948269010209021c6cdb70b39088654485e30ef60a7c1cc838d0f020c3c32a41bd863a0f7c5458221152a12a40e1805d04a209cc28981431122108421581bc84a32a5c3bd87a712ea25cc33842358e420ca41ef85a70b05088654581c300ba2a4454a877b06fa0884194802b05fa2a22110c1e5152205bc29283df152a12a42f181c30ef6169c29b858302be094430f8235044202642398a88846f375c6ec8875103621c443b823709cd1b0621c81bc858f221416344778a920fa454a82a908ed0d3e139851303ea01841a744579206115a33acc270cea3092356c2270b3a142c6db8dc3105236b232dc5cf02c104c654483d5026204ba316c16f09821eba2f9c8970e26182a2dac18d0ad503ae40889c2808b03ac022459d8e0e223211cc929047115e616f84b91085015e02b832e8adf338c48045659bfa15ba221c6c7088503c64f88798808b03c402243ed87da20da03cca9912ae01e20fac2730a260d2a022c1f50089147e1398513068513a625482730a26093c411834289670ab44f889bc846f1e5c3c885f283df309c07b8ce319da340c5478a8903de25e4099823688332a2404c811f06d1005600a801315120a9c05e8418892b1fbc2da44939136110a17ac4a9079a0bd454a44759522091c49d4305844e0c143c744579a061a621e8ce1f0bd238d42fd87b50c590ee6291851d15450b8613982e08717384c70d43559a4a2a3454581e90366240c2cb869885670acc54842bd9516126c24a429b93e2201213dc76519ca26c211cc77b0b39087628988c0842f085c10e811082831b04547412187ca09ea06dc80702a9035e548851f047101f630588968053124c54a87ef152e227c3ea85b501ae0c7406d812104f201f45468a8b0a260fbc2a4849b0a56273c2a8889708ea0d5415e860b15220d141a58029005a023436e83a307360d8c2598523025d01f62498a9502421ee413c80db063a) (ReplayFast.packedGroup 6 0x842a0800b1532070c3bd805d0bfe0bf42b9861b0c2e1fa402b8a8b031a126c02181e303ca12e41ee88a510861cc417f84250e21015e01a802100ba2a440e18266808712e416940218042002c54c82f1152e19343f98ec305be38f477784c71c2232b433a883f196a21cc0f8856b008613843c887970f5a37f454581e900ae33e43b281030e62349431789bd0396326448c844f060623cc03241038ef615ca032c32d1d1a214c6e185e106ce179c2fd86f50f0e1ed471a8e1f044e142c4bc8ce31201015e545800b153200843bd81c300ba05bc3d786bb0a061cc42b9404380162a64010877b03860174548816f15161ebc35d85030e6215ca005c0350a9200843bd87f30016274c02140459156260c26b40438ae626fc30d861707f9002e33a8cad107e32d443981f1006a2a5c0108b0700861dec2b986170c3601143d4824d00161724692891905063bc42aa84d90bc60d8c75083a91c7a17fc1968e8d0f2e1e443ca84e1151607a43f98ec3098e384402e805719f2019467c832d1d1a131c65688531b8632642f083031206048a032c5031382273464c82e70606240c21385d300ca212c42881031166042429b40659b8601920dec3a1069d048e21380658a161dac2f385fb0c021bec75d8eab0f0e1ed471a84311c3d015e397872d0e4216042c1820d117622cc4bd4045804200d43bd8a970ae6186c30b83631d420ea471e85ff065a3a34021879515121e5c3c884e1151607a469287f31d86131c7088cad0cea20fc65a887303e201746fe80571bfa1dec2b9861b0c2e0d8c75083a91c7a17fc1ef87951a4a2c1c76184c7195a002c41f8cb510e607c42e481c30c5a05bc3908dc30f5e048c35d8dad0a060bd413a873119321e6c2f08581060624641b3835504220834437836906ca01140df40578eca1f1c48c8057195a07c43b28919107e1f1c67c8ea1065a3a3476184c713d6214c6e185e106ce019441f87c70bc20d9c0f88765123233e47508e8d1d860bc42278c990bce0c0c2fd89030c02109c28582271c3e38d43da87871d563aec2dc832b09260602032cef119320c0c48184270a16089c23b89ec80af140c4e08731139a275c64c8ef1089e0c0c48184270ba60d9c2f385fb0c021bec75d8eab0f0e1ed471a8e1f044e1ab428583c11b85011603280568087008454587f303860174548816f0f5e1aec48781bd1d42008401a8a970cea01740e18a8b1c220cb47468a9102de1ebc35d83df098e3494656883f196a21cc3dd862d1b86178441289190a4a2c1c761877b0bfe15cc4b683a90a060bd402187311c7a3264778830306aa142c3b581bf0bc613642f385fb0c021bec75d8eab0f0e1ed471a8e1f0e9e243402286fe837f3bc41968e8d02de1ebc3168dc31bfa00642c082270c3e07f44f6837d1c0a1ce4486826b1b9620cc6db8423045a36b20dec1c300422a2c02e8a9102de1ebc35d87f301e20442091c3a109d1044649e89690a0502be1ce81390cc5023621c84350f5d00d654581e90042131c7088cad001619d441f8cb510e607c42e481c30ef601740468a991de20c74182818d006a12e438982e907de0df44e987af03a62a4467c876503ca13843ca80ab151232640de83031206340c4708283075238f410d8dad0e0606fc15a82bb0c16370c28b886f0526338c2b1876b0eda00c448085e71b6e34941b481111126372c09180af03e61e142868e071c3e141c4f38e1b073210ac3da8e311d423acc14883370c0211ac2d785a91bfa0eb419341bf89722a640de81e703c60fbc18e880d072e12741cd83b90a1a141a01aca8b060a06340468a99063a070c02e833d10da0f9424d837315221e5454484b90be60df433d85230f5e00d401881bf0856044417f86e3035a129a210c27d11790d76548816f037200ac007430580420c144e987f30ef626fc4b0895f0e6615ca149ca99063a0d7427f851d0a2206fc1494305811a2a641ef805d03862a2c18280210fe6023454c8513063a0f2430d861706c6108430984c10cce1ebc035827c8843370c692861d1c7a3b0c77881e9098e384454b8cad0cea20fc65a887303e2141c4608a9119f21d943e384e10f221e5c3a085e1084227344eb8c990992113c18184468843070c02e89c1098620e43d783f70841111e285876b03ae10c6239874e884310ac2a8436393e224c2182c77b0ae509f654483c10d6a031c18241478fe622c2046c08d07ba0fe46928a9700420b7c71e8a8b03d2131c7088675195a20fc65a88730386017476184330a060bc464c879b0c5e27344e986bb028e27c4429830312321ebc6e1890302de0f7c2f084271522142c3c88a4d089e1082046c4310c262a2430b861b15162a5c02e8363031a111c13e849b031a184c54486170c3606140e184b9112e17cc1748465063e1cc454883810f52023431143638862349430b861b152e008416f8e3d151607a42638e110cea32b441f8cb510e6070c02e8ec30fe60bc439882570ad6140c0e58e8d19321e6c3178ea10d76051c429830312320cb43d78dc3120605bc2f08a9119f2109c27087910f52142c2278dfd0ed6089c2f38e1f0bf638d430087b50f0e3aac75d85b90656124c12d427d937615e4186408d8ea20254046836304fa0da2249c8f90b6e176c74a83371c62386c23bce0508e724346e58db90ade224a218c77b0ae5))))) (q (q (q (ReplayFast.packedGroup 6 0xcac0c088f90b6e176c74a83371c6211ec22741b180ae3264264820f0e762a441ef8d2507c20cb475084c70fe6370c71e8a89184e17641ae80f71c220b946d687bb07e621ac4348db70bc20ae443780770bca1b9470f81c50bce381471a85fb1c361ed43008e310f0e0cdc7558e951d76176c4b7418b84d6189a0c4c5c10b9a172471e847309920fcc6d682830e06075a0bfc0ef0a9905b61f6870e80e70ca40398411152a2a2c0b682ad007e0fec30a416d865201cc4f8890e80e701cc54b83390481030e0f489031a4a109a039c3a900e625844af893c81830fd41404073865206c454b83290c9a2a2c0bf8073053a0a7c01f8a91098203044e9843281830624060864901861ce4400816d05da0be40c581f883632a544e98432831706c41d74189807e0c741d282d9079a10ca0bfc329031601cc545839900e62a5c194864d02fe2a2c14f803f074a274c1a781bb030a20a4177818883172a544e98432831312a4170417f80e62a5c194864d063a02f44fb8237055a2a544e989be80e72a5c3268a8b00e614fc2a2817f152a0c7416d84a9044206f4152870f0e72202a0bfc32913a61fcc4df4073952e1934545807302fe2a541f085c305b505fe0bf8a970c9a01cc54a83a5063a2a440c483930d1a2a2c1c783c501a105fe544855e81a30a9418e8513044206f439c847680e701cc54b83290c9a051c292875680e7034419488ab13e627ac35d8a91031201ca041c3030f1901ce54b83290c9a0c745488147099237f464c873b036617343b28741088e17042e482830ba60d9c7088e1f0bf23bc471e8a8b1d861a342398dad1b6e1b9470289e71c361ed4148828d066e38c422582af1c22326439d85c1036617342e48dfd1d863bc423984c90e8236b414185d3088e36dc1b38e1f0dca17e470289e71c361ed4148828d066e38c47138e290f420d5c0bf80e1000619e41ea89dd030e01cc21f818b010607b40fb82be855f0abc544444b8eea1df4227417f9c52389c37583b681a32a5c3268a2301a214943ab40d1865222ac35d89eb13e613246fe81b319321cec2e687650e82111c2e085c90506174c1b38a970c9a0c742648a231de228bc71e83a507be1d5c4c6867b1c22387c2fc817f0a3e11cc34680d082ff2a5c194864d0a462a2c1d587f313a637f47618dad1b6e1b9470289e71c361ed4148828d066e38c47138e290f42001c1ab861f0946112c0bf886b09ad06261f8877a82d706240b581d88bb3097c49c898089972a546d684ca8b870c7415282210e950ca654b83290a9219322c4c5890d1d0ca61948a9707ca1932194ca970c9a2a2c2e18525112e190c30840978652025a2e1ca970b86152432645359532293429a45c38b862a24548859e8b872a5c54883a5017a0ea42ec85c305522a5415689d30ef618fc32286df033117661cb84d1064227d22e1c77b0ae5169e5488a57037e19822d2cdb70dca38122cec91d0eb1162e692842688db11b42c54125952205bc09245838c420a040a940798a9201e22bcca970fe60bc432f847b0016130c35844b7952e2a44526849b031a1dec25e82b507ba12dc2b285430082261416b83150c45159639885728ac71dec2b9455f8ef61f6c548454d8e6218640db445d8fe6072c22e40098f2e002228ec29f12950abe6fe8ef11c0a38844f385f90f6a25245488795152e17dc54c81431c2214b41578e1b0d7e1d2428e8e308a97169434285c28a3b061c33c4473854a2a2c254827307422a6418e8a8b0a260f7c44c851f015200b4387873902b211cc20f4515952233e427087fa81df1dec3f6800b01dd033630b80cc8a2312a43f5883a8a1b016431645078ef615ca172c6b110ba1f5c172442b9d1a3bc47038e211c6a1ed43c386fd1d2a0cdc2158e308a0b240c453891903ae338c11641d7898e370c437876b1d420cb47468ef11b6e1b94259856509b238440eb421d95320c7410e44ff8c6e18d41c34403825a04cc29e4243944a04e20f7c4b103dd068e3ca81a2831f090c0ad409787ba2a2c0c6816f0c4e14240c780970805139e2cd8100857336b454a8dc3098e0ae2265cdb70dc9130e3cb83068257184c072812a879f257c1e744b38e9e22243c244b1987a1a6c61d413b952a24a409d865887a3174c223836707a1111e6e1850b088d12b63a48186894f0ab43f982da805f1ad4017449f865a3a346e18ec30ba6142c2238367123512766dc8dcb0d05124e3af820488f71dd44a84477951612a40158273054a071c413892088e7183c1ea44719a221b34687446b81be038435240118022004c3ce44579532255c2a54447844e1d7c1c644358dee1822218c9031a4a109a215ce111c3510966d6804b08f61e121acc7e70a1a187c0488359068d0fce2e6876f0e810e3e256838e87731ed4778847087631acc2ae4097812e187a1cec25502050e6654a803f076209cc16d8af9115d0bd625c83ef05e90d3e4228853138d03be0778772860b0f7c30842f5831a127a173c05d0d761eba09dc13b0f7a1cca169c29f0ccd0a4e54c8a4910550936512888b118908d62648db6845b0e0c34c41238fe6048a106c8930d9506fe5488a570c6504ae07383f28247159c54c410982560462081ccfb08ad01ee199832880cb0f843a6815280af002c32f4043806a13844704035920608d2010c2b50a9201ea005c035152e) (q (ReplayFast.packedGroup 6 0x1d6c0668449154606dc4e6817d13de1da204bc07301122a2c01985451c2215247618b071a4a131c6e1832d1d42309c41f8a89152e005426c8e3d1d1a3bc467180bf193203dc4d885c71232178404b83e1075602f41d38885072a0eec254852507be05bc332824704e61e4c05681e30476094c11885b2812f36b4437876b0bce17ec30086fb1d763aac3c387b51c6a387c3a782350dc900ce545808902de14941ef8a89017a00cc6e184c701122a2c6928a8900e60f8408f8dad184e20fc2e08a97002a06cc2e685c904ea17847088c99075607a429283df02de19941968ea1017a136471e8e8d1d8605ac67d8729123221bc3b585e70bf618046568303020636dc37284b31c3e38d43da87871d563aec2dc832b030223e42db85db1d2a0cdc7188e1b1c0e07cc18e8981073e0f1467182fb0b4100ce01984b9112e266404f82bb012d047e05e802b058d0226545808900422a5c00a811f152203bc160836281130054548811f011215243f980f1152e03bc3bc4089823e2a24044411f823e36b467c8c27107e170454884e10b962a5c00a84d91c7a01cc7468ea1065a05b42a48ec31a4a09d45458c99036607a42e6876512321c0c04884271b6e1c1c2f2817f152e1e9c0a9417f9de205fc2f485fb0c021bec75d8eab0f0e1ed471a8e111c3d05fe6d68db70e0e07a46928a9109c233e461384251126338c08d40918122240a0b6c11f1b5a33e4613883f0b822a4427085cb1516326407b85cd0eca17440b680211b86131c2f08d25123221bc3b58073152e005426c8e3d1d1a38442f385fb19c63a84039832d1b5a2a2c0108dc3184e20fc64c80f70b9a1d94692891910de07a454884e119f22a5c00a84d91c7a3a34676811b0b16224c6db81f3009610947038e1f1c3638d471887b5066e116c77887a70e62158a0b6ca89017a19ac08f80151c7a338c67c8c27107e170454884e10b9636b464c80f70b9a1d942e884c71b8617847618073152e33b428a858b03ae1e9c0a9416b9a4a3b0c41f80f70b9a38f454b80ef058232b43d483030a09054e0bf8a9680471304011411f95222a2454b80151516047c0b58549160e1fcc078801500e612a4289827307da00ac54b83df106610bc134815302ea03bc3db416b87220c743ee89f10fe602f4364848b01e2097c33f881f103225f208fca89151634946138c9901ee338c67684271522138467c81e90236224c6dc883f0b9a26c448c83911b86142c24e84b3002a38f417a8e111d4201cc1968e8d098e073c6e185e1184e20fc64c80f70b9a338c4d8891919da109c285876b152e13642f485fb0c023b0c5458e1f1c6a1ed43c38eab1d761bec778851082372404048ccad060501d624d860b00e900560398015063a2a544408a8b00932a54139851305b612a40b64015802a1dec17e401580e60c7400a8a89078201241c887f30a260f7c2608a8b0032187c0b58681104e141c13c86410c8a15642ab83cd0786188c184807680932a2405e811f01220464024870882230ae40c54015802a2a5c3bd81110c262694005845482230054544808913e21fcc2a487990221022e544811b023201742314089863a0e9454b85d900ae0b241cb4055928a0b445488a570345005600a86130ef615ca00ac08b002a01547088cfb15120224123816f0a4a01cc54583e1184e20fc3bd8d250a923b0c0f483df1d42144c7468a97195a030c65a89110b9a1ca43dd891919320c0c081818909ea15cc0238731018a221c28141899bfa131c6e185e106ce0cb471e8ef103120f44238867880ab2a2c00a8cad151201cc00c851307be022c1f0808901860a9c2a480ef048e1dec6928ec31d420c741d28dfd152e197c3908c990f3613a404189191b5a0ae40d884f50a9a10cc28183cd110e01520d8c4c71b8618bc2f08367065a38f47468ef106aa062e2d289ec811700546928c27107e2a2c0f48a91195a32d448885cd0eca24646fe84c71b8612042f083670a9203bc2708cf9151202f43bd8ec300e600641ef8ea10fe6144c18e8e8d152e197c23d857303861e5c31c86450c7e3264041818909ea2934178854d039610cc28183cd0d760f0c1538055000601dc027886b03a20da442184db04be02742c2856911e219b202ac157151202f41d28623050e0244045826b0e12054c024805506d10626692832d1bfa38f47788355088e27b470286e51b7215bc44940c382ba161c228841702a500564ff83a5063a1dec0398513002a0f7c545889708a62a441f8839309c233e417a8dad0922120c24d8019075607a41968ea1098e370c6fe8e3d1d1a2a24613839f078a20fc70883591a4a120465681d90bc232d40b88367122207c43b289190572387c2fc85fb1932071c041815f0186338c6db89010dca224c70281f313ce07fc3da833708b63bc42b280290ac603462ae8732802b01cc5458dfd1d1a2a5c76181b10ef601cc545801907be144c18e83a507e20344284859f040608445448187002a0a9c062811b00c201540c540d18c4a33e42708c27107e17042e583a51512384418e877b07e20e4c1e284d100e603bc7618a8b075607a41968ea1098e1fcc6e18dfd1c7a3a3454b8c9901a203dc6d685cd0dda06242e882f10a9a00242f081cb195a0d9c1818903018614546db84470dca387c70285f913ce386c2fd87b50c021e1c7558ebb0b72) (ReplayFast.packedGroup 6 0x62e33c869e82d7370c265816a815b3aec70d80ad0e6e096c74a818a82d73a8470880510d3e1ed41488e051c3605aa05dc74f017612ca0f5c76b0bca02ee26380ba82d71cdc491832d0c0205aa0a9ce8d02a503ce74680f2823717ec08d40b38f2e02ca0e8c4b30d2a05fa0e7c5fb0f6a05fe7468ea1065a05fa0e3c4a904dd07060e18538802b00543bd86a68317176c0c5414d9c22036a08bc0cd022d03ce07986d90b72027c0a68180837b1be43a941bb813e06020d9ce110363037470d85fb01de18043da868683471874221418b88fe027a0a9ce9502a506262f3869f0bf60ee20b5c0b11d7605ac12d4111832204420bfc0f70d0d05b675d818102d716e404f411b8d3e046a0aec43d0179054e74680f30db216e404f825b029b0cac19680f6824f370c2f0875f0e05047e7138e2901560d6c1a981ea81b7037470d85fb01b6046e30087b5019a064408bc18102233aec08841138bf61ed43008191019a3aec12d81118b7202f2082c2850c0503fe1428eac81ef1e1c30140f38f0e3ab2077ce211c6d037670f85ee81b7387c71b40d98b82172a06bc5c10b91033677785ba817b3bbc2ca40b19de216ea056cef10b7d027e7788594812f0e2406d40958e222a62047c68b152102264308a988107020c54940818eae2a6203dc62d151901de511820080e7008c22f40678a1e2a4a028c081088d008e12e8592802b00543bd82fc802b005454c8a97151202f40118a4912ce0ffc3fc83a500a20f04033814d13e226f2028c015152e2a640118967074a29243fc8073070201ec5448247017a27c43ee8a8b1342129c2b380890b6a22b407f867f057a21ac03b815b04e211a2011c07b1512091c05e816f1516008c028833107a61304089833307aa18c42228117041222e2011c02315122a2c03b808f00f6221c54b84a70cbe024600586b0811f0c6420740239516023c011807b002a01cc11e8a990ef60f74295849b09722a24125816f048e02f454b85650702213c4858099077617f429087e0811f005454c8a97011e222c46f82e30ef625cc338408f951607a40118073065a3a8461380151dde38f47468dfd01222a5c5458a8904e600ac0478d25184e20fc0118a8b03d201cc00a8eef195a32d44888825123212a40e78dfd1c7a0f2c0558e11093e040c1818c9881232a542638dad1d86370c41f8d25195a18bc64c81b30bc20c0c4128367006a040c088408f87f218c41c0831f104d0226485841904be2762011c07b002a2a6454b8a4d01122a2405e805106620f4c1e0805b042e008c1fc83e30ff21c5a044cd25152e00543d684e100e6309c41f8eef1c7a024454a8daf039e2a2c0f488ad011217346718ced136224642cb883d1c22023a048c01515322a2c03d8073012202543bd8564812b126c1ee8a9715320c943bb8381143e286c3bd86710cbe1dec3f985650af211ec39584c3136615741fb880e812300546138a99151638f40a9883f153207a404485cd1932024445385c10b92349448c82830fe62a5c00487ad1bfa3bbc03983250396287c656847b0106113c7088355093d01ee2af8a97002a2a441d28a99149a2a2405e807b12ce0ffc3fc80970782019c0a6856a80f701ec04a8399151502567088094812f005454b8a9912ce29343fc88a31436287c3d683a500e6002404b847b060e1fcc09180ff0cfd025e54c896707fe228452687f90e022a5412782730c1a018413083d5083a104c243815f100e1a8a04aca97002a2a443d6807300f62a540e78daf184e20fc7778e3d1a4a2a2c0f488ad01121734671876519da2464213808f9d8637f438183671b860cb47508e8d088e127c6db89ed1c4e38a43d08dcb0cb901ee03d8015153201cc5458c99096e01cc7468e3d1a4a309c41f8015152207a404485cd0eca24645448091084e2a5c3d68dfd017a0f04199808f1b5a1f1c2e983671b6e1c1c19684e119f23bbc76188a91126338c08d408f84e612a4150851c80f7384400a8073151632647468e3d1a4a309c41f8a99152207a404485cd0eca246454b87ad1bfa024421387c7065a3a845448a4d1dde023c1ee84b90a56063403d83d100721c343e289b9143615e2047cd2503d22a645488c27107e022404884270b9a1d9448c87c7152e00243d68dfd1dde127c7138e2902a623d423d845c811324446568cb480f72a4433c80ab00cb1d0c36a4015802a083a024c7950c26152a01fc60d0aee20241c440339d7600ca00ac015151601cc03d801515122a2c03983df152a12a401f83ab074e02f418e8513130209cc0248891073e0f143d880ad011e0194339407b8a8a2c1c1ef8a95095200fc1d583a7151202f428982730c2a012444882d506ea023c082834d012a02c40974065847603ca019c5b91d2a0cac2ed86ce802b02245448247017a00542f5805b07820744198803315160b7403d8021066618a44f8887f00ca036406e820b054e187c0ae87f30bda070200ac0150066025c3f9854901e226d402b8a9706c21ccc3ee89f10fe61fb43588855102e0a8c0938238812f02240198015152e0d7c1ef821c80672a240448247017a0f7c292803300a217ac01140338112149403983df02de1994544801515160eac0198545012e13d40778511152e289444585550ef61fcc0b78525048e19a409c809f0e42197a04fc0d708ea1d7404e87630462))) (q (ReplayFast.packedGroup 6 0x15d43c8810d0e6613fc2bd411d952204d435b8a9513a61fcc3bd8289096a175c48783fd02aa27cc3df84d71322219408e87910dcd04ce06f8a9303262c1c0998a9709b22a3454981930a922a5406f8a8b03d205ec547802f04b20ea471e8dc3098e34946d68c0f0ae232b40de85cd01ae09d42f08ec315221d941d6820d0b3e24647468a89184e21bc3b585130806095470889030bce109c2fd8db709960742099c3df05e6146c09c40df83262c1c2c08207005e370c54a84c7032634946d68c0f0ae22a3465681bd0b9a035c13a85e11bfa0d9c547876512320ae4549854904b2144c548859f184e2a242708cf9152e0ea471e8ec3160e384406f8a8b193207a40b384271b6e338c09940e79d423a346078571151a32b40de85cd0eca246415c8a95098e370c6d680d704ea1784437876b0bf606c40bf8e050f6a132c34f8427041209543e640df952a131c6e18d251b5a303c2b881bd0b9a035c13a85e10eca2464437876b1bfa0ae406e8a910b3e309c3f98ec30822274c5458ea104c607a40d18e3d0502037c073852908c21a7c12a87b512060a4404f842702b90a0654a87f313a6098c3bd82cb0eb20fdc26b83b3125a24941a187bf131e260c4c681a908161c640e58722840f2a5401784c71b86064c6928dad181e15c45468cad037a173406b82750bc22a3c3b2891910de1dac5488a930a9209647618a9709b2081c1268e3d1d1a09c470885e70bf605fc3da869f0e9e132c2138167193109c63f980f10ef109663bd861b0fda002c12c426392c226fa126c40904e108362e78778840f18741da419387be2262017ca8b151e00bc4ff867d1511038e4f88930811b0d84204877b1252178c071812b0cb6064a017ca95005e2a3c0468a9308122a4454b82c10f5105963e1824c811b023454a802f152618741da8a96811b02341f28549056a081c546408d95162a3c54884811b5a34946078571151a32b40de85cd04f62464381859f1512016c0178a9715261dec761820d07be32640b281c1011a1c042804165951a13040f48571195a06f42e6827b12322a2402d8c271522136471e8e8d19f236b42668903084e36dc38385e503821ebc0b28e110bce17ec0bf87b50d3e10942cd85130805083619e820c84bb03f4399420d951e2a440eaca951526167c5458a89151a016c140402f805e0ad42a48a8f0fa5062e3f9882e82cf09746718cec803b2a2404d8561003a213a099cdfd1b5a2a5460784cd04c62404106402f805e2a4a080c69f1c361ed4148809e81831884357402f952e2a34547818b152a1dec16b802f1516083c544805b050100be1078a890782016c0e087511516040419882dd07c2144c3bd85730fa602e427780c102ce00bc062410183d22a445268cf90ef60b5c54a820f15120f0402d8965013a07043a88c270a263a347618dfd1b5a303c2b88d250ae60ea424080b9195a38f475081bd098200641ef832d0b9a09ec2be87af03aa24643a1816502663844381867904aa0d9c48184271b6e0e3434f87b501f2386c70281010b3632620c5ca8d1516062c547877b152a15cc30d861706c5098e06e8e8d01de09b46fe8c0f0f6a03cc74a826904c604b4104813308de05b47088e1a83170a142898e8d181e15c46718221017e0c74547877b1d8637f46d684c10b020f7c0ab831b15221d942808e110ba214b469286e912322a2465687030782016c28b81bd06ce33b4213838d01ba14e41d481c110860cd471e87af0b0a17ec0b28743031605fa142c31d0b022a545478a9106d62a2402d828193a61dec2b985390c36185c12b83fd10b2217c42187aa813f1cdc49186050162060404f85b9065a3aea138c7f30582095a137c7ff137d09a62d5840081df14bc07740dd9c2203720b6c5e90e6e17ec0b64261861e1d62108c7b50996084211ac4970469096e09981c684a70acc1f540d18a9e15b439387d501a1093e1d08297072909063cf8a9083db1a7c70281ec809b184c3ca804c847308e454c423d8d7e044211dc791098508e66fe8e05152e0b7c71e814c805f1ce4017411780a2045a0eac0c50c3e05944c281d4846b0e8c416423187821472110c0bf01ad07b670d81ec822f36dc34f8dcb0f6a2434483811683933a847468e071c3603bc3da81911d7616f42ed8e950e6e07244f041a58782145c0d2403381ee064401941178bd21cdc2fd8116842f3a543da80f28423241c07c41179d2a045a0a7cdc3093a24340a78436841704cc21b4209826612c40e2411781fe041408b42019b86124c13141df8552077a0d5ce8d13c23a5407f85b10b5e14a40e28471026606aa0ffce1101ba386c077811283f32a6444d883083e307c4394415d8996241a088c9450b1100461b38010819b142c0f540cb8bd224342fd8110817b2a442708cf91b5a33b42138db7071a17a448088930096381406587b5052218040668181017a16e475d819112463a3439b864d071504463008e05019a032c08840119b8638440088a9681b72a6444d89670aa500466db84471b96037406d85fb1c0a180448680cd002211ac0c081c502b904460c087b50221062e0c587b482db03dc74a80b101fe05b20fbc28f01f3064475d85b90bd21cdc2fd8e95020a3a9c07c41cf865a3a3475081b11c2613642f480cb039d07b674685e9051e09b40bf41d783ae2a5a0dec1bd04b9) (q (ReplayFast.packedGroup 6 0x1dec17e4091951a2a643bd836b15120f0402d808915322a341b58a8b149a1dec19281c105ae2594281809d0d761ebc0b882190b0a1314382800b0fda0b1438840898e6225d44b9861902aa1fb40058772803b2a4c54b8007003a2a6416f8a94803b2a540828a8d1526068c30d8617151e2a5c0038a99003a02241668325012a287c50d86c301222a345458a930346001c0658a8f152e007430b861b01122a6416680950d8612e40c2815d149a1fe41c08a8d031a091c1e3846507ba0654062856107ad024654b8a4d13e21fcc004865f02960242044ca95020a131c6e18c0f0ae22a3465681bd0b9a035c6d68a8b1526068c69282750bc2001c0658a8f152e007429a8dfd06ce064c54c8a4d0c26309c0c2818d03d2126c0ae8e3d1d42054419683dd0972055c17887310fe60c943fc83810082286c2d180ab018a197c11d812d0ac2002c35882550f9a01f44d988a70a8e15041fb8919050e15441b28ce30ce604a405e401d803a15042a380cb151e2a4c5468a97000e2a640d1861b0c2e36b471e81051b862a54263815d1516024c1328039080a37f46078571195a06f42e680d71a4a09d42f081f1123221bc3b58a91048e184c0c681e91d1a0cb425c84fd08ca38440f3811f1932037c08b401d952a04142638dc31b5a2a2c54981a301962a3c54b861b000e2a6430b8e3d02ba024c166808902ee0c9428d8a490ff22a443098185151a091c0c6849b02a20f741ec807513e20174231801c8127303c2b88a8d195a06f42e680d71a4a09d42f081f1123221bc3b58a91048e184c613818d03d22a5c54c8e8d02a20cb41ee84b902de11943988e11095e02ac192852d0126289429d8dfd0072031408b812d0739068e5478a930ef615ca0c9ca990e6203da0c0c36b151105765448a8f15261dec17e410582ba04140038a93151e2a2c0b28175830a0ad454687d31532063424d8a97149a0dac02d84bd0e62121c020898503a60c5450341658ef615ca0aeca93151e04141b58a88820b041454881118cfa2a2a082ca8f01ff083c54440f79532293401c853a81bf309c67d8c0f099a338c4808a9103de09da065c007152e193454740c7984e2a24109820a805f00bc0b040998bc62894327408b844e032a031c12b0221017e4f885a70fba216a017c5e305860592012c22d0da1001e545800707de009429285490c21009606f8a8f1526001c0178a9515222a5c0128a89042a0122012c31d151a12e40c6854902a2009400c8897097e031c2b0804102b5009654b877b092a15cc39980850cbd001e6078571151a32b40de85cd01ae07a45478a93152e037c3bd8a95005e131c6e18dad0fe603dc292816f01fe0f84012817b08e2041426a84f31a4a09d42f0820f1512309c123840304aa3264481807308b2229c4708db7099621bc2f284b30206026402389db01ce001c4d4806313e209ac28b808a800f2a3407f83df02de14943328ea1041e2a2429f854509e613541968e8d0fe60bc47618a9705be38f400480e71bfa017c7088e0501de386c3da80f91c4e38a41ad8007139a2702082c0f707be149430841038a7a221c4de87310ae5009654a8a8f005e037c5498a8d0fe62a5c3bd815d005e370c54a84c7181e15c45468cad037a173406b8dad01ee2a3c06f8a93020a349413a85e109aa13bc54b80ff00320f840b785251d860b7c71e81e91d4206045448c27048e32642668903114e2464437876b004a2a5401784c71b86303c2b88a8d195a06f42e680d71b5a03dc54780df1526041469282750bc207a40c08a891932133448188a7123221bc3b58c271d42151426a84ef152e0c7407f83e10a4a3b0c16f8e3d01ce37f415c8e1100be064c1e580c3079a1e2c0ba8376804b049402381030186384429e861f1b6e132c443804f0d5212cc1be81930e7237f43fa826b0049064e1968e8d0cf2100c34f84590421017e123816f0d76221c22283d5013208ac4ed805f045e05cc1a341818ef60bf2082c525060903fe3f988b081ef2a5454780df15262a3454b802f0fe62a444588e8d05be38f40738dc3098e36b46078571195a06f42e680d70eca17442f08dfd06ce07a407b8215184e05ec2898a89080609544818515057203742fd8cf901c20cb47618e111a4a109c64c84cb0b3638140f980ef1c3609a42d487b5020a338c0d540f7952a2a3c06f8a93151a2a5c01787f3152222c41968e8d1b86131c6d68c0f0ae232b40de85cd01ae1d942e885e101ce37f41b384e119f23b0c16f8e3d03d21dec692891919320ae426680dd120617ec21384cb1c0a03bc3da80f702ce07cc1348e9501fe1b642dc832b030223fc2ed80b901e2062c4f8861908aa02dc005887c82cf32b42668a8d03d2224c671890082bb02e40c589f108aa02dc0484133865a3b0c7508601039207cc2c88c9881cf102416087a880932a4452687f305e204ac3ca8049047a058412081b50ba9037e0c98b070b0204cc547802f15262a5c0c980df0a260cb46e18a95098e34946d68c0f0ae22a3465681bd0b9a035c13a85e11bfa0d9c3b2891905720374548859f184e2a242a48a8b04b20ea471e87f31d860f7c2808e110a5a043407387dd01e206fc4f880ed085a002c2fa855105ee055413c88d103c104365488743152a1fcc3bd89d3026a04744c6897f145228bc26b81cb138e21944f98aa50296) (ReplayFast.packedGroup 6 0x1d6400e84d7076618f413c87bf0e6605dc359860b05321b4a041c77b152a1d0c37585dd026a066451485d7060e1b5a00ec01d04c100a6547807b152600a405c877b0ae500a65458a95000e2a3c549807b151a13d40068a97152200a404187331a4a05dc3098c271512186c30b832d05be38f452684f909ba131c6d684e1181e15c467c80d9195a06f42e6827b0ba20fcc3818dc310de1dac18e877b0936225c0f4807502a21fcc07382f1001206dc3b6802d1bfa197c23d8ce309960ae400580851c0a3a3420182551202224c0f9803300721dc450d83070d6226cc4f583f7094210541a2893511ea057c06840838ef615ca03dca95001a2a3c5488a97152601ec5488a9715262a3c048861b086a3a340c9800d181e15c45468cad037a173413d8d25123214d46fe82b9152a131c6e18dad09c233e406c85d10bc20d9c54c82df1c7a020c70284cb084e338c676409195262a3c3bd857280f72a3454c8a4d0fe60bc445189f11436197c005823b0d6100ce7508dfd01ba03bc13485fb0f6a00ca036cea1065a18040c88e11015901ae2ef871480b72a3465680bc80b30824708869e80972a340f281dc804305e42ef818e803b2a543f8859c801b2a2c0068a93152e001c03d801d03fa07ec54a80210a922a3c204877b151a014c025836101c6035449e404b951a14342c1401d800e2a3c548859f15122a4c546805b152e003454a84090ef6016400e877902ee070413e401d9b5a01ec003802115262a3c5488a8d181e15c465681bd00b20adc15884671b6e13841f987071a4a00343bd859f0a9207542b9801d19f207a467189011126109402584810e06179430e8e3d1d862a2461384e309a613b427a8441039e381c64c8403129901660038a93151e1dec03d80211522167c2b98a89078213c44fc8a93000e0034547877b00f60084548859f0a9207542b981850a7e151454684d309da2a241e0839b067615443d88793025e091418a402180f6001c0108a93151e1dec33e8a890c2611540e1805880432a4c035861d1c7a003454b807b000e2a5403682b1056e022474684d9181e15c45478a9109c22a3465681bd07e6119c6d68db70e0e349467c80d904ea1c0c2f2801d03d2338c4808893084a17a42fd804b00423b0c3748a8900b6309c073840908560244106877902ee1b0c64c827d129a070c26784ad067d02461968e3d1d4238440c4406d9526199c035ca8f15221ba45448a8d00b62a4c3bd800708aa070c035827d00da1292035c007151e00345498a9700f62a443bd84550cae070c3748a89151a016c26087af00d6037c0d24089952a2a3c204877b0bc624a43e480fb146602ba03dc00d152e2a644458a8f15261dec46f87310a4d0036545800d0cfa2a4c547877b05fa2a22038c64d1d1a020a029c24706920f9a006ca8b15262a3c546800715221ba454483c100b61dec00685ff12ca00c418d8738801b00340038a93152a032c5478a971522024426984ed0dd202240388a89151a13041df80530822031403d831480e3022454681e91bfa303c2b88cad037a173406b8dad001a001c5498d2504ea09ec48c870306ce2a540658a8f152e2a443748a8900b6024429f854509c613b427a8c27022238f467c8ec31d4213041df837d00a602ac708807104aa10c46db804d1932139a038c1e3098230f461d812d026e187c13f807081132a4c547877b0381020e750832d029900360068a8a80f70c6c28b806d0d7900360448a93151e1dec003800d03fa07ec35a86670ae500360068117000e02245498a8f152201ec374865f06362a3402d831d038604140368420801b001c0448a93151e2a5c548811700f61ba400681c30d2605041e0831d0ef61cf412480ff026a1d0c20581990c760e1a00eca8f01063262006ca8d0982016c3d7806b04fa0694006801c80f72a24547820e80b32a3403d80590636189a044ca8b152a2a3c0658a93152e0224547820f1511045e1d48a8e82230ea45474105951a2a2402d81c3094a006412840138f422a5433c85290026163431183d5079a1e942a84101981e133464c40ff952a274c0d040cb9526032c2a4899f10922a3a06fc3230f95032e0658a8f022203fa065ca8b15262a3c548836b151205d40b240b19246181406580b10b7206ea065c32d1d7502f60f48814813b38440264095952a1ff44e9891d124e069c12b404d871a03747028100803b1ad4333804d152a274c5488a89003a1e542fb894500ce1bcc52a8a430a621e0c323831106f101360d2826b047d007654a87f313a62a44544804d0f2a17dc4a286f30d7e0c443ac4007952a001c549801d01262a5a00ec01d152d024e16f8a988113024433e8a90803b001c54c8a93151e1dec54a8a8d012a02240038a93003a2a3c04a836b184e2a6429a8dfd012600242708c0f0ae22a3465681bd0b9a035c3268a9502460cb475087f31d1a38f41788ec31b5a0c940e58a1b1516326427d81e900e61e6c47085d10e060ae41b3814d1c0a132c6928458812b2a3c0038a931532024c71e877b012a1cc42b940959b862a542638dad181e15c45468cad037a173406b81f10ba217845478007003a193454c8123065a3a847468ec3064a28945458c991bfa07a42668367006a0ae40a68e0506aa132a049ca95000e2a4c00e8a8f01222a44049867d1515024e5478a891526)))) (q (q (ReplayFast.packedGroup 6 0x6f41f9886f0ed60ea471e86e9184e2a2469284d309ea3b0c67c8ea10026001c548807b15262a3c0048a8d003a2a540148a8b03d2003454b84f5098e370c24085e11b5a303c2b88cad037a0fcc437876b04b20ea471e86e9184e1fcc7618cf9021a093408e8a55148637f44bf8a2f0572326426481cb09f6037426580491c0a07cc07782690f6a00c2009ce8d080609542188db7099612cc06e85fb00263262018c291016100a654a800d098e370c5478a930012001c548807b090217846d68c0f0ae22a3465681bd07e621bc3b58a97003a09641d48e3d0dd2309c27a87f31d8633e4014800b00623a3454581e900ca1f744f8827110b637f44318c9909920ae423084cb01ba0124702804480cb13240188e8d15222a5400684c71b862a3c004800700f612042f08dad181e15c42708a8d195a06f41f9886f0ed600741d48e3d1a4a13d47618cf91b6e132c25980dd0bf6004c64c40458bf607cc0778269042d00c65478007152201ec5498009151a00a40058a95001a131c6e184810bc236b46078571195a06f41f9886f0ed62a5c00e83a91c7a1ba461384d309ea1fcc761831d19f21dec5458411049a07a47508dfd0572326426480dd0996381407787b5052202c413481f3009230f461d84610d2e218c01886b080532a3c549877b0a71004e0bf81670f6a07cc70380ee80132a2c6d68a8f15221384607857119f203645468cad037a173413d85d100f60fcc381800d152a00743f98ec3152e2a4c2898029001201143ca800b1512309c3f6801302f601941d48a8e80cb38f403287dd14ae27c407685cf00bd019654681e9152213842b88cf901b232b40de85cd04f617441f9870303ae100c12a843080272a4c00e8a95151e2a340068a971d86303c2b88a9109c232b40de83f31b5a33e406c85cd04f6174438180290012011400587ed0f2a309c74681e9098e370c437876b0fe6004c71e806514ae27c4358886910c610ec165852908c217c412a897108621de46db84cb1bfa12cc70280dd01de17ec3da81530e6e384470d4065805200245478a8d1526003454b801d1d86303c2b88a9109c232b40de83f31b5a33e406c85cd04f6174438180450016004c71e8a9503ae132202fc6b105ee17d44688155071203ac0f040139526007454a807b0a262a340f4800d098e36b45478a9109c2303c2b88cf901b232b40de85cd04f617441f987031b8621bc3b587f31d862a5c48e8657053604046fe843105720f7c0098e11099607b2022ca951b5a0a2c71e8045151a2a543f9805700bd01160eb84c8801300a4746807b0a262a340f48a95001a131c6d68a8f15221384607857119f2036465681bd0b9a09ec2e883f30e06370c437876b003a1fcc7618a9715260b7c178800901ce38f46fe832d057201140bd82151512309c20182550862132c70280650f22002c3f68055193201240f9803301e227c44b3830d0d6221940e64065952a2a5c5498a8f1522039c6fe800d151a303c2b88cad037a085461382550862132c70284e107e60ae419682df1c7a131c6d68cf901b2173413d85d10e06370c437876b1d8606fc0198c99009207ca022ca95152e2a4c00e8a8f1522039c6fe8a8d001a1fcc03d877b008a002c26484cb1c0a01940c589f1017202dc35840659d422a5c00e8a8f152a0bc45498a91008a1e440068009151a002c02a844f181e15c42708cad037a0fcc0738dfd05720cb416f8e3d00523a342638dad19f203642e6827b0ba21c0c6e1886f0ed63b0c07787b501f2384470d40499a4a166a022c00d15262a3c03d877b0992132c02280b908a9011654a800d151e00745468a93065a00a47468a9705be38f42638dad15221384607857119f2036465681bd0b9a09ec2e883f30e06370c437876b01ce37f415c80dd0bf63a843008049184e2a240f48ec31c0a03bc3da81911d7616f42ed8e951c22386c39b820919c604ca014c07b151a2a5400684c71b5a2a3c54884e1181e15c467c80d9195a06f42e6827b0ba20fcc3818dc310de1dac00e87f315262a5c18e89d31162050c2968045075a37f415c80dd01222a4409a80291c7a0eb46fe8a9508221fcc4588ec30d8a019471488cb0cde102a032c16b09910116549801d151e2a4403d8513063a050402240558fe6219c4f586b0808b2a544e987f30ef60b2c193804500632a544e987f305961d6426b83b3125a249413c85d5068606a40cc40298956025200ec07b0a922a540038a8f001a2a4c54b807b00ca0c7401483e50cf60dcc21c8523085a00745458a8d09720f9424d8897031a27c400c87f305fe0aec02a8159151201d428b81d90062187c0d682350fc21b8c084401d803a2a32032ca8b152201ec1f7800d152a0c7454b85130de22a3425c8029098e36b454784e1181e15c467c80d9195a06f42e6827b0ba2001c1f987031b8621bc3b58897031a1db46718db7099612cc69286e901ba2a246138151003a3a3420182550b32224c0f98e0701de09b40328e111c36070c23280ab051e01b41d48e3c80cb227471e87b500da19e403280aa803b2a545498a9700f6001c1f7800d0fe62a4418e85130de22a3c3bd89d300d602240488455003a1bac085898d0c7618f418b40918ef601ac54a87910f2e002c3f6808305961d6426b86b1125a24944c7898d0baa10a200ec61315122a5418e877b0596) (q (ReplayFast.packedGroup 6 0x1dac54b8ec305be38f415c80711c0a0d54265401d95322a4c547877b0aca36b40068dc3152600646928c0f0ae22a3465681bd0b9a2a3c0048a99152e193454a801315161dec029826719c626c448c886f19da017402a80e102de12e4247801f038a07a427e8e8d05e20f7419684c701ae09d42f082df1c7a3a840bd8325070228940628dfd025a0d9c00e8a99064a28940f183dd0a82151c01c80f70a761aac01d877f089a19cc1a8817d06e20dfc1808067011d00762b98613184e0954012808a8033001c004801915d6020400e8029152a1fcc2b34029951e2a4c0048019003a00a41f2821c805302e43bd8526803b001c004801915d6020454a800d098e370c0038009003234946d68c0f0ae2338c11082750bc2004c5468cad037a0fcc437876b02f62a5c5478a9305be137471e801d1d862a2c64c84c91b6e132c259832d028e3a3401482431bfa100c702802303e600ca014ca95151e00345498a970026001c0048019003a051c746832d1b5a370c6078571151a32b40de83f310de2a2c3bd84c9099636dc2598c9903d23b0c16f8e3d098e3494671822104ea17843b580e9151230943448613086e02640f9802080472a340f48cad19c634940098471151e303c449843700b6309c3748cfa8043381c019401d951a07ec0fe807d151500665498a8f152a2a5c00480130032006e5468a9902461dec3f985cf151612242da8053016a1fb200cca991526004c54780191bfa289409c40199d42006400d8c271512303c2b88a8d195a06f42e680d715262a5454581e9151e2a6454b864d065a3a340068ec305be38f42638dc31b5a349413a8c990bc213341b38903114e246415c80dd03fe044c70284cb00b2116200dca8f15260cb4545836b003900665498a9900262a3c1218a95001a131c6e18c0f0ae22a3465681bd0b9a035c6d68009152e2a4c54c8a8b151e193444b84b902de1dec0298d2504ea178467189b1123221bc3b58ced031a076c0f1801f07ba0cb40f4849b1d1a3a846fe82b90ae6061430987311512309c1c0824b0c4604b412a822d099608e401c80f70a7614b43bf808f030600ec0b9836f065d004e5458a95152600345478a9700361fcc00989f100c6309c5448019153210442898e8d000e00245468ec303d2131c6e18c0f0ae232b40de85cd01ae36b469282750bc2338c4d8874110de1dac0fd81fd065a0f7c0618679099e0ea464c84c91c7a10dc6db84cb03e612cc70380ef0f6a05b47088e1a8037002400c8a99063a15240038aeb06e500660098a93003202e4547877b0ae500665458a93151e2a3454a800d0ef62a5c00480130246292400c807900a62a340c6816f05d201743f989a500422a2200cc01b152e2a4c0068a9500262a340048a8f0ef605bc01182ad00322a241238a8b00430f7454684b90a56126c4f887af0096017401088c28047225c545401b952e1934547401980262a5c5498a8f152a04ac4a2867680272a2c0148ec3151e004c5468a95001a131c6e18d251b5a303c2b88ce3044209d42f08cad037a02fc4d8874110de1dac7508023065a0ea471e8019152a2a3c0068a93152e2a3401183a91c7a00a476184c71b8634946d68c0f0ae2338c11082750bc232b40de80bf13621d04437876b1d4202246fe82b91932132406e84cb1c0a03bc3da8291016209a40f9802f003619e404e40199d1a006464c84c9005e36dc26581f3084a381c70881b0804700345498a9500260c740148ec3000e002454684c71b8634946d68c0f0ae2338c11082750bc232b40de80bf13621d04437876b02de3a8454b84f505be38f464c84c91b6e132c25980dd00622a4c00384f909ea2a3c3bd80090046003454a87f3152e274c4f2895d092a1714131826f0e660554173830d0616175c27b87e511aa0b92018ce8d00320cb401785fb0c0207cc70881c8805f32b46928009151e2a4c3bd8c0f00622a340f48cad1a4a00245478007181e080c3748187005e2a22018ccfb00b6224c3e882fd018d00be61384cf086d00a60038009002607ec0fe8a8b151a152403e40238386091c1a484548027004c5498a99152a1fcc54b8a8f0ef624a42f1840911162894299895905c61cc409d858f005d004e54580131bfa0cb4750801d151a07a40098ec31bfa303c2b88cad037a173406b8a971526003454a8a9905be38f45478009000e36b4270820306d6061c5448c271932133c12a80730046229c2e8851911c20d9c15c80711c0a0d54265401d952a00342638dc31b5a303c2b88a8d195a06f42e680d703e217442f0836703d23b0c54b8a9315320b7c71e8a8f0c9a3a3464c84cd006a0ae40a68e0506aa132a009ca8b151a12e45478a97152619341ee8dfd181e15c465681bd0b9a035c004877b1532014c0b7832d001a2a5416f8e3d1d1a1fcc75084c71b8636b424d81e9031a14ac3d784fd003e19e402e81e300420b2c35889b313720fdc1c0822305d623746718ced136232642e884cd0bc20e0c1b388e110de004c1c0849b07ba2a6452681810ff2092c0b98286802733ec02d89791b6e372c04580390a7614b40c1803b068100265488a97152600345478a95003a1fcc5468259005200243ee8a5713e218cc07685cf0016017a004c007152201ec5478009151a007454a8029151607a40bd800d098e370c24085e11b5a303c2b884e1195a) (ReplayFast.packedGroup 6 0x346e1850b1d861ba461384e107420c7454b8a931d4207f40168ce319f2016c4498db9093a12cc06e8029000a001c012802d15260e8418e8a970cae147a014ce3d1c22009c0778e1b0f6a0a4404f84d90a3d009e2708007181e38147038dfd108209346d74025800a0c7400f85130791007e5458a8f15262a343bd8005000e0c7400f8a910a4a091c0b780250a2609cc1ef84a90b020f8441987df07421e8c0dc862b08461ebc027853d050e04542f18036804b2a34545801f000a2a3c5488125063a2a4c003854900561884012801b152d009601289d30fe60f3c131893c804b144c13984a90b021d543d180c8803f34946078571151a32b40de85cd151607a464c84cd1206229c48c8005151e18bc5498a97000e1ba400f8c270a923b0c67183550ba6009c28983df0952006421b8db90e0e07ac6718a8f0dd2309c6928c0f086e36e4002851307be001c139841502be0cb4549877b075211ec29c85ff1c7a08dc6e18407017600942f1803709d6073c3a387211462381c3258008804f34946078571151a32b40de85cd151607a464c84cd1206229c48c8005151e18bc5498a970a920d542e98ce31d86001c3748c27003e1dec75083a908f6006c2b985ff1c7a37f430d8617046e0d9c1fe8dc3086627444e589d3089e36bc6db8dcb029e3844026401d95260b043bd87a9019e034c338401b8bc61dec19c80f4800b001454740119c7a07da002ca8b15322a4c3bd80050e6215ca002c01d003612340178a8d0052001c13982ad09522a64549877b152e0c941c08a25143e286c03b87df02be05640028a8d0052001c2548a991526007454b832500ee05640af8a251bfa09cc1c08a1b143e006c2468ec3181e15c465681bd0b9a338c4d88ced055a07a41968e8d01ae1dec750836b149a07e461387f91c7a0e141d0829f06ea0aac38784bb137e26f41a581a9004e05144f9857f02321a8427d87450e860ef449a841b11ea09542b48383103a010c6d782830022326413b4005952205bc02983a106f60aac38784bb00c20d2c016809b035208a42bf86cd0ec61d6c4df89bd0d7605144f98887154a23ec0ad8935000a02940b08149115e067c0d781d8805f083c544401b9532006c54987310ef615ca00dca8d005e001c0148a9315322a5c00d8a9100560e84139877b00a605bc25483250702289450f8a1b00ee1f7c0af8159052e12ec030834b035215fc018807f01261fcc0e585ff0866140c127881d10421aec4f9888704be194c3d7828702b604fc0838631000a0d5c552802d02921c941124031809611a2017ca930ef62a24309857280372a4c54c877b00361cc42b9401b952e001c54680290f5a09cc2548a9306d62a24015801b074200bc546802907ba12e400e848f000e2a5c3d6827315260dac54484a915321dec1d0802b0ae6006c398838100820a1a017cec3181e15c465681bd0b9a07a464c84cd1206229c06b8ce30706010c1418dfd184e2a641968e8d0ef63a840fc8325070238f403b82cf0fbe057c0d485ff0afe08c43a18e11024e19e426783670bce09dc223811a8053193454b401d803a2a2a011c00705a5007654b8a93000e09cc254820f151a2a6400e877b00560e841d48029048e05bc01781850c361cc41c083250046289403b8735061a057c1a18295081a15740d4865f137a1cac2bf89f3027a11b4087402f95261dec2b94029952e193400383a91c7a2a346078571195a06f42e68ce31a4a171c4d88919074200740158ced04e612a41968e8d1d422a4467c842709c21eb400d85d31bfa0e5c1b3829f0552370c2238ec3029a381424e889300b63262011c4a915320c9429d807702b2066c25d870f005a087a00ec20f1511006e54c8735063e0a5c37786310a3620da008c12700210066096825a802712a41e5400d9b860332004ca9119f213841024007801a002454a8a8f1526001c00c801d152e152426484cb002611c46928c0f1516338c64c801b19f6016c44981f31c0e131c6e18dad0ae2088413a85e1151a32b40de83f310de1dac6db8dcb0f0a0ea471e81e908223a3476184d309ea0384072836d02f603a406e80ef0bf61ed40798e9504d237f426c808d02da2a2461384030b59006e54a800d098e370c5498007003234946d68c0f0ae20024671822104ea17840098a8f003a2a5c2a48a8d195a06f41f9886f0ed613242658db71b961e1464c8259075238f42088e8d1516173c76184d309ea05ec3748779151237f420180dd1c0a008c022400995262a3c54b801d152a004c00d8008803b2a5400684c71b86001c00c8d251b5a303c2b8801d19c6088413a85e1151e15241d48e3d00262a2c76184d309ea05ec5468cad037a0fcc437832d0ed600a454a800d098e370c5498007003234946d68c0f0ae20074671822104ea17840098471151a32b40de83f310de1dac54b8549151e09641d48e3d15161fcc76184f51d4202244e98dfd0572037464c84c90996381407787b5052202c413481f31126008c02d8c3d187633ec34e801f010500a62648db7099612cc01281cf1c0e07cc64c80230d12100c54440259d1a3a846fe8e050365007e4a180b2803b2a4c0098a8f003a2a645128138803b37f454a800d098e370c5498d251b5a303c2b88a8d195a06f42e680d704ea178400e8a8b03d22a645478c99099a240c453891910de))) (q (ReplayFast.packedGroup 5 0x1654489fe80070ab43f987e300fe0f543484001951e0004544820e800300140018a910a4a00040038a8f07be18443d183a90339000e00380050002000c00483a9151d00261e086b88007303c2b8800d151a32b40de85cd151e000c54b801d1bfa1ba46138a930ef63494003800500020674156821b1d860e8418e8e3d1b862a2c64c862f03d2133448188a71232049c1b38009001a2a4c3bd8a97149a25743b0889f0ce2021432f40099d1a144c139832d07be02a42548ce306aa1d541438019088e1e7408180c7001236e4203802080072a3c1d44001951e0004006800509e6001c549877b07420f0414f89f90ae50006002800d000613d42728a8d048e05bc0078a8f000a003454b8007074213cc00e80a900022a2a007c047151600065468001151e0014006854915261dec00383a1000613bc26a8013038e040c01e82ad0fe61852000c005151e003427a8a971526000c0b7877b000e0e842778a8b0002288c4ae8a93125e227c32f893d0e560ec2000c1250002006c5494001800213cc26a81770146065a000c671000206e439c815902d1000e5458dc3181e15c45468cad037a173413d8005001a152454b8d2512322a44547801d1bfa003c6718ced084e014400383a109e6147c0d480a903ea0cb47468481024e0d9c3748c2715261dec2708cf91d8613bc26a8ea10032004c25481c704aa166441d80031126057c24e85370afe381450287430cda03bc33c83b70f9e38444c98e1b0021003e547800d152e2a44549877b149a25743b0889f127a021432f400d803e00141ef800d043a2a42006ca8f0046009400284c9151a303c2b88cad037a003c54784e107e6370c28585cd0ede035c14185d3001a144c0038273151612a41f68ce303d20f7c00c8c99003e384454b8d250dd2309c21b8db9080e02ec06e80291a4a0cb40028a8f1d1a3a840038c0f03fa33e41008e0701de09b430083a9004d00a61d4870f0339009e1968e3d04363b0c0e44025803e00141ef889880472a4c3bd801f004615ca007ca93151e1dec00f8a8b005e003c0118572801f2a2c54786e9184e13846e180070742001418e8c0f0ae22a3465681bd0b9a2a5c6928a93003e3a840f482f500563b0c64c862f099a240c4538919024e0094264850b001a00a431083a91c7a0e5c0078ce30f461c3c39c8cf900d2016c4498db9093a12cc01380dd01de1ed414880b11c22386c016402f951a2a440028125000e2a3c00f802b0182189c1d4800e805b1cdc28982730952389c714860f083e1d5437040299a4a303c2b88a8d195a06f42e681e9000a001c17a8c99099a240c4538919151e18bc09380250992) (q (ReplayFast.packedGroup 4 0xa4c00885430a761fe443d825f151a015c00289f100010016003800f04e60e84030800309320aa454b8001000a1f7417b8857014e223c242847d00de08ca008c0090016000400384790006061454b829506420ffa007c001152e002c54c8a490012061423c8003000e115c03c87d8801b002454486131525002e004818508f2000c003854903bd0026549877b0ae500165468007000600142a483e9024100165498005041e2a22002ca990ef6000454b8a49000e259c06d87f905ae08c2001ca8f1526000c30e877b0ae5000e545800515322a5c000835f000e259c52489a3074219343fb827300c20d2c25480030acd00165458001000a001c549800913e2186c30b8389063a0e84254800b001a200c4de400d8002001c04380968017001c00089f11526186c30b8389152e1dec07e825d07b60ce44e189630a3e26240d4853680132a4c3bd8572800b2a4c00080090c36185c4f889311516001c5498009000a184c5448185046e2a340038a930c262a2401586170002186c1c489f1007e2a5c3ee851304e62a4418e83a10ef614e40988433137a002c4fc855b07b6097c2e780a110ae0c4c43c801702c605842ef800d09be13b4129400d8ece262c4c4853680132a4c3bd8572800b2a4418e8001000e27c4002819d055a1e8c28987b31379) (ReplayFast.packedGroup 1 0x151e2a34000801515250006003800d0006000454b800b15322924004818505522a4c30b861b059a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800000080000004540020000000000000a0086000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800000080000004540020000000000000a0086000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800000080000004540020000000000000a0086000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 85, 86, 91, 101, 103, 157, 170, 172, 174, 178, 207, 235, 250] 0x4000800000080000004540020000000000000a0086000000410000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j13.mp hpred)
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
