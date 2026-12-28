import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c631461883)) (.fork (leaf 0xfa1742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19e334658c3)) (.fork (leaf 0x1c61cc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16228448889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b806)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3ac728e3)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21c434867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x18622c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2744a893) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc05792f0)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0xba1542681d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13e2744d893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d42a835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744680d) (leaf 0x115623444))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ea3946a8c5)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12581a))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16625c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xbc5712e0)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f821) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105603262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844e821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x11518f) (leaf 0x138840))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3446684d)) (.fork (leaf 0x104169) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x105145) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc3d802fe)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c6584f)) (.fork (leaf 0xf61ac3182b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x112a23)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x114621440))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346584b)) (.fork (leaf 0xee1a433863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744a81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f43a86d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xba15426845)) (.fork (leaf 0x1e22c457891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023c470881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb956b236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae33c63847)) (.fork (leaf 0x10615f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x106a0b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x10616d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4780f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb155b2b4)) (leaf 0x1f62f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433849) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1822844f899) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1de3ac678cb)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f636c4d85b)) (.fork (leaf 0x20220438861) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c434831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11d80a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023c4778d1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1c629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61b435863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d452835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11f88e)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1742d84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2b44688b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744a88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x102a03) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c457891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233464851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e470881)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb8569236)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc33837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0x10216d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc758db)) (.fork (leaf 0x1822844f821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f63cc758e3)) (leaf 0x1f62fc5e8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc157b2f4)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0x121812))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x108175) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1a233c668cb)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744a88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f636c6585b)) (.fork (leaf 0x2022043c861) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xba16c2a853)) (.fork (leaf 0x1822c456891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c436831) (leaf 0x12c828))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e23a472869)) (.fork (leaf 0x1a62cc49883) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x123896))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba14426845) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc568a9) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14e29451883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d2394718c5)) (.fork (leaf 0x14224447889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4561234)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746689d)) (.fork (leaf 0x11e23445883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc4d82302)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10616f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba56d236)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232463889)) (.fork (leaf 0x10c15f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb255d2b8)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3446688d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19224444809) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec39833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x102145) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744a815) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x202384688a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b235c6a8d3)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5702e)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbf57723a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3585b) (leaf 0x132834))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc56831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb6565234)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d452835) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12222408809)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc6d8623e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19631c61883)) (.fork (leaf 0xba16c2a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2944a835) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17a2744d81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb7d68236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1be17c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de37c6788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13783e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc728e3)) (leaf 0x17e2f45d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f89d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x13683c))) (.fork (.fork (leaf 0x101153) (leaf 0x1be35c678c7)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043e841) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b454831) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16626c49883) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbcd722e2)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc35867) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x12223c46889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a804)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1a23344684d)) (.fork (leaf 0xde1b43584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2cc52835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc29833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x107145) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2644b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4581300)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1a433827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc48831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233448851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13625449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19231c62889)) (.fork (leaf 0x10aa13) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43b859) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10a16d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1422744c821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13c848))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844f899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63ac6d8cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x20220438841) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5602c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a472869)) (.fork (leaf 0x16a2644a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11d88a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2744d895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x107607262))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14224446889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d452895) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x18620c21803)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc658523e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c634c61883)) (.fork (leaf 0xba16c2681d) (leaf 0x120810))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xba1340e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2344580d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2844e895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x104a07) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822c457831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c4784f)) (.fork (leaf 0x10316d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1c22844f821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x18628c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1742681d) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39867) (leaf 0x130830))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2c45782f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x13e2444788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043c841) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4e01c)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbdd742e6)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16629451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d2394718a5)) (.fork (leaf 0x16224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17e2844f81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12620c09803)) (.fork (leaf 0x1622b45288d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668c5)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422744681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a625449883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbbd702de)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f859) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x14227448821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x11218f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (leaf 0x1f62fc5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ba3446684d)) (.fork (leaf 0x102169) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d4598a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12e82c))) (.fork (.fork (leaf 0x103145) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2744a815) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc357f2fc)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca35462845)) (.fork (leaf 0xbe16c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744681d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5a034)) (.fork (leaf 0x1111a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbfd782ee)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f63d479873)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x720dc1a833)) (.fork (leaf 0x1822c4578a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x101147) (leaf 0x1322240c809)) (.fork (leaf 0x17a2b45282d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758723e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x135e41288a889ab249c5cf892089a7089414744d191562e5445444cd903629b44e244cb95c22a9c3dd44a7970a1b2c1458841102221f2250ca2f093321144fd4487857e14c223ec28f0892208c45840af815e17c4571447595ba066c25b81f688e3066c227445b8e9e1d5420741fb83f62b72224c8bd116e0a3a223c58d117a2202218c435085f148427a440f925a103a214c96512ba2bca212c40707da104e1c5838d04e1103e498828e881314841ffc0b704e50fee0a2814705190fe646788d305150f6613e8b3504f10f1e1c1837f04e10ece04f8106874b0d841b3828c87473ddc7c342d385a6372a1d0c2d31b910e7e1698dc6870f0b4c6e2437d85a6370a093c12719c10dde0938cde86d7049c66e435d824e336a1acc12719b10b2e1658cd286970b2c66843438596333a19dc2cb19990cd61658cca859b0b3465a431d859a32ca18bc2cd19610c561668cae86270b34656431186023132187c30118950c361808c4886170c04623430985aa30aa16dc2db18350c1e16d8c1885df0bbc606430585de302a168cbfd060a0b445f74303860a2faa17ecad305f90ba656782e8830b2b3c0c240bb95a602ea038cad300e101be569806e85e72b743988b710e5d0b6639a86cf0e0d0b5e09d8ad885a736fc0008dc083ef07dc56e42cf935626b414542cd99520a8465542cb998e33240cec19d15c90b2665b8b2f1971049e66a82af19ad045663e811518fd002e0058c8f18fa31fc164800b05f60c046478127187a313462f800b192231d463442c998a22c9c629412798fe31f46198b1d1869002e18381270602313c17d8c4105e630c416d8c21059a0b2c16782d305ae0b240058f851f062ec2005c00b177d0b261648bcc85af0b5c5eb42d385a62f92167c2cf17e90b2e1658c04859b0b64609412786020bec16a82db05de318c6328c5118a6313461e8c3f186630d46168c1b181a049c16882cd17da2fbc5f48bdd02d22f6a093cbfd17ee2fe40938302860f31e46344305860a2f641498bda860b0b345ee43038cf22b62180cc43054e311217dc2d505e630ba16ac2fb06020b5416882cd17fe30045fc8bed17de2fa45ee815f17b50c061778c0e85f70b6c60e42f385e60bbc16c8c1085e70b6c60f42ef980e000c60442db982a0a6c60b42d985960b5460142cb859e0b2c5f942cf85a60b3c5f142d385ae0b4c5ea42d785ae0b647c18f81175d0b660058bbc85af0b245e542d585960b445f842cb859e0b2c5f042cf85a60b3c5e942d385a60b547c08f7f17590b560058bba85a70b245e442d185960b345ef42cb859e0b2c5e842cf859e0b447bf8f7d17550b460058bb8859f0b245e342cd85962f3c16682cf1ef63de45d342cf80162ed2166c2c917850b2e16582cd1efa3dec5d442cd80162eda165cbc505932b4c5e0400b959e2eca004c00916ca002a163c00916c6002a15fc00916c2002a15dc00916be002a159c00916b6002a003c009168e002a002c0051606001a157c0051602001a153c00515fe001a001c00515fa001a000c00115f6000a150c00115f2000a14dc00115ee000a149c00115ea000a147cad515a22bba146cad3159e2bb2145cad115aa2baa138cacf15a62ba2136c00b159a0022135c00b15960022134c00b158e0022121c00b1586002211eca8f001508e6546800a844f28dc0054225907a001a111c83b000d087e41c8006842f20dc0034215905a001a0fac803000507c63fe800283df1fd400541ed8de2001a0ecc6ed000d0756374800683a71b9c00341d18dc6001a0e7c6e1000d073635e800283971adc00141c98d6a000a0e3c60d000d071630580068387182400341b38c0e001a0d8c605000d06be3018006835b17fc00341ab8bfa001a0d4c5d30005069e2e88002834b173400141a38b96000a0d0c5c90005067e2e280068313170c00341838b82001a0bec5bf000d05ce2de800682e316ec003416f8b72001a0b6c5b5000d05ae2d9800682d315dc001415f8aea000a0abc0070ae600120aac0070ae200120a9c0070ade00120a8c0070ada00120a7c0070ad60012098c0070ad20012096c0030ace0002092c0030aca0002091c0030ac6000208dc0030ac20002081c0030abe0002080c0030aba000207fc0090aaa002a07ec52d001103ee26b800881f3134c00440f78862002207ac313000903c6188800481df0c3400240ed8616001206ac3090009034e183800481a30c1400240cf86060012066c3010009032e16d800081930b6400040c785ae0002062c2d50001030e1698000817b0b4400040b1859e0002050c1b10009025e0d78004812b06b4002409383560012048c1a90009023e0d38004811b06940024089833e0012043c16d0001021606a80048107034c002408181a2001203fc0cf000901f6066800480f7032c002407981920012039c0c70009015e062800480ab030c0024053812e0002020c093000100fe0478000807b02240024037810a001201ac083000900ce0408004806301fc002402f80fa0012016c07b000900ae03c8004805300cc000402780620002012c02b0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b6c0ee8b2d03bd13e657384fd16b213e209dc13b027d13b62768ae081af0a9c06b46958e562b72349c4fd15cd13d627a8ae689ff13fc573444f889e2b92003c0070ff51a463968adc8d1f1cbc56e468b8e122b6a1d8c3b115c51a2600088088d0f0aec51e4685858e152a341c10b15ad1a063da8ae08cff2404571467d817202ea16ec00105b919ee4818ae28cef0a840ba43af875e2b8a1dac3b515c50ee61dc8ae288670acc21943b7876e2b8a33ac29b013104160828ad6821f043c56b4107820e2b5a084c10915ad04360868ad680730a4c01c41fd83fa2b72339c45115c9116622c8ae488af115c572445588aa2b92338c2bb09b507e60fc8adc83c7078c56d408b8006022a0f0c1e115b519be15086c08cdb1c1456d466b8e0e2b6a334c70115b5199e1638ab48ccb2964573466394ba2b9a330ca5515cd197e3dd8ae08cbb297c573465b94b62b9a32cca5715cd04e609c8ad8826f04dc56c44f789ee2b9a32bc68715b1175e14d85d68cab1a2c56c46538d022b62328c68915b1193e3418ad88c9b1ef4570463b8d0a2b622cac7b715c1118e3d98ae0862f00242a7430d88ba118c57842ef943e14344e2405180a2165456d40df862e037c64e8c9f192a324c6348ad7029a31f46418c6d05de31440728c5281bf0c3463e863b15ae31a463682ef18a2037c629464b9d0215cc74141db83b62b6a324c329065e09c2323c0e901ce09c2322c40d12c60fba321c75b081d190656e81bf032a07da31fcd170e7a346209ec13d15b115ee14988470b4a15ea306c60d17f50c361868c868c0318047a5463d8c023d2231dc30d191117f62fe8c268be317c461b463995c6206c4bd88fe8c6f1ca456e463595c61034315c81b120d0da671783691c61189e74089331d05188e1e3840307e518866d282c31b45187e6bb8d531ab5187671788bf1c61186e1f58b2107e918663f387b28c2f18b43d944b989722b9230ac19b08ad16a6209850080db01b42d48ad88c27283c2f241ff83fe2b72308ca2f0b6627da307c92f12562bca2a6c8d111aa10be2178ae688a72b5c0878b0702150f0e140827a86e312fc0dc8494861f214c184c58510f90b0e570830905861fac56e43098fde2b62180c54d15cd0bee0c0858085ab05c40c4887a859b0f0c4998ae28597114c57242c9852615ea0c0c1810dae2b6a093c845141a221208acae508ae113c069882905f9044e46d88d7051503ae71783711c61002e164860f024e0b2c16d8cc5059a0c3c184800b05aa0bec1808ca51926329c6288c69022631446498c2301d62b5a089cc2b187e04546298c51192a324c6198c35022619cc56c4115989a30ec6258c6118ea045464543098612316c6348c70861f31a41878c75191a002c653460f99c633b2164cd0119fe183c67782c919e1183e16d8cc106960ddc18ecce319d50b6e18e860f061a323416d830f18ed183e651830d190e31f463f8ca1192a2cac649430d85b631c463442ef85a2315a16dc2d106123172168c30d0c1e184416d82ef0c1a0b42308c5fd1851183e2f88c388c1b183456c8bf70b522fe2306cbf700da2fe2305cdb1000e36ca304cdeb000a37b2303cdf9109237ea302c60515b23aec2118ebc8c0b3aec4ca8ebc8c073c945108f228c033d1c2868f448bff3d9c1638f6886233dbc0048f70861f0c2463083110be20bec61e4309861e17fc2fe83088bff17c461d45fd98462b5c0568c248bf737744148dde8be330cc05c8c348bdf38a471e8e3f1c5e38c47118b531c3517b640c89068bd725dc4b88af28bcf289450489fc8bcb27fc5cc89f88bc321142efca0d13f9176678484611e15175656e872b0b9a067c14745d393922e444e545d195b206bc0e386828b9f23f457145cd95ba15f40e8872a8b97064c2c944fb89f62b9a2e4c7e70d01171e4d189a5051517163818ada8a1b29c42868ae68b8708a411582708b83125c24d8af084cb2c6413245bf95b606e456d817f040a07822dec28302fe099a2ddc3fb051a012c08845b98a1e0a1c13145b7845602622dac283045205e413345b390ae216c14545ab81ba2b62036c5ab00da2b72221c445088609c22d8c99515b116be46288cb051d16b6571881b12c623645368598835b2b6434281ad0d01166647f8ae28b270a0c13d4591850a0a322c7c0ab020d162e4a3894b051d1626571828f0bba103c4824583941a21344fc458184c22c4c132457d8e4e2b722bcc7590eaa2bca01dc03b15ad15de425828a8aeb1cbc5b6872c8ae7250449d828e8ae32cc40fe456f9a3a34ca2b6cd67051235a22b5c98b12b515a65b7868a8acf24a45bc8922827f04fc56c41cb920e2b8a0d2c1a503960a2a2b2c6cb0d81158e79982bb1e6905060a08ad882772b6458d813a8ac329645c58a5e8abf0fbc5aa83ea817302e42fd8ad88abb394c734455b9d920acc7654559945e280a2a8cf510aa1155e21a84f48aab2d5c27e455391c623b41f542bf857e3d6a2a8c2bf1eb1153627f8b4109e915263438b6d0d11151e285822d09f514e641189268a6b142c27d453193fa2e944fd452f8e6e1cec579452d91662dc4458452b90fa2e5443d4515927a2bca15fcf55057e3d5a289c76d0ed60a2a275c8eb09d513c654e8abe89db1edc5c587bc89d723a4145420184022b72272c8b911762bca270c70115b513665418a8515e5) (ReplayFast.packedGroup 6 0xa323eacf2b098e3cb23e7c6ad0c0a0afc31e831d0aa20dda3e6c16f0312193a3e4c8251022268c34447c587e22d3c1f647bf9a8e356a3dec7b717261ef23ddc58d0f751ef62cf8a2f115d1eee50a87b990fe2e3444047b78b3e28bc45647b58daa270a3d9c449051e205c09347af8b0a0a2a3d5c823051d1ea64e281d913991e962c6887f0f43067c2e2479f8afe0b223cec65516f218ea3cdca0d0f2f206c0bec87d02fa22123cac50b09ed1e4e40d86d505dd1e3e5718a7f0c711e3607080e304e11e2e040807d021909e613b8b3104f11e2607080e30e091e1e164828a8f0b08dc11a86f68eef1b4c4ef89c282cf1dbc289416582ce05945784771837609c210ac8a9115a08542ea476f8b0a0b223acc0430b1d1d5613885c30e6111064d78ae708822b923a7c2c30172194a39dc17b0e67065c33b470d95ae0384386473182f61cbe0da86768e5b28bc4fb472b95c6206c3774729939a272c40b86d3051d085e4e5821713891c9e40886888e4700d401b810c8e4309c42e18174887710ec21a857194de1962026cadb041201340ee41fb95ba15c40fd471f8a16143432c471d941e280a38dc32101c61be22c7cad70546163a38cc2b105722bc238bc7e50f8613b238ac2e305b91c4602180e3036e00e22a3c54715cd1c3e11b823504e11c3656b82a3013a041a384c2c308c51c1e0ca86768e0b10fc21e82708e070814104828c8e03027422e46fd95b60a8c0bd81da8df72b9c53689a10cb11be602281c10071175e31285d6882b10544bd8ae28def0cc419982708deb269c4d4828a8de7269c378c8250d111bbe57189630b311bb657087c70cbd1bae56b810f162a0422355c0a70d051aa67748efa873f3b74758839e8d433a1c74d469b9cba39da34cce5d1ce11a5e71a8e4a8c6b0c2c70f46219c16387a305ce0b1c49181e30586068c2f35b46c1460d9ada3622267c4cf1aad18266a18d568c07350c6ae44a5894a34ca189c3131a1d180667a8d0e8bff0c4c68445fd99ea34222fdc5fb0d5639ca2fdc5fb0d52397a2fdc37d0d4239321bec3430c4238da1a1c30b0c123882185c5fb06160d0c1be8dd48bf717ec706430b8aca0c2c34d8d9a8acb151434c8d848a8b14a434b8d6e8a53133c31a8d58899f133c30b8d44899f12943068d34894b0d643018d1e86b30c4c1ac8d0a86270cd41898cf6884f2644213442b95c21f9c31487b2858b0a844d4876b0ac901de1628076818310ac0604075899e01d2178c52905e111be2a284a4860b151423742ed8a8a0bb20c3c545030d0b461688c83060a17fc64d433585a20cd42fe8c848ac7158c30046ad8d5a1802374cf071e2d1b9e7828f168dcb3c1c78a46e39e0a3c52370cee51ded1b7e7728ef48dbb3a9c2db46d99cfa3a5236bce7f1d251b2673e8e928d8f394c73546c39caa39a2360ce2b1c811afe7168e408d7b38b472146bb870e385a169cd8f05a51ae66c882d28d6f358c6bc46b59aca35ea359cd3b1a9d002e0058d2a8d63002c69442d18d620b4462c46b198aa31ba188cf5f06210dde7ae831086973d7c7b1431d9eba3d8a06fc0df1a250c1e06f8d108017037c0058d1485b70c1c67c40df8d620c741bb834b01be0b6c66146b1860e33f2357c30719f50c467b08310857f3d4c15f46019e82180231ecf3f0c79158e79085628d5b3c7c2b145f19e3a17c2302cf1b0be116de75c85b687433adc1d0455b9d6a156c3028ec28ab7156c76846ab9cb61aa672486a19c66188670e86098bf638221c3cddb070d0dae6ec836a86bb375c1ae46079ba60d0a2fdc37d0c0e18246e885fb1bc118263048dee8c0f181c6fe42d39b420b4a19dcd9f06750c566ce83148c173664185437d8d360df43058d970c42369a305c60b1b691a6e6c086999ad61a5e6aa86359a82185e698860d9a36180e6838359862633ca19acc9906090c4e2ff860306b20cd465d8c970625180e6718ce48bff32042fecc5518d50c0e5f4830287472f9c181431187460c442ff8f6c86230c447ba43a3874617f42ff8f6a8bfb0c447b945638ac63cc43018f288ac7158c79c45f18be23cbc3018f268be3158c79b45b78b6e181476345b78ab63b521d0c3a10c0a3b121d0c55b1da50e7e1cf86051d810e7e2ad8ece870f0e1c1cf85fb1bd10e7e3048df6870f181c702436b86d60e1c2fd8de6870f18246fa436b8c0e380a1aec35d06d617ec6f2436b8c1237ca1aec6071c010d0e1a1835d0bf6378a1aec6091be10d0e3038dfe85a70b4c1a186211b5d0d0e3058dbc86770e8419d86211b590cee3058dba862b0e7c18a86211b550c563058db886170e1c18586211b510c2e3058db6860f0c1c1b580df197e0d0a183cce319d10c16182835d06760c5465e430599c6339a181c30b0be217f41838305060618322d8c05115ad10ee21d8ae48b271484572454f853602dc2db4175854206fc0ca81748a97100c31a44fd88062b8c536863481330a6c04e80988933285424c442389fa108c2d844fd929a0fc2278c29b01b202dc04c44db95b6283c36b870689772b84554861684cb0a0c0bf82650b79117614d85b6831f063c2c94431930e26444c785ab07e5002600484f0880b2b94543847085b30b6456d436d88622b9a15dc4af057611741b684da858f12ec004841d0a7a153a0efc405058e126c29b854a8177010405c80ba83bb))) (q (ReplayFast.packedGroup 6 0x15da544c5a71159262e56c898b0ca5078656d81e3161607824c0c98115ad2a1e36a8a0f13892a066ad8d70866b2b5c63483348fb326bc3ec4a0994121c0a0f2c0490412079253dc2cf10ba1a22415c3fb10551646141859094ef2b5c02782a3020929c61c0850b0a0129ae22780d308ad1d6656b840315ae038c3ac4a5f8da22712472cae70a4208b427c48e191c2239414541498292052c18683fa8a93152456c4a5d85c60d1a243c933090d036606c80db04e1296e4d78ef094b32b6c0dd81da8b5b02ac2d64a578332212a52acae5096e113a529cae5096e115a234c46915c9293e318862f05151bbe05580ad0ddd04e609b8b1f02711cce0df8732948706044e1406180c204ea056c0ad15ad076e56d849f03b5290646b8003051928fe4e38b851399076e02781da947b012c4a54a3b80be0a3251cc27b163609da0fecadd03fa2c340ff46338c6620e44c04827904e113a51bca15140528c6155825e89c301442704a2d806a00ac0fe47d38fa604140258ad6943b012c1464a1b856e07da41cc62d10722b5a505c0a90769282616b8057026d281630e8e389403100c1c287c4843f22140be821e93ff206c50688850f36087e10f828e8443041c03d8108843b345c68c821d04420a32048c25f0122098a4f2c5a70c7527860a4814b15e1275e0bc818d0ced273e56d86d5141e19a219ac2d1066a232463e49bb878e1f82481c6290b461dba480c50b0761200e56e8191040a07f23eac6f50e4d1f3e3ea8f030dd225bc3e742db9202341456e8adb19e2216c16d8d0d1a411b763ea87ce8d5f200c36e439f9206200c1cf455b9006156a303c9010d5d0c2e4038606860724044038303061638921aec80706b9151648083030a8a36221b5c80706d51aee40386ba860f240418349b992020b6a189c30312020c4a06fc90101bd0d0e480880706060d0a31ac3031202201c31a44cf92020c0c267452992020c0c29445fb8606201c48085fa86fb0c0c480880706fa392a2ffc303120217fa2b2c901060615924dac303120215146c144a592020c0c252435992020c0c1ac433592020c0c19a42d192020c0c16846b380161aca356c7d50d59158e3ea85628be31f542f846058faa1812370c9030dc11b7e48186de8743200c1d045b790063aa42db49b392063b824d7c9031dc526b656b80dd07fa1a0a4d5c5250966108415e853d062d267e56b81470092043a4cec1990ced266e570842b0fce0a2c31284628c331864570499995ae101c019499795ca26560cd827a930b35d42b6498386c610cc5784981821a2c14341467b8cfe2e3433d497f91ba237c145497d896e065c0fb497995b61a2c5c285c4840307e459c820092eb2b5c2038045020d0f66161822d07b125ce18f832304e1056e0c086d504cd05660ad81590b8125be7898ef91df925ae78488d71e15259e181890106b215bc252863f1a0925964d08aa50cb90d96151810686c70d8c1b28af092c3261c4ad495d815602b42cc494b95ae0424589810c928f02941428266927b2b5c02784110b1d24ee0cd81fe92732b842ca865f0c52144a494c3691c46381c70747579a2e216c3ab8ada92470afc31e855111fd108e4c8842307ea038437b491b8a82118a48cc841108e0a2a48bc3f50f8a0c9c3c6490f8a822b9c5538ae0921711ac5724909941a2802483cad7015523f640989c48d6326444c3855e8017240435889071a06241447e800a920f0c1c005490590b633ba481ced708823b62480ccb7030232e23eacae51e5a1f5444b430386062b5a401c80315ad23fe7b2831091fb0b6c06f48fb896a1252479c5a10edd23c6021810691d718fc67848db896a113a02ec05d007600e246bc9df13ba0a3a263c4c7096e27ea465c4c7096e2802464cc95029a324a463c1a302d20a2a462c067115f010c01c48ab8cae05b43294817851e1ca440b82231109228e56e8a2f0b4e085202dc03b00b600e244cc4b7092922264198a0d0f36222244bca2f15b91b6e51785a711511b1614586db0d89224617c82dc808f011c01c47df88921f7c147488988920a3c40b88848ffb1ff44424883897222b21b7c36f051921fe290850085b32b6c39a86cf05b22dac345409b8166026a004ca85001121e639a828e90eb06c40d5864e90d7345c10c8d1885a331a416843a380a2041a181c3a300a20c0a433ce0f1c45219668b87531a31218678489df1e1500ce3418033020d216e68b820d1a311ef645e87bc8d8b0b3c362484b95ca0b2c5a584568f4316343d087ba907f24c42fb8924903f3bb477e42eb95c6207c56782ea907b356c69f8d46907722f43dd4839828e2b6241bc9ab101d162e740858b1d0500265158008906b072c0e1859890672684418c81b141a1ea2407c80f0d1120be2638adc905b0cb41938270905702d406b4821915a2e4c457480d8b3a22b2405cd170e863462404c05f03f1201e6e6881d1b9d20162938ae490073aac20a8eac9003066c57247999ace1e646b447ff8cb62e9433247fd96d6220a3fdc81b024d02be05781068ff33254649815d82ba058c14647f78cde0a2a362c28b0d8a19ba3fac5c70bc11fce73c8e8e8137026c33a47f180d21c423f7c17102d6193a3f5c449051e208c45947e188060fb23efc81711011f7633481730cd51f6e50f84468fb33bc47808f108faf107c30d42cd859a) (q (ReplayFast.packedGroup 6 0x34e25c7cb731a6d2e361c28e508caf283455389a1108a15622b4c5690cad2d0e2248820964b263c2d188a880b3016401c44ff95ce13fc5a184f68db70fb459283f486fb263c36d434396e60e145a983430d2e1a841be492396ea158c491474f964e0a9c46b45cb83260a0c2e5874f04ed2e2e0258104938f06044e38ba114852e1e53680ab15c52e1657388d90df526be36689ae97070a3c2cbc5970f3d1836306831496fb06742be4b7b95ce29bc5654b79941a26844fc4aff8cb62e8c57f4095812a099a5bbc81b168d06360c681770ced1a863508e1a96eb2b947a685271e9d0e1672283851c8a2354723438595c60e14723461f9ac2187a5b9cd2d045e34ba4c2cd531abe26125abc1030b4a2d5a1dccefd1d160ee25b8c40716bd2db63f3893896d7191c56c4b6994b63c025b3c42903951dc60de8770815309940544b658c2e0c2a5b1c04b068d02a62c8828d0152099a5a8cd3f0ada351c54046a78546251a1f8c3f316a20fc2352cc9519261a9c3528af296c3107c06e83ee96bf107c06e83f286b32d4c56c8c7f11920d625adc28b11c21a225abc5b310412d561c783ea84fb164413e4335866a2d4e62880e518a52c766a48d5b16392d3e2d3898f11692d364b28e269697100c06e83f0909b2134429828a969328344e647618ebe1d841454297874a0a5c1b14b4795c6258c0e54b45815a02ac33f4b418302271259ec1bf0382104a59cc41907fa0fba598c1bd0376104a597cae7086a2392595c3151ae2361a594c09505190ee654e8eec80ff0ec403f83b8862b201c18a430b900e0c2a19dc80706751ae640386b885a7201c1694343900e0d0a31ac8070c690df6403837c9107143432e47d9896a220a208c41115c51b76074806500711b0e28386848bdf383c71485ef0d7a39443618e650d9239e43578e8f0dc62b1c3ec86dc956f269455b48f9934a184a47bc1c311f223dc10f4b2788d2242c1464b239a2e1d6c68c4b1f95ba169c3f385cc918738bc4618e30963b35c42b64a919dce3bb2520c90b148119ae3ee8a910cd52496284868486df24c40d5892481d738bc71880eb06dd2c6e3458b1996d619aa58bc7c30fa22bca03ec07d05192c562cf87390d292c4e002828e948311a45204b11814a0442587c5f90ca525be052896e91b7236c5724b0d95ca066c52a4b0b850e0a045784b09802e00442094b07905e11c20a0c0b502812c1602b810496070a0c0c98a38944f1f043f1865e8ed3281c5138a028ecf1d9c3b4828a8b5f38bc2d78e3096032b94262847095ff2b9c4768660900f36541558d9281bf201c06f8afd1a19037e06f8d2495fb345c68c8d05167a340a417c82f15c91fde37a87f695f70e043f04af98a1a29b41da46a38d3a1a8c1474af7845210e44ce4af581560a8c12fc25f15df2cfc12e4aed93421c7a575c8250b460a2a574c0cd01a20eda3b2c0f501de0eda1d9cad704e21e341d942f585ea0b722abc7630eca2b9c29083810a7e155a56fcadb0f8e273a238cae50a4211c22c3c1bd0b0d2abe4e38b8f1395082e31286290515081e105820715e125564d0851314c1248648f8b9d1241035e4c8898707e902164aa884907d901ee03d8085155e035a01bc02d006e07e256ace791e023a3c5638a5a959f189c7454935945e280a28ac9350a292b2656d87350da219aa559c98913220fba545c5b1007128d64bf88c493672b8c1db8b1907711ad635a8d531abd26be53789c4932f258c46c895a931b13b42ca854115cd08f64e2823d13911b862868a6d11c91b7e42988bb144a168c41045b78b6e1b821aec5b70dbd0c5618a835c860f0c1c692480781be349a370c9af0dc1156e4d78ef2870f156c7438ea086d70dac40383871c3125f61b58e1492cb0dac709455b8ab626ca1d0cea5074120be51a882e85570aac56b48c5824a2a2a415c02110551f5609287d490bf20144cb483792ca2b9a2c3c0db11890d9656b85850b0e0d9456d47c9837e25f239dc84d106d1cce42687c88de723a437945d78ec2178c2eb4717836a1cea37cc71715c10c9619286f88c2b2b94290861486530ca4564467b80ca2aca2bdc5850af517ce21c873288a319ec571420184022b72004c98d0011033e57280cf01e211422edc7610be6176c2eb42e9903a0ba2173c81d159e0b9a3abc7571a31180630386008d571aac56b413d95b202d409e485d90be21741454ad39036283443e4ad194e6196a566c437087209c2565c7630cb110b65368ae680ef01dc2164ac9886e2242563cea307412b162d3857c958701a401c4ac195ae01140864abf859e198255ec9a114da197255dc5b102192ae64688ae6956f1b3433747ff8ffe2b9a09fc067027d29f653e8666956b107c1fb40e581ca2b5a357c6af0dbd2ace06d81b7115d2ac61ac84a50ade216c68143c98792189c571414195b204f45878140955f0154039826295572b5c0528452953f3a2c54ec9b31d3e156a54ac0210032164405a827895272754785421b9a2e086c68c408580fe0214131407b80f6020413148798e7221e2321cd171a3221943214a9183da0a3a4b7c021003e00642c8882a87933a041e48e8291ff008400f87f915ad1ba67738eed1e061ba435682bf11fe154431e896f0c092a3e71788bf1c612a364528e1a9517171c40986888d4338bc5a98e30873f1a841cf457790a2) (ReplayFast.packedGroup 6 0x1d0639f874115e5166e56c8add02da166a622ce110f1d308e2038c230a1a23dc2a54c4380da1a425aec79516ba14d2620cb5d09ed29ee18f832314f530fe3888424987b268c37845078a0e0ea261dc2d10bf930e67138c379c7a2d5a61ace6d0d3130ce16182729863104c2174535870214d23c7ce271c7a1b1c364878e979303745e483ec97eb013c203810697cf142c0558262976b14144f04165992a059464945178a2e2ed25dcc82f108a27da3e7c3a10b6d1e3e7118b5717da39e45fa46eb953a1f3a241c4831771140e7038be6875b043c08486eb015a1e3a1d4cad707520eb428189e1130130be41284ce985b39ec7474c2b949e245a5f3c60b0c3a2fb25e8c521045a23941278a38977f18bc48b45299a7e14a42b68b6497731504417884513ed2e562018638881308dc2044b918a1623925c6c931124d0dce28b850509f10d8e585837906e50a5e0cc8a38852b0a5c14a836288130adc2044a7b8e0a1d520f9cb3303e612c45ca47439e12290478546e99a2e1d0c68c455b8ab61ba2448c38b112128d608d812d14691ae608d812514f50dae35c836a85a70b4c1b546bb8d721aea1a5c2d30d750afe15f834a863b0afc18e46c7971a1b1a5c7cb8d1ccd2d5e5c68e64860f0c1c5c840df81be2e4219dcd8d06752bfe6918b8e92ab2a9c4aa4767977e2b82362c7670d89042e155810a95ef2bdc571490397722b8239ac73515b5233e5e88ae28de3233c37845198a322b9a46ecaff15cd04060808b56918b046c46246338c662b5a415c01f10551f5608d87d48f93211c481473b8f922b72267c8dd0e7501c6036807080df01b403741858302061217ec82905f9022e02481470412017c045430b899e0c2a5a5cadd15b2263c2d38b4f163e06b42244b2587022d2a58ecb251779245e4b18960856b2b644f082b515e11e066a98985163a362c6c3833b17cd018656c814700c11dfe3c0877f08a10d4e07080e316421e34416841305ba0d4c48b4c29813a13c2613c6cd1819301664a8c93180a1fe2612c1811819308e286863898430e0420187c4983f3a3c7368e7885af0fec16b4c1d85561a0260dc0b7026d028e051854e983308d411b8972982f06dc0da8270936b26d41854b718632101c5b88c1596b22d82609c27300e609ea306cd710c1930466a98b1c86e70dcc2c84c0f9cda39d22a2cadd15b21f9c02c43158a8a0c52606ca0d103627125e1c989178522d645e859f1169185e2b78602899f133c30b856c85b70b6c5c74b939c762e4a605cae7059e302a32ac9a10999166e2cd8654921326844844beb992a324c5f587f898172b9c5538aca981329cc5734c07855e03aa461c8c30615301600286a283c7078c0c089c498070adc09b4c01955a21644fb4bff8ab63c02461cbdf0c2d17be7178e31118617ba5feccf115b62b74682885b17d128165028b9297f7388c5f64bf981ca118a5fbcaa7105e26844228908878734140f98d0285630ac41e14bf59d1e39845638e750b6e2a7c3e74bf39b160cea5f8cf09164e3c2a5f7c70511c9172e58185ca974334845c749f793f62e844fb4bed9c722e4a5f5c2af0d452f8e6b88be286e70dcc5854be98bfa15ba119c231046609c25f3c965062a0e125f2c051009e21f25f1ce231b0e0c547074b3f8556099a596cb3f04e909861308b2d04c52f862b78d4897bf15bc3044bdd9c22388a5becb7d04ed2f6e71c8b931cc12bde5368af697b3206c5a44bd79cea2a7a530ca6d14c12f566c3831497a715bc6a48d5a8acb15941854bd1903629b441a4bcf9e121d3c78547358e6a1b443364bcd954e268438e4b15962a2b7206dc06501b60c925e5c20b0516168c16442b5856a0b5a5e4c67b08252f1e1618462924b011401c44178552105c4924bc597661a625e1c963109e256a1f5c41307d52f062038a0d14fe1e3c2a585e3109a23da5dfc20b17712ef614585d78bf2175a5ddc50d0a952ee63f386191712165234bc81b141a29fc4e246358c6a0d0c34b8bb786d2381a02ccad915ba01642d3898f161d146628c8bb58a0a1a4a5d9c6210d2d2ec64988450827304e456c4acb95ce29cc5654baf909e280a5d6c3fb02750a466b382911ad12eae05a828c946f211451b4ba996ae0a2a5d3cadb141e2b225d2c9911312186a5cec1990825173e40d85ce97372b84556868087330e641d484fe96a7340c5a98adc97332c2c51c4b538bfe2d4a5cbc5a505911bc640986f0924717c44914b95961609ea5bacae1154e18625b9ca0d108a280a5a9c56f11d6259a57bc81b0b311d0e3a1874b051d2ac60bd8af69523204c3794183900a148432e40598b6601620b6c16d03061a524fac41306011e5657383810f2927ce153828e918327cc4fa865880b32b742d3898f035a228a01dc03b00b118f631a86968bdf230414745518c7a15421c2c38516ea17ba3e7cb750ab62a443e7496796e62d4c55846e996ea1ba2403cb7316a6259a34bc3850d2d0c0e5b98b53100e0c0a2a2cb5316e61512363c3850d8d15761c2855c86272d4c189463596a62dcc31a44cf96a62dcc267452996a62dcc29445fb870a2dcc5a988070bf517fe5a985fe8acb2d4c5b98564936b2d4c5b989b4894b2d4c5b984a485a32d4c168456f96e615ba359cb730d65002e5b9800b1a76354215fcb75057d15465ba855097270e147274b9196e6)))) (q (q (ReplayFast.packedGroup 6 0xab20d2c9c5034a1662545c0ed0b212a06155810694e7103c538c58d10f513de1d5839b09ed27f61768392935b14844cac19b04e5242636889c291ef14844ca48918f8e1d8434048879a8e2a045ea4371893e0dc220bc49b082d0b5e56c80d505ad21d656c8bad01ab033406a835e82832b640a28140907f20fc52044ef89de2b5a3cccad9038206fc13886471835055e0a981570da219ac4e1478f837e09c23a4c78d0f891c6e034871a89df13bc21a8ae489df287c53684ef065614fc46884bf0e920e0459e872b16ee125419f884f106623da3a4c4ef065614fc50f8a6d12c623444278833074e13c41568ad8874f20741d3833d0bb913ce0348a8a89df1d24277832b097e2cf450a84e309e60e2c1c6881d14da268454389c5147e060417d81750e420a143c6805d164e18523a4c22d0a7e0cac30d8419083a20743a48ae50a42066c43f850d0a0a14243c0c9a116920ac4578846114a51dfe3c684248eeb1d8c3e386c68e9310d457246eb8a822a9c573413d95b2051409e46c78d022dfc32f433b9ae20cea2efc609066a2ff22d7c1c9138915be4b28c388ad7283442289fc86b32b5c63483588a9338f436344b99cea15ba243c8451211081610281e08907206c43e44819036221a0edcadb0546076a239c843111a2212225ce1b0c3a2eca213c4070db50eb65f2810e875311042f040eb81d60a9c2d74399909a177a1bbc40f0e92183a1a9c32711210c5632285dc86232a5c3e5865e857f0afc18842ad955a18b45e14215955215aa0f9c3c9073d047e117876309e904262868a7309fd00b60f9802d096e2b92016c1f3090200b456b40d7845a29c2057c9190de500b60168ae480ef29fc36f406f9aa60c52016cadb090607cc1a98ae115ba1b8401689310a9601bc37089310a96148440d878514e20ccc198893115c220d422880ad0376104c37b878d0846153c56c87e70b4e1b0a037c06f07022bec36d80d701ca2b643f3810880df24c422880ad036206ac15181bb00de0e2c209878d11e101be36d83ed01ae03942a4402d83e612d41a98adb09062b8425c802d08060e040378381080612cc25684b515c212e442484730f0a0ab443f821515b203741d4406f8db61bac56c402d83e612d41a984b3095a2b6c2418ae109721dd4598838b090a00b405682a3045a06ec209878d008622bc03b88af008608b415186e10a4212cc25684b515c212e405783ad00de0ff4205854b15b22c2c1bb8399022e278413f844b090d01de03b8845042901de56c8077023e052c1bb83ef04c2102c58541098b4e06b203bc0ad021d01be4228214805b0e2c56d8b310dc218e415181bb08261e3402188af07de042408f80f7005a01bc03b84268eeb14842418ae115ba195c18046eb908a085656e87e7131e169c10a46df8bd22ec2361c5d110ea11422eec835043e072a2cfc9310bba11422b5c62d0ad5151674583a089e3037455a44c192fa389a0eec04903b912be11684450886104c61443c3980e16ba11bc23709e10d4e0f98ae109720d4a156c2ad0d850e660218039023a0eb21c2c4490fd6167c41043778a122ed21a9c843141a2ab450189a3134a30aa0ecca21093e27344e281d9043d06ee0dd8ab0863b0c741bb41f389063c64572882f177228345708aad15422fdc54c884513fa11044d189a50786120c78c8ae515c22ee45568bf7108a20bc50689fd088207cc1c083990f8a10bc11a835315ad07ce5568441134626940f98adb105e283422089a3134a130426284af07090f0e5c881f30dc2206c417854503e61b7c67881f31cae1b8477c8d531d2e206c313882f1372037c00587bd175221843cc880b0d6e33c44dc80df066a18045d08d4d130a2b5c06e8f3d15b623941518bd11dce39b412d8d7d03362fd45f98d031c0e0dac1e146df95ba2ccc5e8454595b2175c58e820b131e0a2c5e58aeb0dbe208443681cb12261514307456f9d1e3a2c56386ea8a8b1f9432943c38bfa15bc3c0438595ae2b74370881b045a146447282a30a12096c1c28ad90bae082c3f3828b0b2e16842e6840f0efe19fc3ba864c870b2b5c4f080dd075a260420a8be483e71b846a98f3d1d2e206c3138cf11372037c0058adb1a7e08b42b68b910a3223946a586b71cae39b42848d5f1aea07cc2b68d5319e226e406f8d3f1a96357c6ba800b0d6e3be45068627105e2b6c2628add1a06343419a85fd15fe2d441e18ad7095e130447285091cda2e4472b8ee7045a14642908f3d1d2e35f45f9836b16e203744f08e0712ca2f541c28f0910c2112c6118c4b14710f0e56c87e704162d2c58f898f0b4e208c62641f39c36187456b8c69066a18042a28adb15ae0a8c47285091cda2e4472b822d0a32148479e8d7d135a2b5c06e861d1c3615b46a98cf11372037c69f8d4b1abe35d400586b717e60dac36083350c022b6c3de878f0bfa340c1e184b109862ccc0f9827b13c20ff4625478f95ae0a8c2b68d3f0c4e2bfc5a88bd512fa1e3c7078e111c0e2d945fa8609168a15bc405840e935b2b7425884c316660ac44f08a3915e2092c4d6454595b231f4105854510b612c42618ba102ca35f45a8896717e62f54304836b12fa2d943608c44989b18ec0d6816d82da0a3a625c24b13012ea6207867f0bd2178c2248ba8989324bc2724c4783da270a351cc950d46324a1a9c78906a5) (q (ReplayFast.packedGroup 6 0x66c37088e505622d244e28509030218540c7899d0f1a2ce219fc6eb06021484572433d8cd6272a01fc32b007d0cde50f86d509990bc6117865880f7164403d828c85db19445bf864e85d7287c36589a909990a762c881611615091e572819b14a5084e3a8827100d211d201fc03f15ad0566109828c82870adc1ff413982b2058459340fd892e24c44998a4102b2260a06aca0f13422712061c09904f21c8412385910482266204bcae714da234437d8abd13421dac3b68a83150a28fc3bf89d50851014e24d84970b82063c58580fd05f6270a01fc0d5066e025c06a8341067a0cfc572819b05e22b9c468881d097e1c6c01f86eb0a6e14f43ba80530882030c24484390b862854138878d099a29b414d809d03021b443658a3f0cba060c54082eb15062a1415882ed017a0e4c0a183f307220104431827305861bcc49c409795b2036c56c82b700d62b940cd84bf01ba107c09c887506be02dc058875104e2080c21c8097011e294c137817482872b944c8841907aa063c22e8673017220a449340bd92ee050a029ca1f05e22b9c536803f0a7a14dc37580d50e36234425f8053017a12fc1788ae711a2035438d803f0dd629b4029853d0a6e207420c89a1073502f61d3876b0eda0bac05e80e1019a00043e48512817b287c1788ae714da12fc077833d15ca20741f980bd019a010414e87c90de90a760c1839b04f216440b0829c874f2b9c46886fa87372b940cd8a3f0306212c158818f88ce118457840cd8e42060432a405395ce08bc2e1865b0162101201fc0d505e22b9c38d8341067a0cdc19f8ae50336234440e84bf1766063c22080c3087209c43c68bb10f8a0fbc536804100a600fc20e8a3f019a2a9c57340cd830609e41588287020e0aa457884610ce619c406687230b21063e1788bb301aa1c6c1a0833d067e2b9450a8899037e0bc45738aa70336234440e84bf14da1bec55e89a103062714117876b080a060441480b10e42133c3c6809d04161f145408595008230ca06ac0d50916063a175c62d13120baa1c9c92b081e16342bc4391903a152c0e5839b07e50bb6572819b05461a9c2de81e5051a2c9c0668672831f063c56b42eb8aee265a173cae70ec62b42107c211041e2bc216bcaef14610ad63c683f2831f0354572819b097e14dc29e818f01aa0bc437584bf143e2074393418f95b201ac15b80dd083e04ec16b814b15622bec52980b10a361e6415a8211040503be07780cd15f5035606a8ad682872a5c534866681ab0bc406a8bb3031e12fc178885081ab0bc457388d1097e0e9c1788ae711a2207425f82e700d60adc3e68b61083e037406a80bd07360bac1768393072202dc0a183fb055e29ca173ca1505e22ccc57388d117521104061881d097e133453686fb157a1b443658b49045e1db44028a83150a21345728a03033610e411382b117621e345758b1d1322107417385dd05da25ec4b885eb07261f1458b87e50722010401f893904f2133c1438829123a07d433984610e9e2bc41548032874f2b6403582b70f9a107c06a8139017a0e6c17580b713f9063e1788ae71552234422080c315b20adc0358963103a12fc5368a1f15ca196452f8183033610e4117876b0eda063c13980d90aee21d408c887d074e16c44a54851903a2854572819b104d0c264288308904f2b9c5368963155223445c2884f061e20dc4d0876b0eda144c5ad8805104d2ece57388d1055929ce4bd8ae711a229b450f854b119e11245394bb188322ce430d80bd0f192af655e8ae6975312fc50a8b3305e220743934b5195e22c2c14f82628e4f2b9c53688d113421bec5a4865d0ed61db42028a83150a213441487270e3a144c1058227061e1be42f54b3385e22a9c5734b1d87361f82163c52505720b1a12ec09304b92bee572819b08a927f64fe839095d7207430d80bd07361e3418a4ab5856e11d23c7c3f917791d460e0878e89530d7c42188bf0ff90a7619e834112950a6614e8299051911ce3a8860e85e30cac254847305e22ad429f8aea9563117c5584aeb897e2b6403580d515ca2b5c56c8b71086a283c1b887d7886a2b5c06d8b3d07c20f34209823113ae17cc0c087d6956b0bc420f8ad88a2f10d428b44a98a7e12a207dc0fb1563119415a485d856e26b2254c4a915ad1c5e21a8ad7167a0f841e6884f10fa16c436e894b08260fec11889d6895311cc50f82f115b201ac40e84bf167a107c06e871709522b9411889d710e91c5e21a8ae48d1308c438b41138c6218bc527811310ba1a22239c53f08e52a4e0a584328faf2b5c1fd894b0b62012c334828d014a042a239c473086a2b922bcc5790b8911ce2398ad68a472a4c78444ef814a043a239c2f115b21f34277830100d62074195841f09e2283c4b6840708e6148c4c38ad901ba248405c82b7026d1f3619587d685e30bc456b42e985d20bb417f477f955a21744ad44f795ca10d43498a530a1203e425144a98716104c3c68069007216c4322852a83eb16343e688ab0f7207d410542f185e210d457242f18efe287c116853f065613bc25f84f715ca2c0430a8b2f06da066c0588509071a2cf4173849505e203e425484a30fe21d5203dc0a500f51d6e3ad81fa8eff2ac4195871b156a14fc06184450efd2ad629f832b097e2ad459e833f09292ad629f84ef045a0db45724ab1919a) (ReplayFast.packedGroup 6 0xa540cd80fb089a0ac41548a1f10360be417b8829018614dc1638407019603fc24b871b080e24cc07e843314860a740ba872104f21e3418440cb8ace2d1406580ff15ae0394314862512961bd409c8a3e8197032c25f8ae5052a2b9c0b0829d050e0e6a065c94b020a0384390818104820a1c2664053831e1ed40294041819a03841f9804104f216440658b628583115c2938abc855302ec57382eb143e206c19f8ae505f20bdc41484bf14da234456b80af0e360a540618537058e101c0cd803f132210641ed83d506920bc44d3820b0552287c40d882915ca066c57388d114da1134158818f1386290c36a872100a602641a380b9009624842c882868553115c293891f017202640664287948e0f2a07dc4bf067e02ec57388d1080a2af2061c0fb01762b9c46882ac812f2b9c46886f913122b940cd86fb157a1dac3b68527080a1dfc5298a6b018620a404b80b911ea135207dc0bb15ce29b4468833f15ca066c56b80af007e12fc203871b058e0aa42208439086e060c16a85c30f1a09c41588b39008209e41428287050617041d283470096206c2c880fb147d0aa656b80af080e02ec57388d1067e2b9438d84bf141e0d4c19f80bb15ae02bc20c82a90832283c25f8ae714da23445728ad70e360a54163840703362af44d08527080a0ac45298a6b05f20b0404e80e1133211741f6435387de038455e89a1080a0be4390818109990aa657282c705522b9c468881b09550b56194874885831d4439084950302126c0c785d2852b2b9c11785c30cb60be420240fb964e03ea108c55d0d9102ee05d8ad6832f14cc20b40cb86c20d9c14a40bb815e02ec56c8ae50195052e1608316819710d45b8806b097e14fc203841f09e2283c1b887d705ee0d841af40bb817610d457240bb8a7e02bc25f80bb143e206c38d8407007e2b941a982330196052c10881bf032e17cc2eb849503020d1430a8521058e1b841588a4301aa014c2338139165e09541288104842300fc57283530dc2084429f80e5074e0a842f9820b0302268c606421182960a842f98181109a30342e385850b460b220a5c53f0f1a0e9a05dc0af15ca1c6c203853f119a0e3c1f680e1088600fc1a9878d05421f241fc40af95ae02bc24580ba81f70bdc33940b3816609e2057c0bb0a7a14dc572819b097e02bc56c806b083e037415b813b029603ec17c82f70f320fec1018ab10422115c28d89e081f72b64035813b02962b9457d835f01f60522057c2d5015d0f2e32d84630586217a1cdcae503362b9c25f89c50cba19640c182f1030210141178a6b07fa05d417c85910f1a09c413c830980820fca057cae7067e2344175881b0f921bec3b680af0a250bc6178839a85ab14fc05d429983720896381820283eb161c13840bb943e02ec4b1881b06120cfc46681f5088208940fa80bb143e258c40d8299095e070436e85b10a550a6605d88cd12c60cfc56c862d1312210c4ad422595ce29b417586590eda144c2bb86f283eb02ec50f881b097e08940fa8ae4844b2b940cd882683eb12fc05d8a1f12c6206c0658ad9083e01ac25482f70e2e13c41fe840b045a1484370819b058e21fc1b685050f01032e46682ac8177206c19f80bb15ce234457282c70196107c06e8b610abe2ce420582250955032e50f80bb15ce29b419f88d115ca0b1c0cd82eb103613dc2208437087228fc52f86590cba060c3c6822f0eda0ac459c829915062a14572843901961e342208ad911a229b440d833f097e123c426871d044e13cc4b885eb162e1f9449c84cf1052244448e8673168a063c154864515b2287c4c883cb03ea0b52279ca1f1036177424184f3078d13de19f8ad9143e206c25f872689572b9c53686fb134208bc1cd40bd8fa202f216ac0330e9d0a6656c8ae714da234457282eb143e206c01f83290532110421c82d514be1e343b687e10f8a103442685dc85330cfc50f881b097e1c9a060c78d07d902ee25f8ae5086a0b1c30a822d0a42066c05d87cd01ba2d8451c8b3d1672102c24a80f9161502ee57284350dc20a6401f835310360cfc4d08ad9045a2b94290819b056210d425f8615058e287c597837306da142459e838d092a268c4d280f904162bc41598b3901c61c843aa89c7049213dc4ea89db11ee09e425582c3017203042ca80bb162e00644c988ab0e9d0a6601f8ae5086a0d4c50f881b067e12fc3278a6d099a234451f81810daa0b1c5808615045a14840ba82f712161e3459c839b0a120aa443f85a9053201ea327c03f15ca10d41a98ae5086a287c40d84bf0dc20b1c5978615045a271451f85090f260db40c08b3d071a1c1c390878d00ba2ce4593818f053e251a14ccb3d00b90a5614c82948c83233453a892f16ed15e615b86408913235c30a4225880e10342208a6d143e206c27e88cf147e297c112828f089229c216bc2ab05ad11867858bcf136e1f7222ec591008209e2214c7390cd90cfe19f8aa715cd0b56220832b0c3626443e68ad915ce2344536866515ca10e4194878d0f8a101c20684fd122a287c40d8a5f081e163416a887b02de0bb210fc81b14da120c10f85850dea297a1ffcb170d150cfe556833e872724bc1c9433f954e0cfc21a8ae4874f0cac38d84248723204c543434185ee0a3219fcad70dd60cfc4f88ae5167a0e2c116832b097e206c50a82c70a42))) (q (ReplayFast.packedGroup 6 0x156e73686271cea3a3c7458ac7153a16dc2ad41498292117c23289e082db2c7c0b64923835a18ec0c4828e923b213c5bc451795ba0704032851692332c9c5a44917883a2b921d1c403074524564688a0115c5242e43289f302b123d6145882516b523662e3871c90d72684435464b95ba28bc58a41ff8c96000c166419183fe064414648c595b606e40ed48918dea2dea42bca2f10ad21d657388d1018500ee199803a90d729bc2b048578b8e2dca428c4030819209e1678ae6901f0c8407d480d866619ea2d7c1cd0b5d201e57388d90185201645e880c9007258c24142178daa283c10b47f18cfe02b408347e9817209da2acc8590ab10c6e01f831b15b512a648c880e838f02b40558b87168a071c254405780ae09e23f0c0dd129509ce59682728faf30d474647b590ae30f23d2cae7188213ea3ccc8d113422982240c4490d96246424040478022003c03685a716d6011a1a4c381069113b615584ec8f0f01b42d388028f030adc0358202881b2b5c1fd840d05191dfe56e84b712751dd60dc889888970cd422546a3900e259c56d45278a4e2b920e3cae30262054c20788d10cfd05560aa815311921a8c56c41af838e06bc1764771851616843c34307860e345c06f89b919e233bc59d8d188947288425142f1880e0bc21edc3db15c50e4e1c98ada8e932f045714739833629ea059c0150165084e1098adc8e4f2f4457344af91a62efa20ec435083912962578ad686cf12941b3429d8ea20a72391c7a515b5055e0ab8ada8a2f2ad456e40cd919a03321d4c51715cd0dc621a83a886370c6c1b8471b97ea2b5a29ac53515cd1c5e5ae8ae68b3f167c57146df8dbe2b8a188c31115c101de03b8ae286e70dcc573470797222b9a37ccb7715c5198e21f823513391556573855509e915865738663173e196227bc4f715c10e262b08ae6813f0e2404f40bd944602f2320c64115c50bb61768ad8865b0cb43f846c78d8e2b822c3c22b18510cbe19785868baf234c2eb46b991de1ae2166c2cd1d011bb600e801902b1008e011801f02b11b7610e861481930b0c13940c5818a032422746d180a2041a346ca2715c11a2e53680968d0b26845bd43a187423a2c74686271cb21a62299c53315c519c64488ae08cd70abc325466794ea29e457946558caa2b8a225cb530895025e04b8ae683ff07fc0178b288ccb2b9c11987948cab142c116864f95c602ac1d883b5012203b403d464996da2b822e4cf0d1e76248a2e2cae508b22cd422a45c18fd20022278c32b09e116c657180ab076211764d0845c8a7b0b0c15b893915b1107629f852101ad0b3674183c905990fd629e841d07e915e656c85a10c5217222bbc1b915b514ce17183b08a5f066433b45158a2a1352294c5370d09146e0a286aa8a0b28bc5a143c58eca2ba422a42e185c20bd2104cae30a1e0f14505416184120582156c8cd055911862308ae4805f07fc01781f689ef16545c4846289e72cdc0fc415f9042057c3dc44f188062d7a269c22f0ec616f20a6c653029a1a32257c78d12ea09c211bc6f515cd027e04f823689571bac57044a994be134c4e6446795ca1c14230c2f716011176286850b0cc5113650689f88897340c56e8adb19de18fc5f44433926e24fc579441795ca148452b40898b220a342c0808914710b7e16f82f486eb2b843b186ec843f2b8c4b18a6d143e2ddc467821e86c73a3454e428385060a141b1837506f60a320eec1dd051909fe0cd82b704fd1036053898083eb19240fa440b94420c220a0cadd037212fc0a043ff8fc61fa430743db8c1e2d9a1eac2a30b2201ec0bf85808797210c4cb43a795ba12fc0358578874b0aac1178680873716cc5e54367866a181c6868ba118210d8621c84370f190d4e51084cc8693100c278434795ba07fc19fca6b0e050ce650789f886132b6c104804903c506ae0d581af08a10bc64bd84030bb90b5648c86f08167170c2c880b28583354c4da42a995b202dc601429d84e21bdc36e429595b231fc46485fe850f381c225424195b614bc1208b171631090656d852f07fd08762208c0c8433103456b418f8c262b6a0accd171a32087456d863f15ba21ac0ac408d8142023413a4161843217120a0c20900c607ea09cc855149d04de6348ad715b231fc464852881ff2134462828a81fb16344bc40fb8ee2127c24a403f865600fa061cae714da030a066c843122d032e3e4828a81871bd432c40bb905211c2057c6590cba08bc42f40539e1626c4230403f95ae02bc01f8ad901b602ec5738a6d067e2344572819b056e014c2208439086e060c2e180c304e1014e05d833f15ae00fc02980ae818702dc13940978a261962029c4bf15ce29b44688ad901b62b9414a82b700d6037420f814100c204dc05b809715b2107c15b806b05ee0be4146879900a5025e2028abc80a7275c138403f807e122c061404195ae0a8c5fa403f807e02ec19f8ae5018601041ef832907d218b425f8ae714da234456b80af0e360a5404b404181760cfc5728ae711a2066c25f82c101f60aa450f80bb067e2b9417c82f7097e2b9c53688d115ae02bc38d8295018614dc1638407007e113402080bb15ce29b4468833f097e2b9456b80af0e360a540cd80fb089a0ac450f881b018614dc1638053015e0d1419c849701762b9c53688d1067e12fc5728ad70e36) (q (ReplayFast.packedGroup 6 0xb0c23140f181ea03c219ac33517422bfc57e85fc864726442188b5907dd00f6129825b020d00c601e803106f21c640fc4269864213ec4878ae1063e1e34191841312e60c6460c88490132161c05c8ad9131e11cc570832115d22b6c4b983230826161c56c898f013a13ec4878ae50a42306418f878d01360a6c424840703362ad430988f90882268c2e38a6b04162f2c2d185cb051a2aec0b1826888e72b74517872d0fce169c1be84730ca620940e6820a95d325cc203804f0e1907de0fb8adc89f725cc20384fb15b6013c38647658eca2ba433944fb95c20c8458d8c1915c22b9429089730646104c14d84fb09ea11042c3853515c61afc5bb86cb0a1a30325bbcad90736161414543a381560e8a0ffca9d03fe3a2a5b6cba1120a0b425b5cbdf120a18225b3c43705f2236a5b1cae5096a17125aec5f7171919fe5718a7f0cfd2d6e387885c83df07bc5794b5789e62b6a1bbc92f0e820dda5a9c771130903c618680f115251cde290822d0e6d2d0e4c789209677206c4b188849673354c2b68d5b06750b5616a828a85a30b445d08aff15fa30ea59bcb1d1a1a2bfc5348cf118752cd62c285c68a8718045f08cf10c7e150c6774a658d662992599c6a30ee21ad44c28b3286272c741894a5f9c7e2d5a4f9ce3f171d25f671e8b8e8d7b25f435e496592fa38a24a6c9650d7924ee4b28e28860f0c1c6a54915860e3532005c3070015037e06f8d4a8ee3037c6a646a381be002a301c6a30c05182635186088c031a8c6a44335866a1802303c3350c0d0b4616886008e9324ec56e44a988061d22211c94d084501ce0398adc83d7297c57341e983d607a2023c323008d04b609684a886cf082c3b840b3803202ca037c36700dd12be42184ae888b1114571418b837e062a226c32b08991a1653689f28a37146c56b463b91c62452073c68515cd028e07380a28ad315a456c413380da0b0c099863a8ea708a43a9403b81d200ea276c0e509d905b60d6816c8e1721e4385496190862582596c37f08212c5616d8d05060e2cb2342caa70d09173e682830705b62c546be82d3165a2fca0b0c1610b9d299635a8a6496672fcc1694a6594ca0b4a2f0ca2f0bc12cb66a689849653354c2b686b693fb27f456e4b1d85a2181a58dcaa71342184a58ccd530ada282a58ac00b1a9a1ad2588cad918fe23241894b0b860e34fc0058d4b0d6915de01f8576960f0aac36340a38706028a567cb1b15b529e656b84150d050aa656c841f05512826033813a93e32c2419442438fc6090a4f1c40706420fba485c32108490aa656c806b0551225e1968270897b02842c04317897a0c5a34dc69b159d202616184628cef2c1c44b44f395ba13140cd8675056e01ac27945cf95ba0adc404444594fe173a0c5c1790316111433b47e194f22b9a06ccad701b20fec0538ac08cbf197c5c0864c8faf396434d87d68e972b642d087e70f391bb63f08ad688d33c2478589dd08d2345c68c86ed12162f3c56d874b0a87216c56e452f8f521772119cae1091a0ccc1988aa715ce08cc297850d0b2613e2297caa709261234199833113e2278c2a1881b15ce08cc5048413138a06042978ae494132b9c2c9830091db23b457347378a16188629f84350a0114ce5f68b930d421882208c4110a6519d656e806b098a2822136cae505f22c02135cad7013a0102134c09d0cea161c05c82ec848709b4135826904861cdc58b8006884708642118ad68a5329bc3d24401806a00ac10042a58a220a94200852895f70c8429f8494915b218c43788ac95df0a8c2de4aeb815616e2568cadb143e16143344ac595ba2b9425b8a56956b20bc25b89f685cf2b9c46882e695632b944178a2f15ba0adc42e819b025607de27981f6952f2b9c29086eb045a14d253dc43513f129e621a8974889b21242264a75880e0c645b04a7393421792538c145162129a656e8d030c7e2372532c98517e507b60f681d30d21298610c87c494bf1c3c21744b3895a12cc578444b88961822273c4410a4e139c1c4466b8cd60b3252bcadd15ca185423880d300e510ce2198e808d1310fc3444a478806030235fc50b0f6a2b8a35ec6bd0d7e1a8471349e593ca2b622fec3350bf926d60cd89b49463208c42288a8944f21141c24a1b804e1c3a504cadd0336286a47ac6f70c3507a60f48a0891bb34345d0488391a2060a131c0ab04c62f9c44147f195c6072c4bd87f0827318bc318813911e913a629388ed09d22372511c27916f9053656b814d0d0516b605685ac842b210c10a44d7931e135c3c74a0b9abe35d24ecc9d313b22bca500c5c7067120ce70d861d17f51d3653688328e8f345c68c87470e9a2bca4feca2f08e525b64268b7892172c8c48543b792da0eda2b2cd3f0ada15924f9c50d170e0ec24d6ca6d17b119465068bae819318ec32880b9019106460c08a4317462722039c19b005e23dc4d68073032124ee0cd806d127611d44fb49b5936a2b724e5caa715cd26d626281f69363058c0824999878e14ca4c4caa716f125d657385210aa9259e6188ae68ea70654398420d841a1d4c56d426784c6099c2868c248993147c2648316927f2b8c055850b0a6524ee036882f0e4a07da385c6d50e151e763ce8ad890d721ac573443388663a0a3ffca6515061ffa239cac515b9116e22d847289770b0c15b84bb15b1) (ReplayFast.packedGroup 6 0x11242fb81af09a911f65728ae30a42035a1a3cae50372047c25b8471105218542908a0d033613444c78845144a27ac4f48a2b145e11f415487c10f9622f445c8af30e52276c15389cd155e0d1c40886cd04161c22279c32d02e913464c784d088fb27ac363431581162b6418a8adb1036175c53f87c70daa2b4450f85c713890c56571852915ca0e0439b41c595b217a42fb8791038a0bb214cc81913ba270a05bc98f1161022e294808b086a2b92045c0b70dba11f4305881b14fe2b9425b819b0a422834238861514d620a43bb811f141a066c25b881b056e03744228315011613cc20f806b145e22d43228299054e1eca045c4d1116227a40458b48862b26444c386b116aa0c5205bc3310c16203457284b70336148453580b68dbb182c3dc8ae48c1714a456d8a1f08fa206c36a8a7f0c1611044e2460b95b61b543e38a1f08fa206c53f8ae5096e1b743ee866900a2182c1c088d5071a0e2c03b829d11ae271c57f460b95b6287c3e386d50fba2b4411686d514fe2b9425b86dd143e206c1b6860b0dea1ddc20e85da88fb2b9423e47b989d614a223ec52915c60e0439b4465908e11f422484648f0324c42f48077088a2354530418983121fbc3dc445f8c4e395c2ae856f0dae381c707883303f105960b2845f0ff11cce70788331cc119c62fe829519e21f24338457f818a286a204c8e10e660a2a112c19b081105d6572870504da09c205bc2b70a42066c0dc84b716b61c3c05a80b7044a05d451d4073936a01cc034870e80c7018c4ca82c309ed0aa641088b1105219da0f4cae5098a2b6420f846104da066c15484f303d2305c3c044658afe22020b2c7f908ca05923e7c1810cc51e1e0058b288adf381c70d861d0add110e56c88c918fe0a545b541779e123c2c430846b1809022e45f88bd01161d3a0bac271088605dc0ba450390ca2c8c28145839346160a09fc97d027e27ca397c021003e006456b80dd10a10e462e383908e4b1e1c2e546f3945e27da2aace1b0982155233cce111c46281231ec61d0c790a266b482891acd182e50f84cc8bb72b8c2078bb288772b94573865b0876149c53545558c3a30da08fc11f0a532b9c3b1886a8a2b1a1c4e989d08a072c4c0ac43999c0e140c30589f2823f047c116416f8b8e0e620b5c16f02d621ea25ccaa714e507e673681f91cc239e43e784b889f7101c209833c8047008c60244eb896e10d4392411f823e2b92188c16f15f5047e188811f103629fc0cd8a0d15ae303454387a903021b3456d84fb086a13aa27dc19b0a421534254872f0f6a2ad45d88ad902860adc5e484fb0dee15aa275cab50ad62d4456c43118882268408f89a503362ad456c8726823f14845718bb5070214a456b840306222b8c08f843513122b8c38b431195b62a1c40e8900823f21142908bb5070214a40cd8a0d00da047c2aa8aa70de6195c46581f705860adc0048ad916de16742d184eb0d9a27e45b989390e120c445578247144a227c3e086790a2a235a275c28b09d6176c22b872991ae1ca25dac441134215525d9c5e311a611425d8caad149e03325d7c5e30cfd2d4615b84fa956b1ed45a8472583722ad227dc06d105e1c940fb42259826089219ec4fb0181085e56d8a0f0daa085c19e472d95b633bc432872c97570cac2af4ba98c2e0b3a5cfc5331cc12db66868b6c90d72a9c4354b938ec62b9a2accd530ab12ce65f08b3897232b9c21a853f12cd2e3e56c8647055209c24c4c84513112e3672c8c368e2b2fb44f9451d941a171c4fc4475892211d218fc31f0e29052e28e842102951ae626086b8970b383c0fc4b518b461e3a54ec4fb084915665f0855894bf2f8430b4995833613140fb4929978a0e7a0fcc96503f1241e071805a91df2fbc57348c38b22217a420c8410de519d62398ae48aef2b742bb8674910f0adc4ca47cf9cda189c73a8e8f1d161f3a42acd530ada230a0ffc1ff1dd9204e5758b508d7330dc4948a5e8d3715b444345599ab60b3e2b68b2a80531a6c54e4025852600940148ae115ce2aa40e08add037a2b6c340862f059e283c2ac402983822b740de8adb15c22b9c14985130eda2b845548855005103f656d8a1f159221e407e828e805328bc46c402595c200a40128293120e2b9c28988ef171a2b8c15589a714da204c1c487f112221ae2483c029004a2b845738aa9170a2b5c483840315012e165c28ae2971b2b5c48384031501156e73c8e630ab513be56b814509dd2406055890097131f1c16b489191222b9a5c0cad708a6043c53c805109052dfe4268ad296fb008400f801905561f1c03d8ad680af020402b4b7b91fe056249dce0f127507960dc81e496ef2b6c43c828f0b1a19b216ccadb0f8e0b6259bc21907dd2bfe007870f02e92bf6708860a948b291452586c695f705ac44047d78642101c57d469b8d361f5a57dc53f0181097601f832d15b50286050825c8a53143429445718ae22b9a574c271078e0bd2379c8110de527965d5827c93a32744147416d95b2169c0b689e4884f0c84213404d95b606e424f804c95773c244ed8f0a956b127c57d489b866a29a4678472d98762f7a2c7cd03166d07e661b8a5f027f1a84711403595b2107c030402b806a00ac0fc40e995b203a409f4473905e28bc56e82b70336017c0fb446395ae100c2c743799136224c44240f5845e))))) (q (q (q (ReplayFast.packedGroup 6 0x180a09fc49d05490216487808482571ae42aa4121866a180208fc97315d1040e50a87a0813f2a643e58a1114f9022e5178b4e80fb168c3cf4073908a0a3c22487ba80c70c4c5d0403d982a2d7a013c09f035e01cc2948027007a283440d808b0bae0ab4090807d0a822d6403189f7020608641bc407d8a52027c01381af0116175c090807d154e018c08f4103941a2b94294851d13f2046c314844102560fcc27b8b0105860d344ca81030ecd01f6294809f004e06bc04585d70242047c0d7852915ca009c19680c50e1e027c04585d7098a03843c4878d182e2c0430a89750a9a0a84331882900ee060403e412190a621342e386cd0d2d047e01e809f0a5206bc013808b055a30843c0832d018a1c3c40d8a0d15ca131453f811f04321e6c04684410c2a15343bb82f0823f027c29481af004e022c15685d7018a0cb45728c210f021f1446a838d08261c1460b82a1082e198c5808181105201f2046c7a9102d022e062832d15ca2b640468b8e807b009c0d7809f0a52013c18c803d023e018c156808a80c706bc1968529018a1c3c572819b0a42038407287890f1a119c60b890300c6063414684f70586304a045c0730a52009c0908b590632101c1f981af009e00f408f812b0115015602b878b1302015413c412b95ca14a422089a3134a2c04105876706aa13dc16189948243027c29481af009e0c6408f85d7065a2b9420383ef0f8a109410e899111aa0a840da84170cc62c040c0882916ba01f208fc0c515ca2b640468ad90c8e2e3c0db8ac2811b03740e2408b941a179201ec027121e2a9c556811f007901f653f8a0d1036213407f82990eee18a45c1403d813e29d456c85d70a5206bc1968a7f15ca1ed44c785210336031410e84fb03d61c3c580884b054206d433188d51052082c1cd8b5d019205c446b881b138d009e634809f0c4e2b940d7885b00e614a478c8e1b0f6a009c290819b1afa00f42eb898f00fa31f46a9808d013e009c01e80730f6a175c0458528811b381c50682ad108a18744c489f9098e3a5c379851d1e7a110468286290b461f2453582a90ce233c42e782db162a22dc59c85590d822fac5a68e0f061639b42a48833050e0e64364855a8117263c506884513f2147422089a50b460e6c43982a880fb027c039803d0bae2b940cd85290a4206bc01380dd056e283442289f713f2131c379851d156211cc22081f70c2a29ac314822f0256048460e8275011a01f45c0403d95ca066c039802715b228342f2844113421c9a013c09f14fe2b940398529121e2a9c08f85210336009c2eb898f141a206c422803d145e1f9c1be8a8906e21fd441488230c520b2c0458ae503361c9a045c777124500f629481af15ca14844878aa7007a038c3c4868913e900f64878073154e2ab4013808b013e175c57281af0a521a2411681e115ca14a411681af0546027c01e881b141a009c4c785d703361484487811f0f6a29fc4f3813f0f521b343be87730f1e082c1cd864d08ca032402882c30d3a09ec126810e83c30dc43fa829312cd04fe4f38696811714a40d78ae50336022c15b80dd15ca066c4178ab1027e2b94290882f156215fc0fb413f83ee08d433d813507d5022e1b88726807b04fc013898f013e175c487811f0f6a29fc5728529141a206c422803d0f120aa4439839b011626944e2403d813e206c29481af15ca243c5568aa714fe013c2038689054608b4020826b007a095c1268739153a239447b8c3f036e11040f38a8703c104fe5728529121e2ab40d780dd03d1009e2948ae503362a9c56c8027145e0dc43934027849e1874634860700e614a40d78d7d10b62c445d08b330ee226145f98e07129a386c5a6854915b22ab474b8aa71e7a243c04f86271e32341414a85591c1e20cc09f86d7004e100c22f402781ba3a5c79e862715ca3c640fc8e5707022c940138421105e12c41b8850709fd093e29481af15b22b9406e8aad121e07a210ec43d087e13ea10bc55d0dad07a6203868904d625cc5e441c5887e07a204fc09f134211045718ae50e0d0316572843d04d9027e0398529013e1504506884513f1027e039852913122b942908ae30702151a013cae50336148415b809f0db607dc06280270e1e1c144c4842e835f2b6c0d786d5038a29fc10e41c580e606bc5728adb0882184c58d8ae3152d06be56d8adf035e1ed40e282170b0a1d8210bcae503362b6c0398b1b0f8e1c9c3638ad8838b2b6c0d781c515be1ed42c28760838b01cc57281af121e047c53f819b15b62c6c36a87c7042e26940e2421780e62b940d78529121e047c3da852103362b6c58d822d11ca093c393827911ee2b6405c82c3131e082c32941c58e4e085c56c898f038906be0398ae515b62c6c571870680e701cc29f852880e701cc57284350a51022e56c86cd179501ce23e881b01162b642eb831503722b9425b8a0d035e097429484710c2a09b42308829068e1d8c4d08aa7099e26bc4cd80730aae2f1a1a3c5290e1e153408f881b0bae29fc4ba8b9100ee0a8457f884d01fe290c314879f11ad06be57284b7141a11f404583470a52211423888290c2a206c53f8777035e047a2abc62904161bd44d7434781162b644c7831515ca12dc506847d103629fc5738615108a047c15483470eee112411785570a9a01da23ec47d0a5106be56c898f016e) (q (ReplayFast.packedGroup 6 0x2c0a078c30d083603c2277c05109dd0c5e29f84210a3e0c5a154cae714da0aa45e6876d11be230204ac181141e2712047c08f0129009e0138ad68dcb1174050452f85a22b74681863f0dc907c610c84030a5e2b8a096ca03025a07c444588848f232b8c4b1852e85132cac14445159452286428a452f903614ba3c5c97f0df51e0655386fa8ee70aac019405b8666070402d472d866a1efc5e98d3f0e5a17f23a3c0dd14e11d1602489b08e73051c02482a3133e252c10c895c8dd3250c4a286e88e67037420186828e5b009c68144bd9736289458b4093812612f2351c81b119e29044e64027804e2b82124c249147108765b4821c8c8316443f443db8ae60eba0f4cf0b1e1227740f4431d95c2009c56e831d155a0c7a0f4ca1f03d216344b5438582561a8461b431d95c22ab40138add145e19444d289a3149e03345718ae507021cda10ec21d103e0c720f3c81b119a210c4c38641168e13941ed892b03ce28a450b868713b20e1218ec6a3063906be15581ae872329fc1c84729842e30b43578ac70dc62da41188681063b07e415fc31d09560afa387cbdd0e1712745db8bda8e1326845b946d592c61b52375c84515ba28bc2e685048dab238c52789608d3f103c34f860e8d572d7446b45d19322261c4f141539cae2fcc1b58313042215543f98ac70b6e2f7c5b28ee702a5162e0a4834089c32c9c1a0cae510962d8c086c1930681029e05386ab021a0aac27042cf8bee174426a42799aa61b5416741539cae2fcc2aa8ae30aa209e40a981310b161092372cc3b0d9d10a62148ada8dbb066413846d998fe163c6818add052a05f44758bd28daf2e1431ac7f3158e2da43738231063a07e4340847308d2207c54f8bdf0c6910a62c684288dab163c6818add15b633bc31f8c3b17a51b463138c2c804717fc01146b398fa33bc61d872d004731f456c8bdf0046112a31acb650d6517c670d84c10d910aa62d98bcc849b18d4373824d057e08d42f88ee70551002e183800a8d9f297c16746a98fe6180431386a889872b1c261426d9aa609b42b646cd95b2263c0b644c38b6e130a364c61d0c3d1ac670d8bdd0d61109670d867b0c3a10922bac57515b9127657e8b9e854b2da4152849c8d731d1c4a486e88aa3386c2a8449d849e1a0424e46b7945e2c7a35ac40f0e8a079a359cafd173e39d227fc46909fd1ac630e87148d5b18745ed46a99cb22f6a004c7ed00111a8e78685f0884b08442124545969a30dc3f9835d0dc608c418e81f90d022da456385451d2e39d45568bdb1afe2f8a212c549186e1fcc56385b717ba2f6c73a8a9f17fe1b9c1188425063919165b4868089872ffc3738231057e10960fc842508e50c0e69f84c284f339d413c8ac716d213ec118831d03f21a0423987430c8a207a037c06f0582384418140d9803e003c06c43478c0e0d1c264469d8b1e2c745b6424d9e260932239cf1308e517c678985f0843b3c4410e46819e2211ca31aceef1df91526708896484633c64118424f9e32093a13ac54904e915762ae82748c3f152436441218242187a299c5331cc5150e15586808a0f1b4456b44ff8c6a13fa261c5430a0d047e172811e867b101c19e410382062b6a19cc4350671112e5b5844a8297130c0a540b3804202ca2a1c0630a8505c60318d050bfe150c0b88adc8cf70dac189461794ca0c4a0b8c617120a05c233cc8cd16a919c65738a6315061972065c841019519862d989348cbf1ffc573464795ce23a44d3838880c7018c264464587922a7a315cae70c56198231ec9a116e518ae5d1865a86530dfc194460b95c629b4315417d8242356a046c17d011918164d289f88c07214c4fc4601981e09e2130c261076a2a2c1d841d583aa311a2e7c03f19e1129e56d8a1f094e19a22e4c32b11f515fe5098a990bc9116e69f8d530ada116c5b245639a7e33bc0b8856d1655156e3758aa9083e2eaa2acc61d186d0c7e42286f283ff2a7c0ff8eed063e3bf4154861d1251155e2b6833a8aa319e47304541908a22221b1cf1106c514e651789a110b22a94294ca0f1405141e1678ba911d605c227fce1b0c7913ee77c86e68993181c44d44c7922a26121b1c2a50b9107ce1b18eed1dfa3c4c12682bf046a17c478682a903e62fc224ec235057d11f64a58aab14390d1e1a3833488e73c6430240eb81d62f6a232ca7f10360faa22fc9a311f90c7e2f8831e88b72f7c5bd8b6a884b3b9c40f43eb95b62a1c59a89ce8777211441d431f843a0c7a1ccc82f145e295a19cc44106710e1e496853886fb0eec1e08af083ff3be45728f111e263c2478588611dfa11ac0ff437795ce2a0c173403595b2037401a434d97e615ba1a3c90511b90c7e0fc831c80c70b444828062835f0b0c0d7431595b60e4c367845b159d0a6677682988627386c30e86c085b7381c39942b99d160e1a154c6a91e1d0a9652d86e48533296c78142799cf63a4213ace790db109b635186b684d71acc35b425d8d461ad2005c00b0d69095e35986b4849f3cec356424d9e76158a11acf3b0aa108c679e86ac843b3cf42b141f99e7a15420fbc78115c505b60b68adc81b3004406c41e98f8e1c2a0f3c92b06ed07865d98ae2838b0ae4264414b8a76052a0dbc90115c504b6092812c8167003405941b586fe0c7a0d7c65f15c106365b38ae4831708c40c541718242) (ReplayFast.packedGroup 6 0x249c593828d0d960abc05089c90556207439183da8187396469f88c908062b6c50f8ee718d239b47038cef15ba340c31f8565093a39d4300835d01863c2c5f889bf028a029a06cc95312ae0f3456d8917043d030e56d863f1cb22b9c37a8ae1119215b47038cef018635f41a140c395b6287c7738e6d0d320e845b48363103e0ae47408e830cd61da449b8b170e4502263178ae080ff2b94056811915ce101c190852712a6256407282c515b22b843178631035e0f3c0618ae3014601fc17182e50b221bd42b8871f011203642e1811c80ff030c57183cf01ca101c1628ad9015a04645738ae10c6218bc4d581390642149c4a98959022e0b1408c8ae701862b8c57086310c5e101c4a9895901ca044c37a83d70e3e01fa08bc6f50ae2196438f8685075e0f7c1bf8297092e126c04483c1022e0df214bc0a315c218c43178ae70642255c4ac83cd15b6236441784950ea214e456e411d852e09c208bc9e1053e114a044c1af051a02240c985c3004a2494560811d022e09ca061c11915c218c4317895312b2030a1e7c11915c218c4317895312b202ac0618ae2858b18b45704139815a0464573852712a62564220865914da2e1c57283cf15c611045738407064203941e68adb15c2028c5668ac1004a249408b811d04e606741628a4f102204e21e7cad90c5a2b8208ccae10c6218bc2e3895715c218bc1e68adb12b218c446c882f141e02b43168ad9079e0f44293895301ca04641ee8ae5080e0a84365866f0826174c0ce804514d6115c4a5846b07f50f763da8a4e87a310d457243cf8a7e02b457183cf086a2b921e7c52701ad06be0a38a3c82272b6428d81af027902b6056895912a62b843178631079e044c4ac83dd079a2b6c4ab83e715c218b456c895912a618bc31883cf07ba02b406d83e515ca10d4203853f12a60f841e843e795ba28bc294411395ca10d41f3895302250f9e3838ae287cb255c1c0841315c60a843788a4e87c3046449f43dd95c218bc31885c6815b25644a98ae10c5e18c41e780ad07021e6457140ad95ca254c056873715c50f464a9866502322b8a1e7cabf15cd0f3603d8ae080bb06f402e411180a204443ee8b94876308bc58141fd8ac2196c57284410a4e162a03dc1fd15ce01ec32b8adc842b2ab410a4265837a038c45741fd95ae0a8c0fe88e7079a0f841c08ae315ca10d40dd84130086206c37086ef020d07f603d8add0cae08b429f836d15c90776071805a831b1c0c15181b90816060e15181b90b7e077203dc07b045e08b457284b715ce238c554862b045208ac56b85ad03062b8c20187590b860f1c566840501622bb41d84133831a170a03dcad7054604cc424832107ba0f3c1f283e700f607f401385ad0a0e00cc32a8a0d100507f61b68ae480f704cc1f383cf07ba01ec0138ad715ce2aa457284b7033607f2099c1330a7e0f7c1e883e9095601ec56b802715ca12dc0cd81fd95ce238c15185ad0b7a00cc14680ed03061d9427383c483072b9c4208843130e265c36a84af0c621dac43a413395ca066c25b802703762164556807b15ae0a8c5068133086a0d8457388e30b5a16f40208183042a2b8a099cae5033612dc01381bb155a01ec4c38ad7054606e43ba849f042a2b8c055840304ca1e5432b8759078e0f14381828d03fa1dfc0fd86330e8a04cc56c4215919a044c06641838546100c3ac846300660f1c3f6828d0eca03b4273407b95ca0064010801f03360fdc56b821506661c44036880d0c5a066c013801900420a8c00f807b0a1a0a140c1850b055a2b8a0c1cae711c62aa44d080af03060b0c3f4898a87ef2b6415b89e4876f2b8c04189330a961a0a10ac215004e2b5c151894702f62e4455488e30032008400f807b0a1a0fda10ac02715ae0a8c4a3817b17222aa4471862d03360064010801f00f60a140528271159a12ec52a80c7016209dc066821500f20eda25dc8e30a1a149c26e883687ef26840c180b282d30634138412d8032007c010807a82272b844ab8a0d1676253c569816910362564316862f15b2171c42b83f7111604b457281130a2e0a8425d853f045a14842098963086a1884180850d0386150225dc68b15cd0fde4ab894f15a605a44ac862f0b8e194208ccae5086a14fc0568521060102b6570862d15b218c43178957129e14fc0728ae5086a2b5c53687370b0e08b443f80ad15b6087c203832107ee2a4429c8a4f0a26255456e8517054212ec42f885d04e2091408c82de815b29b457b881b015a20d40e580410e9a27fa3c8c4f90a1a171c3c8472b888229ea0e1c50d0a161cac0e186f88dd31d3c4d645c58162171235cc6e90d7103b657c80ed0d091fbe07681b68cbb298c57346378a0e2202144cae70cba101417b8ae4833f238c5734173804e34fc63e869d0f7e0a220b5c16b0c6e067c0b942df8a4210d458482df0c4216441258b8a8fdb01440278802804731f401147dd815a2e02042c08517761e923e5c85311e51ebe42687ae8f830e3c46687c48f5f1ebc1b3460b91a2182a3ddc40f00a21cd22bac1d30ae91ee60ea87a913d215d40e981cf13851906572852114d619020b9c17310f51ece05c852104e51e8636583f88f3f258c530479b8f8603f22abcd3f19de26e456d863f11ba155c2fe8a5e8aaf34fc18389850aad1e4642787908ccf25c4333451f8a42))) (q (ReplayFast.packedGroup 6 0x26944d18aa115323be427c850d1cae28346be8ee715ae029c30e8e1b0ada354c70381271c0e28bc57383710e0e2b8c42286f30956189c3de8521045a13d446a8e6d18023a5c2f089a513463be427c850d1cae28346be8ee70c3a386c2b68d530f621eb408c828b0ec2167c69f896b04d60d2c36082110d5e1b8c11882bf03f21a045b48607158e037c3f98b190699049e0938e07103628bc6008e97108a1bcc5508a991df217846be861d1c362b5c06e89710c0e09b41a586c104221abc08e8bf30ade1fcc5638b690dce08c415f81f90d023c2c55d8523179e26dc39c8240824f120c2ee81cb0b32049c4058861125e24ac46388bb07fe181c08e864d04da1aec5f98b170d8233c4108872d0a8904763038b531632132406f80271a7d04665738521045a0dc427a838b0e0e2b8c46a881b09f2143414985a5172e15ec0af896703322b6c45b886d0eaa20d42ea4017802e2624570403180622b7208bc41b173104563a984f2821b2b94593884b021a116207dce6d0c4e2f5a077c40708f903663f783b4819326444c3861a802f005c57240bd95ba2b643f3816c814f0e342c3409992de0514142839505f6029a049cadd074e0adc109405d863a2b5a00bc22d0a4210d429f80d901262b6c0dd853f086a148400b8ad715c2026419588d101262b6c05e8ad900ba03245d2850113422a9c40d8a6d16921d346068a0d030203bc00082f9018a27c45b18add07561f9c32480fb11a203945fc84f714961a9c41f40fb8f8a298431c86a30ef61a9a077c32b01821e3413884fd0136103c00184e081b32b8c06b40c98656186c4d0881b14da12d4006801101c609940de832d148e03ec0608a6106aa23ec56e84fd119e236c51087e70e9a103c0ec819d13da05aa02ec09901262b6c05e8ad9002e14fc4d08ae1154e2b5c40d8a6d11a20cac290843516122cc447d8a2106a62d243a681810cc6104c3c6805d008613843538763135e2c1c2548220817b005c29f89a115ae1f341978b31082628343e784cc8127032404982a715c214fc00b803f15ba032407787e7141e29b44688ad701320cdc2668181083a0a1435389470b020aac27684e301fa298405040938a7e148421a80d715c2005c01f8add086a283c53688d115ae12d429080bd10360bac0498a3f0f521384001840f038e13f4305845112e2036452089db13aa06cc0d882430bd613644c9836e81df26a404940d98a42105c22c882905f2159c3c687731489024e5708093134e082a064c0170a7e0cac4688ad701322b645b084fd126625bc56b8099002e14fc56c88d106560d245b0821914da00d421a8a0f0a420d044d086a281332b8456b8025155210740668ae2812729345288618802f005c56e865715c101561058b0f0515005e00b8ad715c2261c20e8ae3155200941e5401781b208b40cd84b70a4210d429f8ad715c2107457188d100aa00540008011002e0cc458482dd0b520bd453688f51052264404984071216109c0728ad901322a9c116819b096e292c5ba8543101223dc461803705bd02664aa891f0b461fa4064824505be058c320409380aa005429f801715ae2c2447a8991086a148406c833105ba20a420e8ae314da0bd44688093004e1074571881b045a148453688d115ae12dc29f8adb054606e44d08845141a07c45a0830907da2f24353828d01ca1c9456c409395c60eec3a689a1081e091c5ec89270356235a02ac41d15c6234456b822d033612dc2908435108a0154422841d15c62344570822d033612dc29084350a7e13ac0898adb0ea22a9c3da8bcd0cee28ac5128399048e29ac08a8829056e14f417f8ad90f861f440c3860f0126159c1508a4b022d015602a841d15c608b42f98181141a268426640558f1a015456b878d083a2b8c5708099053602741c6854f15b20bac0654099883a2b8c56b8521086a09c40ee83bb048e2684374405595b60a8c0dc881b141a29b402a8ad7004e2b6c151841d15c608b40cd84b70a4210d404e838d0a9e026404d80ef0b7a2b6405c8829168629ac524818d0519015613889a1008607c40f18055067d045e105880881272b5c013822d0fae104c27181dd012616440c2858082272b5c006801301c2242a06cc521086a14fc06b84b70a4210d406c40ef8a4210d458640d9961a03bc05882e905f9030e2938521157902b6573853f015a2b9421a8521060102b65738ae1004a0e045718aad01990226573822d04921a4a012c02515c2022429f863103522b9421a852101ae2b8c370881b0b8e2b8c318802512a6255c4a783cd15b61bc450781a481432b8c49685ec81130094570863115ce2104289407f8a262b9a012c07f12a6255c4a780e5079a2b6c044802515ca0f3456d807f045a14fc05685270112036429a8ae10c62287c4a984350f2100965738025043e16b4201803305562b843188839129601442534025804a18b4570402580fe381c1e68cef137231a419a877104ba02b45738b530d763be45728adb12a602244ab821f0806354c2d68a851506287c2b68e6d0a4e25644a7895101ca2b6463f835911922b84051817d0c62224419d86f5100e34fc4a6871f0cb23964225860d170a157406184b7056e066c13980b9016a028456684370872009428b8065053a080c028873d10fa270433640a18dea2b6c50f8247161a20a406987d50516) (q (ReplayFast.packedGroup 6 0x29ac07884b10596045c57880d1152504e618d802715ca2b846be822d1dce0cbc72b8ef91aa634fc2b6826b0c4e39b463e8b1d01be2c645f9867b042205cc3f9813915c22b6456382ad1d2d04e65b4835d18d234fc63e8b1d01be2c6456c856d1aa60f7c234817707ba04e468243dd9afa31f403187bf16562b6413586271cda17fc0a982ad1d2d05ce0138d3f18fa2c7406f8b1917e6386c6a9812b02e604e4682431b845a2b8418d802c831b2b6c00c818c87232b5c06e873886f712a456b424f8d6e2b7204fc977013d049608d8125072108c61ee8231049d0ba64b18b36822f108408b41b7836e0ba2018c37b0061045608a8ad683e3101c0f8440b939618f4573402380462b5a0c1c18315b50cf63e08ab8859f2b641678ae68483009c22d4013802600541c6833c81db09040768ae68797142c1e544058e662b5a1fbc6790aa62b9a1f4c52111062b9a016c02d15ad029e0538ad684cb0ccc1324279804e09e2134c26915ad0dd61ba8ae687cf08b400b851887cb1c2c2a843e18e1e15420bbc17715ad0f0e3c48ad6871f0e3c47640ef87f603ba09bc1370aa10afe1e181f98dc630dc11887f3057e2b1c32281f881d73be45728e5715c63b9c5b486e704620afc0fc868108e63c247858861103e11ac07580fa8607340c56e85ff06050f7e37182310d020f760fc82be87b70dfc2e143d7871e23b21e8cee7043b03ec10e432580d20c921e7cd0515ba009c58542359a0a2b740138d3f060d07e611a801703f100b600b802c82db005c0b64127802e049a08cc017023102b600b80ac843b005c10e4089802e02221e5c45d15cd0f0600b8728875f1e0457343ab8f162b9a1d4c0170dad054e00b8152874f005c31a43a18e122b9a1ccc01709850e5600b8424801300245734231802e08c2065c0cb15cd0df62ad8ae686e7234457341ff802e07fa1b7c4b915cd0db600b8b9086b326245734355802e23ba1a9c84115cd0d3658d8ae683d7005c0f54349802e2a5a0c8c19115cd0d164b68ae68687139c573433f89d22b9a19dc01712cd0cde48e8ae6865f005c4ba431d802e1e92180c63b15cd0bee2768ae685f32f3457341c7838e2b9a17ac53d15cd0bae2e08ae685d316c457342e589a62b9a16fc35315cd035606a8ae685bb0bac57342c5802e0ea215ccc2f15cd0a7600b8716852f005c3934249802e0dca121c0170e0d09065c38ae684432de4573421f802e2cba101c65715cd079e57c8ae683c71fdc57341d9802e23920e1c93915cd06f63628ae6836714c457341b1899e2b9a0b3c16715cd06be00b8546835713f457341a3802e10ba0cbc0170601061e2658ae6830b1014573417d89aa2b9a0b5c0170d25058e4748ae6829f2a1457341138eda2b9a07bc9a115cd02f65338ae6817729bc57340958ed62b9a03dc01706d9011e498840f11ae0abc236402d95ce14fc03d815f008e0c840168add167a0e041c5838f032e02b42038ae5086a0dcc44c8497068a02ec5718ae715ca211421a837315b617cc0508ad90dc20a84571881b0f6a2b9425b8435012a271c4f48ae10f922014145859f091102ee3c683ef158a1c6407b894a8143052c4f086ec80f72b9c29f836d15c9011e573802d15ba13ac572402d95ce14fc570816b02c614340af8ae501422b6c03d84eb02261f84571817d084e0e3c1c58845145e1ef4407802d103a02ec573853f15c2028456d807b02d6058c286815f15ca1f840be842701ba2cc4027849f008e242c37e40bb8fb222b443881cb081e07540c240a195ca2b9c29f816b02be058c2868ae1014201ec27581130fc205f406e8427071e0e2c5988845145e28543de880f01762b8403d853f008e242c0dd40bb95c62b9428688a90fb222b44118869039620d443c8185081d02860b58ae715ca14fc3ca8ae30a9a05ac0b18ae7143e14fc3ca8ae3103605b4089815f0a1a0284431887710de14b441280bb1262167c2c98b4509ea0e2c05e82ab0cd21b2c14585a5145e22b205ec4a505420a2c2d28a2f115902ee2968823143e1cd43db828e8143287c571881b080e028441a859912ba21e407e82ab017603940d185070e6a120433640bb81422b9c5708ae3103620d407e887912ba072c50f8ae50a7e057c0a78a3301760aac0af840701ba141c39a8a2681772b6405e85a709a212dc05d414f8fa21f0c571892b125e2c5c2728a290a2a053c513418595ca14343ec81ed0d2221a40e789c282fb2b8c57384eb15c214fc56c87e70b4e153436186ea82db1434573853f15c200943ca8ae3119a258c06681c301422a6c551879b03cd05ae573843515c9058e27c8ae70a422b920afc98f0b56174209cca2f027221145178017045a35f4572852106e21c1c27c86f30bc2049c571850d0d7e12ac4d28ad9103615343f3820b0b4e13444c788ad0ca6244c0e5413995ce2a9c243412795ce08b44228a2f18d2181c136811d17e60b4c1898ad701ba23242b68d530de617846008ae51df212ac54b8a991542110474b81270a42147c27a869315c6395c7738407035e39b446a850d10360b343de8211179e1abc3718231057e07e43408b69158e1fcc2aa8b2b027221bc41085a718fe1b640318027107904e65718ad70396257405086b9008233bc3964127945e2b9c1b8870715c6211437984ab0c4e1ef4290822d09ea2354736881b0bc2) (ReplayFast.packedGroup 6 0x1c56c8ad700ee107c06e8ae5028a07bc05a80e90e5e02342558a7f014a0a8c053896f045a1c142a683b6811b009c18f8adc80c707bc55c80e703de2ae456b82a3011a0eba003c1ef000e2ae40318ad705460ebc046cad7014a07bc117828501ee099a031c1ef1572272c0138b931596175c56e842b104d010672b8e6d16561564102400795ae001c02081ef103628341538a7f03c2022a020c2a30259001e0318a99154212ac28681ef055a2b941538ad7014a0a8c2858a0d1036040403b85d703c2213400384410786137c020808c800f07bc5728a0d103607840138add0fce175c116828515ae02942a682330236117c4d1816f0da61de43be87831692089c33f860f0d6a1a7c003423395ca07bc2a6802715ba175c03b881b141a148456b878f109a0a4c1b3833b00a2105c0cc877704ee0dec582410183de2b9440d8a0d0a1608b41428ad7054602940318a99154212ac2868521054e099c353844113ce26944d189ef02f6271c2a6833b04160a4c07180430b8e0edc3f885f9105624bc495823300ae0402119cadd0fce166c15c87410ae9022e0f785d7109a009c56e87b5049e0c6c224820b0b2e1eac045408d94c202320f0c75f0b5e2ada031cae50a4207bc1568d7d1d2e3be447f83c9054e2b5c05282a3050a08b42858ee71cae018c56b82a3014a101c0e681e10e3603945728a0d045a0a1429084a115ba066c0e287e90ad1018e7038c69023a2fcc0f686071a7e099c1368441134a268c1a5820b129a08cc0cd80b3038a2a543f4811518fa386c5478063131e0b2c455896b036508ce18f8adc840b219c3f98ac701d507b6013818b15b907860528021003e057453b41d59df20e62096c22d0259073656b804f0546101c3a341c987861a2419d41bd8c4e307a0d9c86717b604ac1e041a9845a0d541c6831c834f06a40d3865283172b8448186290c4a07bc2c18a7f0b8e309c3b3414f95b605fc102410194f20eb2064c991131e019656c82b7045a037403282bd062d0196572813d086a087c29084b70336294c2848a6b029204ec02f8065051a062c1b6409f90522c3203bc077013e14fc570802704062b7204fc02700ee12ac18f8adc80ef009c56e8077145e04045728371108a1ef41978ae314fe053c570802715ba0c7c5508a0d15c6206c53f809f145e1b4c4e181ed13a6074c2d282e701921fd20a7c5db0636169428286df07ae14840cb4109804e340c3c34101804e2b7403b8845145e06cc5038ae1004e2b745c989cb0d1a0cbc5718c09013e28bc55c82eb0cbe1394080860f03c2302a03bc845004e2b74570807715b21f9c2d3832f15c6263c45185f7145e27f42bc84d70392073434b4077865e2b8c0848ab9004e2b74570807705b206f4084cae100ee2b6c3e3802715ba0b641978ae3108a1ef4207810907ae119440d8bae82130cbc571807715b6053c0138add108a1ef457087c705b204242ed8464829f10d45724077829e2b9421a8077033a0a5a03bc14f15ca10d4119802715ba01dc5178ad7065e2b8c0ec81bb0a1a104c40d8a0d04ca075462142e795c2009c56e87e30e7e0bca10ec6af158e2f6c371821c8467053c57284350a42065a064c60f03c101de1978ae3004e2b740a788450f7a103c5178ad700ba037406483d714fe152c03b85db0a0a289c2d283230466215a064cae5029e0cbc571802715ba21143de840f145e2b5c02e807b0f0a032436d87eb082a17a4222414f865e2b8c55c814f03790ae6571828f081e20543f841bd865e2b8c60486df08922b840138add145e21143de81010bb6302a0a7c32f15c630245708b93004e2b741a282e706ee053c5178845013e0ae434684e5020206f40f0890d122222ca1a2c9cb15c1015602a8ad8866f1c54354432f804e2b74570832f040509d630f82750c4e2e32185ccf106150cbe0138add145e2b941b882428637009c56e8a2f0fe90be672c8e6d0ab90b2e6a9869a833f08a40cf42838c262b94220824283df21140f78ae3050612ac50689f90882090c572428383de2b8c1c0850b15ca08b418e422195aa0f7a0f7c1ef13962b820f7c8450441039e0738ae0838b0b0c47b40d9815a2ab406680ff15c602ac2858381080603620c7ca0d13f102b657280ff00ba2ab4056818f0a160334571418f845a07641ea8441031d067e4cc85c282e7037420382ab021612942da83fa82972b6c151817b14b103fe0a580f7033e2ab43388113012a21644c3895b12d2257c204840b068a289451583cd15e62b6c3e1858501fe16520a5c859130e2ab40cf895b01ee19c4315814f12be052c55683cd066d052e56d84bd0e3904e64178801006d03fe56d82f901ee25e45128a2b0ce207ba062c0c515c103be556862d0b29031656b8ae5045a14840b5850901a211840cd884b16020d5c0e28165069e20a4062831b065e395c2a681a31df20f9c1c68407022a35f456d8cef01fe1484116851f1472037412280ee81ff2b6463e80ff055a2b6207fce9707de1e341508c691cda189c0138d3f1372037c58c8d530ada09ac5f9836b05a21efc59586bd04223b9c357898f16ba07141b48521045a066c158860916ca152461b87c901fe1fcc2fc8ac7124e2da449983df0bb21d0c02b898281a308b4572852102d614240cd82b115ae0f9c20381390a3e2a5451c814b01ba091412582830b76)))) (q (q (ReplayFast.packedGroup 6 0x3b9c7368d7d15ae021463f858f098e2fcc77c80ad1c3601dc016867b0ade34fc703821504221fcc16588671d2e0872056c021003a26ac06e841f0113019c1a08149027502060408088811b03c41fe830c8113087c290822d147209141258b0315ae037402c8ae300f60e3c21a86e114d60fec2c88085006a00b45068845103629e4088852a810b016457184350dc208b42a6821f0a422b8456b80450fce2c0c031824f13fa067451c824b048a020406e8ae314d60fec2c88003081e152c34140818a4208b451c828115ae037410f8509058a01645718ae1096a12b424284b3005a045c1fe821507dd018e290822d160601ec1c5838d086a2b5c25b819b056e022453589e503ba1c82022c52100b22b8456c80450c5218940ec81970a1a0e3c0318ad9131e169c3f38ae30f6a171c02a8ae3145e2b644c785a710361b0c5068845106216bc224857d013e2d3a031cad915c201143128629145e1fd2022c045145e2b642d38ae10fce148402c8ae3108a065c1c687b50bc228344c78063134a031402a81190ede045456d4073908a28bc56c87e7004e018a022c07315b22b843f385a7131e194c2fc80b90a4208b40d6819700b22b8c1c781d90a1a2b5c5178a230496091404082930b8e011440d8a0d108a20c417884490c6d02060ec86bf15b22b843f385a7131e194c2fc822d06760a840dd85b300aa1dbc56d4045880e0114083407395ae038c5908ad90b4e2b843f3852100b22b8c5178845045a06a419d82a103321ed44c7879d00aa194c2e587cb172e1fa456d80510496091439881050d9a00140ae40638d9a208c5a5405980ae21145728ae104860d24220818e80af0e0439b8ae480a7014c55686310c5e171c50685e480a72ab406681ee803310f43828c17120d005e3138216800f001c56d834d15ca001c56d8a0f03de206c00c8aa11532005c1c7838100a61f1c53f83eb0bc60c5433f40539afa001c67789b91a7e037c02b898517e6014c0038adb03de0eec00c8aad1d2e3b9c7368053002e0e0472b83c91c0e35f40038cef137234fc06f82570696253410886af1df20a9c4b583df16d22b1c3f982cb1709015e6778334802f08b4003805715b6283c0f78ad7014a005c1558059000e00642558adb002e1f1c1558ad7014a07bc04082670882068a02cc8451701005e029801909560a7472b8d7d1c0e001c67789b9063a143419a877104ba0d2c02b8aad1d2e2a645508ef903de206c56d8a0f07920a9c0ab85ef07260164255831d03de206c56b89ef002e214c3d082ee802f005c0424059820625ac14780590882068a02cc50d1afa07bc40d8e071dce1e4c5ec8d3f044626143fe8bf30f3e253470d82cb0365015e11683c3003212ac0d1401980ae014c0038adb03de206c50782a700320eec30988f90f920c7c24c898f0882171c1fc8add105e17e41c386e10c2a01cc3a7890880af014c6be8e07000e33bc4dc8c7f05a21dc412e834b00ae3a5c77c8ee715b623fc1e482a703de0eec18f861d12d631a456e8121004e2fcc2b18e6d129a24ec13a86af07be2da456387f3170a0a0c72b40578042006456b80fd0159014e6be8ad7080e02342558ee7000e33bc4dc8adb0792006429080d91d2e014c04684ab000e2b6c02b86250c52171c309405395b231fc0a28063016a03745b882d11a7e386c3b88985014a08b414282830c26185c5f9810b04fe395c0298ef915ba340c297812b078218fc09b4057800e2b6c04684ab045a0a140738521141e0164077808d095608b414280e7131a2b5c48d852116b2101c02b80dd07c6001c56d8ad70de623e42d385b30862069a02cc8f913fa067451c80e900b103be6be800719de26e404684ab03da34fc06f8adb045a0a14073898d130a2fcc56b82ab17ce395c50781ef14ca31a406c8e970a4223fc1e48add1a0a066c2fe805701ba31f42b186bd1df203a470d8555042e03bc23482c107c21b4407d839881df3b9c1e48c7d00420f04120855081d31fa44c78653113a229c4fd405795ae029420380570215039e3f380e881b3023456b84ab003203f406c408d811a31fc63e8521045a0a1405a827f07b22b7456b8145080e02940038adb054e0374085898f01de2e9c5b8864b145e169c518828e811b039c6be808c81cf001c67789b905a21dc44c28d7d17e5023677c808d0a420e040d7408d81ce02340808e970032036456b408d8522354c04641019d2e2ab407ec00715b618c43178957140103a60e28adc81cf001c67782d105222cac6a982791079029e0a88adb085203f4155815a811b395c736800719de23fc1e481ef1036039c56387f3070a15245b280a71a7e0232073cee71cda0f240038cef13720b443b8825d05a61af410886af15b6283c47f82a7003207bc5b483df09f63c24785886108d22f3c11889dd0bde16342398adf103e34fc07d8bdb18d201bc6828b77136e1782053ce57000e2b6c0f780a70f8e175c53f83ea811b1824634406380ee01745b8400783de2b5c0038ad9028a018c04680a5054607340738a79050a25bc116812d12662f9c133850d103626940e584ef11a62dfa073c0dd15ad029e02e8e971dce39b41e48ad915ae01dc5b88e071afa04241a5894d04221abc6348ef9004e340c56e829118fe23fc15386d916562e143f98ac716d203ac1ef8afd08d207a4185408d80c6) (q (ReplayFast.packedGroup 6 0x74c4e140a18d1e1a443f183ff112a276434340858f862b22040c013083e2b5c06e8ae10016014c0f7803d05d2152c62487fa80f71fec1748063033220b2032c19707ae395c00581ef0c4e05ac773850d0b3e012a031c351069e113a016cae10016014c74b8ac70b6e2ffc773881f0059016e12b81091a7d012e0058ae11df2004c0298e97000e1d0c15f403b95c2002c0298e9708d218740fc402d8dce11cc1184013805a0f3c11a8d0515ba002c0f786271cda004c03b822d0ada016472b8d3f15c2014c74b80071afa2b5c6a98b1917e619ec1088c69068e0b2c2aa87f3158e16dc01d84ab15ca3be406886e10a9a381c773881b072a0ea40318b650bfa0a544308bf119de05dc1c880228077004c57281d90a12354c56b802d1a0a2b7403b8d3f18d235f42b683470596016472b800b03de2b840298e970c4e39b41e7823516322fcc33d82110aaa1fcc00b80fb0aa22d942218013045a386c00382491dce18745ed88671c0e101c77c806310c22fc42ec81770046012c050402d805a12ac0058ae500262b840228d7d024d00b6005831e802f2b8400580531d2e0752009c07715ca3b9c570800b00a63a5c0f78e1b087e004c134861d1afa381c220856b145e0f3c1a586c100b2395c69f8235003226145f9856f002e1abc6828ef90ada001c56b8c691cda189c3f98ac716d20f7c373846917e21d0c118815508e6207c07d8bdb10ce2cac36781710bfa31f433a8cee803334141a340138882002c2b58a2f1a0a0d1c03b8ee715c2002c0298e9703de386c009861d1afa381c220856b145e0f3c1a586c100b2395c69f8235130a2fcc2b780170d5e3be473686270fe62b1c5b486e7046211cc40f80fb17b60b2c43340138882002c2f0800b03de01dc5728ad715c2014c01684ab0c4e0f0c2038e6d07de3b9c2908ef9045a15b402c8d3f1d2e35f456e8d05046a0f3c01d82351a0a2b7400581ef00ee2b9456b8ae100a600b42558627087e101c73680131dce3be402c8e571a7e3a5c0038d7d1792006463e8bf10d3a185c4c2821117e61abc1ef8b69158e1fcc1658554807733bc03280771a7e35f401d805b18fe1a74165406580ca30ec4c2806308d2354c0a9406598fe016c63e4063801607bc3138e6d00b2395c03b8d3f15c2014c74b8d7d0c2e26141088bf30d5e1554110405b825e221a01dc0771a7e35f463e869d059500b6220800b141a1792005c03b091e016c03b822d005a1874703805915c6189c72b8d3f1c3639b401d853f1afa2b5c5728ef9043e01ec7738b3d16622b746818adb19de05b42ab800b0c7e26e474b82d3062615bc53485fd04221fcc36786af158e219c5b48bdb0dce39d442a81fe80b714fc57284350a42016c1eb819680b72b9421a853f0a4200ec0cb8b3d15ba0114031806500b6000c2c8803b15ca148429f8435032e2cf456e8b3115b60cac507821f0a1a035c571822d15ae037420f813110360ba44ae80a680cb2b9421a853f0a4200ec0cb8b3115b6283c59e8add043e143406b8ae300c62b5c1578ac90e6a0aac028806501ba0fec4a5810f0432206c4ae406595ca10d429f852101ae2b8c01d8197167a2cc456d8a0f043e143456c881b0f71016e57285210a7e10d406b8ae3081e016c29f8ae50a4210d401d8197167a011456e405b95ae14fc5728521043e14342a5843501ae0cac37c803c80af2acc5ae404795b2107c5d64043937223746be82ca8077018c29f8ae115ae015c5718ae5086a148401d8247161a12dc0cd822d07ce087c0cb854d0a1a14241c6838b00862b9421a853f0a4200ec0cb838b071a087c286805715c608b42a68b0d1052066c1238ad710920c8419983d30e421d540648065141a206c5218adb0fb61aaa021c899144203e40408753022a0a8c27587550f1a032417e805b04ca010c40682ff0b2219040368305038a0bb4571881b108a1fc40c48046810308b40318ae115b600fc01682fd094611bc17f403b95ca2b7429f80850075017659389cc80772b5c56c80dd15ca087c28684350a7e015c571822d0a9a2b74031881b141a00ec0dd866313ae0604128825507f610a453c810f0f76072a01dcae5141a015c5718ad715b2037410f850d086a14fc116854d15ba018c1b6803b00ba0abc14680a512de0edc15582a31591017656c822d15ca0db401d8d7d00ba34fc6818307130a2fcc773805715c6189c72b8e6d0102018c1168ae506da00ec2c884350a7e14840cb838d0dee283402b8ae310362b5c06e838b043e14342a68add083e07d417480e6810300b430b856f04221fcc1ae822d005a381c30e8e1b15ae2b644648c7f15c62b7472b8d7d15c2211404087bd1d2e2f3c56380b518d2034c5ed405d95ca10d429f8521032e0e2c1c6821f0a1a015c571822d0a9a2b745708ad700ee017412d825904a6036440d832b133a0db43c681e101e2206c56e81e10bae1ee4077837b11e22b6a078cad903ea00f416c837a81df04943d740e9808a2b72073c1cb12ba20d4053840e81b310d429f8a21142a17245988ada81a70c0c43340b59df21b8c1e8406395ca02d456e853f086a011403140b595ca10d425b80b4819b206c45e879712f618da05ac47101a61852040c025155a0332031c53f00c62b740408199086a2b84116836d1a061e1c010801d17e2187429080d715c6189c72b821f0a12) (ReplayFast.packedGroup 6 0xeaa08bc0050741045600282ce822700141264009800a0022088c0050549032e00280ca821f0014323410b800a0df2084c00506e5041e0028362820700140f94101800a0d4a07ec005069903e6002819081ef00141a140f1800a0cfa077c005060103ae00282fa81d300140e340e7800a268457340d9800a0bd206bc00505c9025e002809681ab00142b040d3800a0e22068c00505bd03260028374815f001405740c5800a035205ec00505b902ee0028abc816b00140f340a7800a078a050c005146a2b9a04ec00511d9025600281c2811700140d84085800a059a040c0050df501fe002823680f700140d54073800a061a032c0050309018e002817c80c3001403f405b800a058a02cc0050225015e0028ab880ab001432e404f800a03da025c00501790116002842c8087001405d4041800a025201ec005172500ee5718e57170a06f2016ce1b1c0e1874433833680472b6c3818182802f163c2e782d08027381c57e849d0a66396401f8286801701842c8400580b22b9400581ef000a005c00984ab15ba00b41e180c48027002c5708013000a005c255805315ae2dc40168ae50786011200cc56d1aa62d940118c68802f002c18f8add000a002c0f7803d15ba14ec0208d7d00322b84005805300262b5c0028b7118fa2c7469f80df16322fcc02d836b1a0a1a7416586bd15ba15b46a9802d01c2038c72b83691d2e001c0f7861315ca05d423384410d12056401d8e6d19de189c1088c3b10aa152461b81bd002e03ec5ed8c6900dd010656d8ae500262b5c01680e10786045201ec03d0c261104062403d95ae2b74116802d01c62b6c0e48ae4805b002c56b8013000a0c645708053080e00b42558b5907e62b9401e800b002621141ab8499067219da01ec02d0956004c0028ad7080e2b9456d804f054600f4196868902ea0274083403d80160c7c56e402d801607bc0098ad7000a0c645708053080e0cf45b88ad915661f145068ae5108a010c0168adb0f9200f4309856b0afe179c55088a71142015c02082c30fca183c0cd87b3124d010e0058ae115ca014c0098ad7000a2dc456e80e908821782020c03d15c2002c029801315ae001420387c515ca00b456d831907de0d5c1ad81ef0f6a2dc456c8ab3000e01543658521033619cc52085d2807b002c00281ef0882031201dc01315ca131456b81d908c218542848164805b0e2c1c6801315ae1a2444b401995c2002c029801315ae00145b88ad903de009c56e818b141a206c53f84ab03c200640028ae1004e002c029801315ae2dc456e80e500e5006661081f7011500160058ae503de283401d88450f6a006430283f905161cac0024019801612ac0f787b500762b94016828b008600ec00581ef005a0fe40208c690956016472b8e6d0c4e35f4703803d079e0d2c11a8add004e34fc00c898517e625341088d0515c23be400980531d2e2b5c54688a11aa60b2c2b6893b170a3b9c357804b074e2d7414a404386e2018a002c29b000a016472b8e6d001607bc3138d7d1c0e00f41e7834b046a2b740138d3f130a2fcc4a682111a0a2b84572801300a63a5c37081151dce167c67786af0096010c49d406380b2395c736800b03de189c6be8e07007a0f3c1a5823515ba009c69f8019130a2fcc4a6821115c22b940298e9705961484116893b1dce1abc032402d801607bc570800500b2395c73686271afa381c01e83cf069608d456e80271a7e00644c28bf3129a0844422803b1a0a206c5068ef90026014c74b8ad702460a843fa889306f22204028806319de17f43678b850fe600b407d88550939018e00581ef12f6004c56b832d0e1a05d2002c00b03de01043da8059007600f456e881b141a2b8400980071a2e346442d81590eae083456d80051646140c321875d00c62a8403d8123134a1b2c3fa8379047a17aa03dc81b07f20a2c2c486670b3d018e42281ef093223e428e8a8d11420fe42fa8926808300f456e80271a7e35f470383cf069608d4682800b03de189c7368ae100a63a5c6a98b1917e63b9c4a68b4d00b2395c10886af00821efc1a3403b807a2b740138d3f1afa381c1e7834b046a341400581ef0c4e39b45068ae115ca014c74b8853068e26145f9894d1aa60b2c3df893b1dce018c01e8add004e002c5708ee71afa08d469f8d0518d20d1c4c28bf31c0e0b2c49d856d1aa60f3c1a5894d03de189c7368ef90026014c74b8ad70d42016413a8e570d5e2e1401d87f3158e03ac57e885516ca0a543e485de80c71b24357804106921cac1214041801607bc3138ae11c0e004c0298e971afa15b4020403d95ca1484570800b03de206c5068ae50026014c56b8845145e0c7c1b884ab15322a8402286e101ba107c03d8225033604540318adb07ee00f4040808505e101ee009800b15c22b945178371063e12ac022841f15ae03740f786e115422a6403d82930b4a02843f180a715ca004c1938063173a07aa053c3f701010286009841f15ae03740058a2f15c2014c0f785cd0d2a15f40ce806307ee1ad42a5803c80f7004c0058ae115ca28bc1b8831f0956011420f8ad701ba07bc37085e1134a2a8454c884500b2283402987f507f20a6c2cf80a115ca223403d40a181422b94447807a814302840d08639007a018c0cc882c81430e1c370881b116a2484493828f047224ac3a080a1039e))) (q (ReplayFast.packedGroup 6 0x5200bc13715c100560078ae115ae037456c8bf900b2010400a878d00020a2c2d180e315c60f1c0f780e10dee08bc07280eb0156100c1cd8051020a005c56b8ae101ca00543c6800117f2010406e8ad900b216cc14585a30109005e56d85bd15ca0d84170815d0f39005656b8ae101ba2fe4020805915b207bc57281bb01962b6a009cae108822b341498096802334fc007c00700ed003670d8007800e2b740988ae080172b5c0278ae1026e009c57180ab08060354363850d05562e240cf864f16fa02441e380f1051a06540438a6a800f2b5c00a8adb141e013c00b8ae1026e009c01f8ae30156100c0058c7d000e35f425f8e6d19de21140988a370202229c51288a1145622943e48ae51df23414030819b058e0354363850d00aa012c15587c317121a94579843318d206042b182b3003a003407286250f460e8c05381150cda07446a98013064a0704034875b0fbd003656b801515b6005c570803f15c6100c01380ab0262013c09b8a370202001c3e4806115ca066c36382ab003a28943e18a2b01aa012c02a8af3056631a40058c7d1afa1a942b18433058e341477c88451cda33bc4048d530026003400780110425004e0888ad71dce2b846be80271a7e26e406f898517e615b4634860916ca03fc3f98ac716d2299435e811b0d5e0aac2868a0f026e2b8c05584031cb2004c56b850d15c602ac2018f0b17e22f3c4de8b7d033e111a009c107103e2a7c73a83e5002601bc0cf81df0436204a00fc1111dce2da4373860916ca0f8473a8a9f0206207c34c84ff020d007657081370066039440481390802041200bc01515b62b8409b804f0c25005600f8ad7002a2b8c0138ae10ada34fc25f803f1afa33c4022881b1372354c06f826d14162fcc1b580350016015c63e8ae5002e066c16586bd00462b5c570801515c600fc40d8045003a013c0c640238072039c01180d305ee149c48c8672807304445718e6d0c4e395c1088ee70d5e2b9402b8045093e381c01d8ac7026e013c5ec80c3021900d656b801515c62b84022832d00ae2b940dd80350a4e013c069403595ca066c0598168803f28340978ae0802b2b8400a81ef026e013c50680450c06035402c804105a900560738ae1026e009456b8027027e06e419580ab08062b84003832d0546005406a850d008a2bd40bd817f078e0fd407680b5003e2b5c055840315c2001c151814100661f9c5fc401f84c20a3401a8083077a260410380e50c3203d43bf8ae4802b2b5c0138ae1065a08bc00f803915ca2b5c1bf801506560a8c566832905c2283440e83d5015214345a04039804a2b5c01380ab05462b84196822f15d6010402c813f037212fc1958403000e00e40128ad7004e2b84196801f054608bc57580ab01ae04fc25f832b0806016c06783c704e21e3406083f5056a026c20c828d040e03b4087812d15ca149c23b819b05760ac457840398416018401c80cf078e1e341fa82b506ca106410381fb00da2134164403995ae2b8403080070082082c19682a30fce168401c81bb15c900e656b80250156100c1e382710f1a1c0405c814c803f2b5c00f80ab0806001c1518141009200e400080cf076500e656b8041041601843a58744806b2b5c57180ab080608241ed85b8803f2b5c01284f107060dfc00f400b806a04dc02b800b15ca013c0408059008203f43088b56806b2b8c0f7802515ae13c41bf8383026e2b940a88092803f2b5c06781f480172b940988576800f009456b8ad901ba107c003832b0016110409b848b0abe2d840778ae312f601ec05d8121008a244440d8a0d02ae022c42981a480172b64003800b15c62b9409885768017009456b8ad901ba107c0038043001600f4195855f09e22b941bf80a30216007c29380f1045e016401a8047004a2b5c56c841f01ba0cac2af84f1013a0a4c033807f0276098c07984910071011e138849113ad00d656b8ad9000e010c06e804700ce009456b803515b22b9400380dd007a042c278837f014609c40dd8adb003e03c4117828d12de0e5c50780988087009456b841f01ba0cac2af853701562b944d582f716c60524046829f0809007e0128ad715b2107c06e832b0abe14dc278837f01462b9425a804315ae2b6457289ab083e037401a801f011204ca021c04304e2170c0cc8a6b001628e2021cad715ca2b6406e8067015a011a01ec02515ae001c56c841f01ba0cac2af853709e20274572837f0146042c4d58035007a010c078806b15ae2b9425a8ad9015a1b74002843a80d701ac00f8133024e2822035cad708062b6406e828d081a04f456d82c30191001e0f7800700d5033e0dd8ae480d72b645728109008a04dc040804f07d2016402083b1089a2b5c5728035051a0bdc56c841f00d6013c09b861080d72b7403584c50336033c1af41119d2e00960128ae0821b043423c8ee717e23be4088415795ae28340f841558772041a0a9c04f181905361f8899102990546517811682672b940c98133160503fe2a486b101fe0e1208dc2110be203fe01f8e5880a705e42f9401b95ae007400d8ad90236168c04a879d02ba1f4a012cad701fe009402941458d5a15241c2860081ff001407f4137800a272a098c005040504be002836e81db0014076412d800a0a22093c00503f9049600282a8824700143728ae6824300141d74119800a) (q (ReplayFast.packedGroup 6 0x294c586882910362f6409888450116045c05e800313b627542238a2b002a1d3c18787c90b0a25c456c8b1702c100565708001026e018408c400380162b84000800d15b604dc0278ae507d22c34414819b14a6031451f81810d9604944f680a1002a0004570800b15ae000c0068adb026e013c57283e9161a20a406286cb024a27b40508a2f141e1ea425b819b00ae035420780e9012e005c0178273092202e40af8062802b0054593401795ae2b8420382c3056e03643d3801a802b2b5c000800b001e0294142805701aa02bc1178b3f01b10036572800100162b5c5708137009e0fa425b819b0ea606e440d82a314a62c345358829001a288423d849f01a227340988845011600540c6802f0dfe036200ac00715ae00044148b270e9e02941888797117a0334458878d018e108a006c00115c2002c09b804f07d2066c5298ae10002002c027813701aa08bc006818102a500360008ad7001e002c40d82a3009e28340f286a700b9002e0228000801300340038001022239b45f9867b025617c40de86af158e2da4083400195c200040988adc800300446be8001059600246828346801304c4570400195c204c400b800715c22b5c0078111001a00442b68d0515ca3b9c0058ad90032002463e8d5304d635f408e8bf30cf6396409582f90d5e013c09b8ef91cda000457180ab080600540808a370f92289403080d50d8e1434025805515021f0c16b86a518d210cc0eb87f319de2b1c00f401783de070400b40158ada00440038ad7022200346a9826b1afa04745f9867b1cb204ac17c86af1df239b40008ae315b633c4151885b1876005442a8ac70aa22da473a84fb02061a64143893c80332b5c0f784b70336077400b801902622b8200cca2d005e0b0c0808ad715c204dc0008ae30156100c5408094802f2b5c012800103de2b8c0df8493092226ea005c0110ada001c006811115ae2b846a9826b03de35f408e8bf30cf6396409582f90d5e2b9425b819b098239b40008ae308060adc00e8ad715c20adc09b8ae50336000457180ab080607bc06d800b045e016402085b3002e28340988101003201840a581bb037e17cc1b28749030219a43d38084803b381c01682db0262219c5638e75003a051c015894a803b0444003856d004a004456b8ae11df22da427d81ef15ca04c428b8d05056e2b8c05181371afa39b46a980011cb2040c34c828716ca008415b8ae503363be40f7822900a60072010c6f71376188c23a8135088631a200ec11116d239b472c861d059a27945ed80211cea2fc40aa4019804a2b5c0f78ae301462b3419080011376188c08f8475025209f200bcae115ae00940f780db06420adc027813700022b8c026805f141e198439d84751375002e56b800f15c22b940f78ae30146036c56682b7009e04dc25b819b0156100c06a850d0016067c3a882710eaa1c84029801715ae2b8c0558403078a03c4535401782e6279403984db0e2600ba00ac00d000e396409584c11cda00b43f9814f0599002e56b8ae301562cb2000cae515c22b5c011800101ba2b6400a87e715ba0b0c0728ae30156100c0f7819b096e002c01781b915b61f240308137022e150c00e400b95c22b5c06e8ad9002a1f9c571802306fe07bc1b08add096e066c00080ab0806009c0068ad7001e0444003801115c22b8c011837f03de0cc41b082e11cb235f406e8c7d163a037c56c801516322fcc3f38d050d3a0b2c095800b05b618045638add096e066c30b82f91dce1abc16180e50156100c73680171cea00a411783a500322b5c570800701ba2b644c787e715ba07bc05c807904de0a3404f82af00c625042b984490b3a13444f680b6803309cc293801915c22b5c29380dd15b200543f38add0046005c0f784b706c22b5c0078ae306fe02ac20181b70246171200cc7f9059a2a7c14c8a0d036e0f2c27d8ef9103a02c412f810301f2115434c89df050e0062014c007001e2b8456b80dd15b200543f38ae300460dfc0f7833106c20b841618add0336005c00080e501c60384055827d00f219f414680bf15de01d456d80710f9208040308543011d009e1da89b3016a2074058806515ae2b8406e8ad901ca04dc027884516920f2c22a806100fa1d3a005cae115ae001c571802306fe07bc198836105c2037456c80150fce2b740cd82c301c60384055840305c610440da89b30a1e1444414898f0016009c56b8ae101ba2b64571802303de02ac1bf84110a22143c20180150fce2b7425b819b06620b0c200802f006211fc52e40278b2209f413d80b900f219f42928063051a02fc1df8075041e01c4100400b95ae2b8406e8ad915c6008c0f7840306fe02ac20880150fce2b7425b819b058608ec0058401006e0412005cae115ae037456c80150fce2b740f7802315c602ac1bf8411047e231411784b701c6002a011cc6915ca2b8456b800702220034008856d002a008c06e8ad90fce2b743c6819503de03843a880e30b8635f463e8b1d01be341434e86171cb22c645f982cb02560be477386af1aa60b0c0dd84b700a633bc359802f16ca2f740a28551158e009c56b8ae101ba2b6400a87e703de1e340dd82c315ba06540708751096e00bc56d80e30542002c02c80ca804f381c143861d00523be414c881f02260b34083839f08d205dc2fd4023826e2b8200acae1026e) (ReplayFast.packedGroup 3 0x115c200141ac400180022b740988ae08003000c245800b00022b84001805701ee2b940cd8101000e02f400a81370025001e001848d001600940078ad700022b6c40d805700062b941b08441141a2d0400683ed000e0e7457a40078ada2b5c008800715c20444000800b000611046a98d7d023a09ac77c80570c4e33c456d81b910362d040ed8ee705460c2408080f715ca395c19a82cb05b604dc07d8013103e02cc5f88008802b2b8414d822b0286032c56c400d80162b5c42281f08007002c0008ae1026e013c0068adb141e2b940cd84b707d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8600080a0000040040010000000000000100840000004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8600080a0000040040010000000000000100840000004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8600080a0000040040010000000000000100840000004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 86, 91, 100, 156, 170, 182, 205, 207, 215, 229, 230, 235] 0x8600080a0000040040010000000000000100840000004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
