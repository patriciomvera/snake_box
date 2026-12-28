import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1dc39837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f636c5d89b)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718a5)) (.fork (leaf 0x14224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102169) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb6565234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xed5d3254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x132834)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x5a034)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf4de2258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56831) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xff5f73ec)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x10a60d418)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb255d2b8)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c336)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5588f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc357f23c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457831) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x110619268)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea39471865)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc8589310)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb8569236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10116f) (leaf 0x10960b414)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122894)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d8aa)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdd5b3364)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10e615428)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1288a0)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121812)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x130830)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12c828)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x123896)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc4d82302)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a8a5)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394718a5)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfcdf23e2)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11b806)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d5254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe75c7250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf5de4258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e43b869) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2544681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcb58f240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xffdf83ee)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbc5712e0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf1ddc256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12581a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e41a)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5582f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a268)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c52865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb956b236)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12b8a6)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x110197) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x154878))) (.fork (.fork (leaf 0x10c16f) (leaf 0x109e0c416)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb155b2b4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x129822)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd159b244)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e003fe)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf7de825a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12689c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c457891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b634c6589b)) (.fork (leaf 0x102a03) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1de39c678c7)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf3de0258)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x107607262)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459893) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758723e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeddd4254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1328b4)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x102dfe260)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5d03a)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf55e3258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x106a0b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da39452865)) (.fork (leaf 0x13625c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf825e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10ae0e264)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c53867)) (.fork (leaf 0x10e195) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x105603262)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d452825) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf95eb25a)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110619430)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf625e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23746a89d)) (.fork (leaf 0x15623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12b826)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x109e0c264)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11e80c)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf75e725a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457831) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134838)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121892)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbdd742e6)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12c8a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b9370)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11161b434)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39471865)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f82e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b264)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3785f) (leaf 0x1378be))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x122814)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10e615266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14585a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x128820)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1005f93f0)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf25dd256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12589a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11a804)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123816)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfadee25c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f725e)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb9d6c236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf05d9256)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13225c4a889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10a60d264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1298a2)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c244)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc558a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x131832)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf85e925a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c6585b)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf45e1258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4e821) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xecdd2254)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd55a3246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfbdf03de)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233214fc38712d50a766d481411b550a6e05d80c50a710a6637e8832852b340c15e8d0481b3257c4cc80d880ff01fc263895e85273354675428f9a7e04fc6a042819b920a02145c6cd12cd0a1e4e983e084b309646e9428184b2374213ec8d311a225e207fc8cb12d1034e07f80d284f718f431b42738da2259a137c4e5093509962fd856684af24e412b425d8ea227ac3a7425b8e42287c38f42599b9a051c6e742578b0a18b212ac4ed0a31094e433882e849f033c076812484871d5c3ac8978847b1b8c4b440d381a6048211cc6db0e8d08ce3a48a1f0e8d08be344822e84631b0c390422f908a13cc28c422b824a082c36a874e8403084410042298b02173a113c2bb056e048a10ec64f0415084e3a58a1d0e9d082e3ad87550249081e20283d884071f6c1014205907e20e44bc42038fbe0492100c20d023d07fe2ec8a090ba507f607080e3024507ee49583e083e710241ec41f187b207ae13b8275023d042e4b287a102161e920f4c26d04d6047a0f3cdef1bfd064e0c98c4c83c7064c62541df832631220eec193188d055e0ab8b6483b7055c5b141d982ae2d820ebc15716bd07560ab8b5c82bf057c5ab41d182be2d520e6c15f16a5072e0af8b508393057c5a7416382c62ce20e3c163166d07160b18b348387058c59941c182c62cc20dfc00b165106f60bd8ad0837705ec56741b182f62b320d7c17b159506a60b08aae82cf059c54f41a782ce2a720bac175152105fe0ba8a8e82b72a040bf815b14e506960bf8a6e834720b451188308343151c2a48978833f1b2446a86f8832f04a425187850935065662f86e318c1064e6208001188505f631d863d0c7e190409287710eea25e2013c95f01aa009c06d4177954e2aa40b2c4ad12c1058e596812b165d057e5a585871699056659d89ad1679055e5ac813d16b5054627a8962819b2c6458b8aeb134d031e58080c71605002e0058b1316022c0c0a5800b02f205ec58980cd15822b44571800b02f6058458980cd162a2be457d8aeb15be2b3c0c98abe82972b544d28ad6819b2c0c5808ab7133a2ae2005c195019a05ec5698179158a05dc55a8167154a055c0a8815902be058c0a5800b1bfa37ec51a400b8016290a0a5c14b14a1058e0b18a5a82bf057c534415982b229e20a8c1511511055e0b28a96819b05ec0bc816102ce05d45738ae915aa2b5c5688ac115862adc55c8ab1153e2a44066815b02ae29c45398a6d14c2021c52f40cd950229ec53e80cd02f906560bd817902c22bf457f8aeb03222b8c5688ac303272abc5538997155106465758ad513462b5a0bfc17f14ba049c52f417f82ae29820bec52712bd05ee563812d159105e60b08177156505860bc817b02c2056c0ab8a83150a29f45388a7314da29840428a5e82f705d4549417982ce2a820bbc17702ea059454a417782ce2a8a0baca8b00062a320b3ca9902522a6a0b2c15102c22a1a0a8c15902a229da0acc15f02b2299a0afc16302be29620b1c16302ca37ec6fc8a3282cb002c52041638296293a0b0c15102b629d20a8c15902a229920acc15f02b2295a0afc15f02c237e46fb8a3082c3002c51f415f829629320adc15102ae298a0a8c15902a229520acc15902b637dc6fa8a2e82b7002c51e41598296292a0abc15114a6055c0ac8df31be228aa0acc00b1471055e0a58a4682a305440ab8df51be628b20abc00b14750546524814b92b22912005c955146d002600489e30015052600489e10015051e00489df0015050600489dd001504fe00489db0015001e00489c1001500160028989000d04f60028987000d04b60028985000d000e0028983000d00060008981000504ae000897f000504a6000897d0005049e000897b000504964ad895712e9048e4ac895512e504864ab895b12e1047e4aa895912dd04764a6800a823721cc00541118dee001a087c6f5000d0436379800682171bbc00341098dda001a083c6eb000d0416374800682031b9c00340ff8d76000a07ec6b7000503ee35a800281f31ac400540f58d5e002a079c59b000d03c62cb800681df165400340ed8b26001a074c591000d039e2c6800681cb162c00340df8b12001a069c5630005034626f8006819f137400340cb89b6001a064c4d9000d031626b80068183135400340bf89a6001a05ec4d1000d02ee26780068173125c00140b7892a000a05ac493000502ce24880028163123c00140af8916001a056c489000d02ae24380068153121400340a78906001a052c481000d028e23f8006814311f4003408f88f6001a046c479000d022e22680028113112c00140878892000a042c4470005020e0038445000902060038443000901ce0038441000901c6003843f000901be003843d000901b6003843b000901a600184370001019600184350001018e00184330001018600184310001017e001842f0001016e210800880b31064004405787a6002202ac2010009014e0fe800480a30734000404f83960002026c1c70001012e090800480830404000403781fe0002016c0fd000100a60328000804f01540024025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xce409b81d503922cfc58d81c0826f04dc5b54339960a0a7656c8aee82ef29b40bb41e794d605da0dec1e7037a0cfc6f241bd837a37b20f3c1e7053a0cfc6f1429d837a37aa0f1c1e31b4e0d0c6ce41e3853a36c20efc1df1b4a0d0c6cd41df853a36ba0eec1dd068a34f20eec28f1a9107660ec83451a7507661478d46832b07640ee819518d507761a78c7883b30d2c64341d783ae07640ca8c6883b30d3c63b41d7869632120e6c1cd03ae065463341d7869e31d20e6c34b1905072e0e581cd032a31920e6c34f18e5072e1a58c808327064c0e583631861072e1a88c3e8387078c0e18363185d070e1a88c3c835f077c0d78363185906be1a88c3a834f07740d383631855069e1a88c38834b06940ec8097168607320d2c13716dd05fe0bf81d70396070c5a0417f826e2db20bbc1af067205dc0d3817f034a0d62200c57312c10cce6cf83311b410c4e438831312bd07c64b6840303e10c5e00087050dba1af2179c9630d3e0d52048c96908060c5a03bc0010665019e094809100ee019a03dc12900f6019a176c8d111a60bcc176426f825209ba13cc96d04f207ca0cfc005033d081e103896c87fb2c6458b853e837f06fc4b543fb855a272415743f78a0617f40cb43f58562266c15543f392c218644f7861681b3036406e43e187c225b21f8c3d912d90f8e1f1896c869b0d344b443ef8c2a25821f5c61312c10f9e30c8960852f0a5c4b243df80021af20a0c14112310f7644c896687b7231c4b443d7919e25a20a3c14712850f5600286f887a723144b443d1919a25a20a4c14908450f3e33a8962879b1e9c4b243cb8f4625920e7c001039d04fe09f8876820704ac08143c9827a1672015c12700550d4e1a9896880bb000c02e438f871e25aa1c4c38912d50e2e1c5896a87230e444b543c79136259a1e1c89d12cd0efe44f8966877705244a74009801225421dbc67712c50ebe3088960875322544b340d781ae257a06ac0d512bd0e9e1ed896c874b14cc4af43a38252126a1cec53712bd0e6e296895e873314d44af43978a5e257a1cac67912c50dde298895e838b19cc4b141b18cde258a0bac0090855025e0e280971642033458b8b19164614fc5818b0715e205d456a815115ad052e56a850115ad025e1bb81b116062c040a581b116020ddc04b817515e62b640d7833902ee069c0bf8359034a29ac4c78a6c82972bac578814b02e9025e56a809715ad0e364b18671141e19d21c3c84109e6068a1c1c2150436047a0b1c969081e25a408c8162813b027c04e811e87031a0c255851c86ff2e642f08b9a81b7036c4af437d824e1bfc239844e86f70e3c4b5435986b229fa0d8c1b116150c6e18d8dc286f30c6c6e0437783622c320bbc17715550ce619c8aba86eb2584254837392c218fc30a436b97d6190c5f643699a061f8468243678e12085c41643658bde0624092800502450d8e613817b18490d865fc8beb137e2fb21afccb10eba32ca1aec69f0cdd0d6e000826106650d5627f866e866324241db8968862f07dc1aa42b984160cc409241bf871e272c1c341bb8fba1f644bc41a9840e25b20c8c3bd02620e4a0bdc6a312c505e62c285ce82c70f0418b4161824e113a0afc9610c32281430a41598ad618420abc7850f060482063c2b9056a25da061c82f144e20aa005c15906b6055c0af81671692058c0dd81a9001605840bc817b16522c5c5958ad50322030c56b8b1915521422061caaf1586031c56b8ad516322c5c55b8ab9018614944af40c795a22afc5678ae515f2031c58741a983522b7c0df80cd15e906ee0df80cd03762be4588800b16550d6e09b8b7282b32e145c1835b02b22dd21adc167168a07440ed81c7826e2dc20b3c1c706b606c4588816703762bea1adcb2703622c2c5808b03164a2c644d48b168363059c57b8af5032205d60ad8ada82cf056c0d48ae082b706c41ad835d02ce05d41ac815a86bb05dc556435b86722af21acca7b08ee29f21a8cc33000e30d21a7cc6d000a31ba1a5cc7b0e1231f21a2c34512be34d41898d32868b34cc4388d348687259c6cb88fb1b290c6e6df831b1b790cfe6ef81491bc106f66f380091bd106ee0d48ae5037a0ce40bc8ac0835306ec19f817703510cfe19c8abe826f2d9c5b4813712d50656630819512d207e462f433d8ae2184219dc5850d3218d219ccab700fe2ae219bcb171632156c2aa8124866b1c0c42284530e410cce0f78215039d0cc63638728865f0c6c1f1432d8c7e18f4105432b8c2e2582194cd7906ce35ea057c5d301ca02bc092432792ce226c50c889c864b0c7c328824286471e7c4b243218c1e2582072c5cf01ca174a18fc6530cae082a18ec6a70afe173a18dc30b12cd0c661ef896c80a70a9c02982ac862f07dc1a640df81be03a42e8430b92522582182c95f0a620be417fc53d02490bf64b583a102660e2217dc397073e25da17cc95f0a6202f429642f78f42259217ac89712cd0bce2ab855912f10bb646b88d311a2235409285510aa625e2175cd7911b235ea174c833140220d2171c96b071e27341c442df90b221944bc42db8c0217fc16cc70102410b562c2896885a709e413884e905310b461058722859f2e7c5da40dd81ba257a165c9630b3e19e2164c96b07660a7a161c7a912c90b06370890704650a964b582a3876a0a7a150c8c9143a)) (q (ReplayFast.packedGroup 6 0x108a0ecc59703b107762cb8d2503b917fe6a58d4e8bf3352c6a844eb89d613bc0904103822e040a2f4c1f5054d0d761ae89628bc32f045e545db8cb2195409245d992c217cc2e9c63f02bd17364b4812508d21b5c07f423d92120a7a0fcc1f9047917264b583bd02760a7a2bbc8410aed16fe23a89070e8d14fe58c853f162d156e4b28cdb052a156a2dccd811b060bac6b48d6c8b6f35e42c68d7a8b5f217c41b45a58e0620f441645a3994a3224648459d8c5e2844316415b8d3618040ad459b8df61bfc09045998bf225820edc8d906e225a2005c33303b6002c2a98b868017069400543339676259c2008b3c83cf0ccc4b5417782ee11740f345979a52349c42a459589f212fc1d1439387660e4a2c9c37f16e916464b481f707660d322c7c7ff0645163647988f10249162e03f84c5055516261898863056112862508966856f07b415b83f4820f041c1e8458385ca0b822c0c9670ade1b0c17a44fd89f213f4090402f808a00ae017802a821f259c09283c30d92043c39444d18a7a115c26889ed0a3515fe4af853b09760e722bbc4ab05ed15d62b289ed09010c164af812508d60c122b9c95f0a7612ec1d245678e4e1ca422e8543029d09be25f826e8903258431e84808acb258431e856f0655150e47d896682131c8c084872081db0ebc07683ee806700cc01540e781ce1742083c10707a515062a1854112f1142610585090249107e6688ce919f6107a2b1c20b024a1b24394456189520ae2294c5290e51157e20283e48abb1774092455b99c6156667b8d0a82ff25841f58a0307dd056e25f862c819b056c066817e8aaf324465245559af223cc6bd4553973205cc5cd45519a060b34682454f881e07dc15389d9056515366ad8d6c8a97257c03e80d4814305e42c280a08a932e642f78b9a8a8f2f0c5e545458dc60ac229bc5790c6a03c42eb4535817e0492299c5790c6e03c42e845318586032c17b452f8e96286c3a6452d88d61d2a115c9eb045514ae5cc85e71735141e627827318a1028605085d6883f107c21d84211a3e108c0ec85068a4b18ec292452993ce1c9a293c47512bd126e2b788d70751047631e849a81eb03d408e897881df03bc19545258c8225e228fccfb1a1d113e1d98390808f011c227451784160494286c6d50ea1142636487248a0f109c6a884e50a03357c27acd711b01139619f81df04b20d0c0e382810379138e31f812489c32f2c5ef445f88be25aa26fc723142a1c9226ec4a90f55136e22b8723097a02b44f6851e89b3127c1d1445188a2058226bc5790c7a18d226ac6cd09a71c84054872889a3115c29e851e899f2594366892705ed133622d88f90e41132e26083a28993161426289390c59131e4b284a9087112f605680a90a3503261d780c9065512d64b38469078512ce34082ca8133026404d811e89630cc41de8746895f04842498160895b063c0c6843e894315bc47983a8893715f431a42a382620a8a24cc33107661d1a21ec20b0c9210f224bc4bb0a7614e224ac45302c1124e2d485a7024112462d58388891f04cc08f448d860e025417042a1854225a2057c7470e960404057448b8b4a168c090444392ca128c4938438813b0274221448992ce249c36683dc88732594366843884f715f413d4487824a082c36b87508787259c1df83c30d9212162b7812489070cb410584818ade0faa23fc87910f6048223ec6c307bd11ee25d863f08f318dc505863288c321e4230446991aa235c09243178d860c5a230c6c5062d117e1c489b7072111660e981ce889f00bc04d812f005511360fa81ce889700b41f8444992da10241f88447831e063408f416b82d605bc113414d829a26cc0a7444582d605bc0914443860e0b82185c30b12cd00c6018813b0055110627b83a2887f087c110811e887b090c322820a8877343c688829519ee3364671443992ca20f417b443792c6167c34083b6886b258c2d48505036110ce66f8cf2886332dc666442f991a32820e5cc8d194d069e0d381ca883b2fc4602436597e2302a19ccbc717b50c6e5e38be083ab07545da429d96f22e4209bc137171509965bc8b8a83ab07240ea8ba0839304dc0e48b8c826f070409b8b7a83cb179c0c083648257169c43d812b0b0215ac13241d1883a07920adc15b03a105fe0ad8b0702fe0ce458f41c182b6070414e8b0883c7078c18d433f867e0c6a216cd771b0d10ae6ba8d86885335dc6c244279aea3612212cd531ac9108e6a98d628843348c0ee441f9a02345220dccff1a2910666808d12882f33fc689441599aa33b2209ccad1985102e6578cc2880f32bc6624379832a32620c9cc1103250d8e609819286b32fa45fe435197ce2ff21a7cbe917fd0d2e5de8bd28017002c5d641db80162eaa0e8cb070381056e0e8815b15b9074656c8af2837b37540de41c79baa376a04bc0971729069604b8b928017025c0058b9682cf06945be40978696071c0ed81d1012e059c5a3434b834a2e021a2c1a516fd06f66ec81bc84b3372c12c431b9b720c6a1a1cdb506f1078e6c981e2867f36440f141df9b1a077a0eecd3103b9076669781d8851f34b414783451a710a3e1478d44832b31740ca41d798b6075a0e6cc590399072e62a81ca8327308c0c941c39842070a0d7cc1f035d069e60d81a683ab2e240e4c13716ed070658e817e826f) (ReplayFast.packedGroup 6 0xbe4057445188c611421b2c365035d1c7643384b28e2f0c2c36683be8e2b257c43384e48e2712fc379471185f21aa2387c6cd0d7d19363268c9c8e1b1c344b48dc51276371a386cdc50822371a11acbe504691c2e4b087550eb6082c383c4a5049e03ce28e89e50a4103be07980ee849f0ebc12783ee8e0b259436386d08df32ebc2cc8bb08def25ac1d0845e8deb18ac6b846f38e0a1c1c0904205840a0b0a378c96711aa0efa247c135091d1bbe20e81a68ddb241c36b870708e61d32375c6d70e991ba6157899f05611b9e042874c8dcb05440c080eb03910e2e2a1838a838307040a8cad502a22b5a371c47510d61d4a36fc8670ea51b4e3318ca88da3259442784ab06451b3e2fd85fd02410f2e4b28323144e0f2a0e0c1c1019a14fc58146bf92ca20f416146bd902620941cd461587420e2a264c96903ee1852216c6a709910b1e16387f9085900ee01d80390e4d14ee207853a8d7707dc20785b88d730aec03a83fa8d6f258c341838c8d6b06bc5fa8c088ce3098c28345f9854e27441544507844e0adc15680750245070e1b985f8835f141c0d741938a0e0d3c5f2819317f20694606841303860a4c33184171952075465f842719a619c41bc41a78a0e069a359c50703850d8e28383628d63141c0c946af83ee0972356c4e9108a20da216c42d02451aae15682ab062607e43a846a990ce02ba0a4c3ed0291151e4b185a705e50b6e38182da86df2fe411a836b0a8d076e1b781db02451a8e23784948d3b24f420283da8d1b1a44514868c8d2f11d434f80e48d2b32c43b48cb28d2725ac1d084908c2f076c30b46918f321e5c1d4468f8e0e11cc3a3468d8f321e5c17a43d392d20f4c51483da896720f437e82e8886f17cc4b18699086e2804259444f92d6113c4da82c88d1720f4343461786de185a281c9690232140a343c85f053119fe03e8307054d141e60b86611829025e28380970cf22e3a04bc097174d19e65cc8b9b13762e1a133ccc9198e099c3c38964892b13bc24a4677875228a417a46758922258a1e8c33107660f4227dc70308a113de09a802e82e313dc27d812082db05c40b689768ce725e4320891f07dd19c66738d8119f635c468785690c5519be5ba829d17462e942a98b8704c919a649a80088bf303b409244839276100c1e9443d88ea10f2219cd0b1a1a0da46778432887b1a9c0bc4359923a051a1a7c359069e2fac5f68be3137e2f5a062c51b018a14620a5c95f1602052c066442588f6084c105843d0afa18d445c88b50465108e241896083bb077421241cd83ba108a0d7c1af039905de0bb8ba68a0f025c5d444258bf210920ebc5f91ac106560eb8507032a326a333c1d7192d198e0eb8c9483b334840ec466192c21a4232ac43f0ca90d16037834487bf1b4c1ef4657909e195a190c32112c110864b1869f084100be049802e8aeb15d44b042a3854625aa265c4b312c511062fe84a308810c5e43c831680630844018412f808604ba22ac78b09950df622a837c86db35e46bd832906d919762fb849d096e0e8a230c78308c10786139895503c10a76199829c8caf12ac32b465988ae1c9a32bc6cd124e1eaa32ac709107a20ca2b4cd1f03b10d161a2896687bb1a64057434588d215bc1ee413f909604fa190c5690c7a0f9a184c96106420eba170c30905c1036e4af80db132203720eac345084504be049812f005507260e481d5059e154c5c345ff9a160a3e2ff8d1b051d177e4748d7a86cf20f41b3455d8bbe1572075cb19162e03ac29f895e8ca70bfc29c46518c96068c41e86488c9f098c66c43df88fe1afc1ef464d9962273c659464b8f0e098c4b2464984c6259216cc70305b1191e4b683a713aa0f82322c8670c8711d43a5450d90be1432319c95f10ce0e6a1b0c4ed093e17dc1b0432194220c82318cbd706d62f7c5fa450183be17e428045778aee2592317c57b120e174450785d48b431e243c5812086c31e2c26183a2846b2fec1b08bd717bd074e0e9823486db0db44bb437d8b420df22edcbeb0bb62fb2315c5f91abd18a60fb83f48a0b01f4312414f8266053a1ddc68511ee0eea281c969076a0d321a9c969076a0d4a1b7c36f11b225a206bc5050a06048206ac0d51342035a200c96708020ea2313c1f907e9189615689c70555151636f85448c4701f415646198d0612ac28c414f8742053a30bc58d0006048a21ac43512c5053e01c814e8c2b04541a646138ff20492308c6df07bd183e42f82c08c1713cc422882c830f1c0423e41838306061c0634437886e258a117c45b045d10d634c8434886f1a6421b418982a6014e2008966804f062401380530245181e1af8cba8c071ca4269810d0249132e27c84ca8313257c070807501b506065cc8b9b0302062409145b9861e14ee03e82a685ff14ec17f45978dfa211441744e588ea0dda130c26103ea1162216c13d0249079e4b381e71ae610b42dc84e48843139c1ca441f83ce165c6a58cc119a632ec20f437983ce13921a2c59708410a3e2cb828e86670ccc1a241a78a0e069a0e6c5070399075e28381d6834b141c1bc4177866606920b3c33302cd025e1998096826f05dc199813683ab0ccc0bb81d483930ccc0bb81c883830ccc0bb81c0819b0ccc0bb80cc8697002c1a5433f83ce0cfa0f1c1e703c5077e0f381de884b352c21244239a96))) (q (q (ReplayFast.packedGroup 6 0x11fa16dc1f90c5a01fc15740a184ae11fc4b4870104ae0b6c34c85851272124c05044ed8812188a0acc4ab124e20f436684f109da04842b585f502b20fac285832d0e4d065e4b48585032e01fc31282af0f3710443cd42f5824211fc2b582f48e5f13a439747b58616191a34ac6e110be04ac34a479789561a0c184431b86361e5a226c493089a04823cac57b07a5081e0c682068d2b1a3c090461b831e081a226c4730d3205e217ec9690f3e24e42c287cb07a50ac61d0838905fa04d40f5844d023d041e2f984e30c350286050810684cf17cc0e1830902be0a840c486e50a4a221413341c79782100c34184ab124e36cc6778bd70c6217cc1b586b30cc632a420385750386176408583390d2a1b2c2db826306ca32fc3d58d551922105415e8ca505621e5420f41bd838e06f22e6c9690b0a1ed2150c969054217323f5c57506091fa64b185f30d320e52389c95f0e2618ca3f3c56f043a0caa3f2c63713ea135a3f1cc910bcb18c40d745e38bc617944bc4453909e114c30c47e1868e0fc2378c9610bf61a0c37847d1819a2c0c3e3c68308411f1606682648f8732fc39b47c184e21f021bcc3791a161e363c68d808f83100c1f847bf84c6031c156477982561de23dcc85f09651ed64b489390dc20f4a3d9c2ad055e24ec3cdc1f907a51de623080d68e6333f46874185973206145cd41cb83960d7c3bb43cd907a1afc4f783cc87bf1de45cc43d79af2185c6bd436397320f5c5cd406380c601a41ef419586c60652358c6b1032906961b181a484b31ac40d241c784b2071a20ac73108291e663988ce88e6f1cc4673417782ee1cda04bc0970e6d1ace60786b28e672e943994411882224ec4b44743908a1d0a355c6250d5506c60d889628e2f1e644b142cd859a258a1aac35512c507160e28962881f103c4b446a38a861c5a346c68d12cd16562d486a285170e842a1828b04b50d16039834484471c2411145358f36258a21bc7850b2909be24f826e82df14d44b240e3886e258a06dc0db0ab500fe01a80e302de00fc02e46e392be21ac23a86e30d2e180617c820a8b5f20f42d742578c02130c34c825682b305644b047a9980206ba3cfc9390d321e7a33dc6990be619ea004c933001106c634c85f303611e9e20b8cfb03aa343c2b48d6712d2259c6aa82eb09f513d621384f48f4b217c34747a388de173a3d0c939098a1a9c3cfc5850b3915662ac81d882ab05544c581528cdf19bc399479b89ce1a6c166479989ce07123cbc36b17e91e561a48d6883db07b41fa4793841619123c8c53513ae195a23bc30f0edd009e4af807d01aa11dc153802703f204f4105874c888312fc22046c78d8e1d54393467388f60474092441d8ce62582055c0ab011e17420d3c41d034d035606a895e890b2bac5ba895f160214fc0a84327890a0c9a3bec3070c4517360418071010217321aac69b06a91c360eb8d70883b1d9c20e41c995d62dd43be82cf000a072234accb119661a54386478f8dba16fa3c6cd7103b218aa28cc0890a31029605285188e7307e42fc46078c0e1ce23b0cca50eed052e64e835f0ec100be0a581c1005e2baa1e7cc0d0d65076e6bc81db1af50b362f98683079d0b1e16682c68bd3100c08f81eb0bd11e065d187328efb2bac5ba82cf02a214ac19b476f84ee1dba154c075059a0aa23bcc1e51735165625185948eef32ec39c41a3907a035c0d14773834211a23b8c265059d16562fb8594832f17dc0cb476f80f20a9a26fc84f09bd15f606887aa879315f446b856f0c7a0f223b4c2cf17991d9e16783388ecb340c6828551058f1ffc163476399761ce4671412d97322e6c0c0812d07ad1d86652841e8a072f342814107820e25a2281cbd70c622f7c281472b99ee17fa0d7cc09035d1be60f782a689f7109c31584f589ea0de226fc20b09bd119622b8722886735e43958d7a863f09d422640db99ca33dc21986f91a15010e03a80da8063010c0498030843b0c7c10e43438686047a06ac07d01a910c623284fa86bb130422041c58d3e0d7450981c4885f10bc21846c18d821842350c0d512bd0cf64b089270679002635080088e8b09c4173848c83e709c40f943238d9a0c8a150ca0b054114de5c385368e5f219c41940a5814a1472378c4ab02b3249c0ac4537826e1bc229ac4ab0e5d041e29b833b020e14d431646f1859e164c0a8457390da0022150c07101020a82182c5730609179e4b386cb0de1163e253858e87af179c2f78124854325a423483d705421b5c2be812489bf137c22b82b881cf03c4073474390ce0b4a3a0c4f108a61462362c4730b9d09be2fb826e8aef1b142bb470d8ec6049237cc29519b11b9631f863d0a4a1d84092434383d601da140c3430501099e2f8814083931be437241518df205440e4419384ce1c340c941e78e1a079a20fc2670e1a107a1bcc70d06f110c61338430882b099c20a429384ce0a4a09bc151026d03360a880cc859f1be4167434b8df20d2a005c6f900162ef45ea42598e1a0962140c70d05011ce61338cd08e6f1be45dd47338df22ee2398c26719a51176427845d0a311cbe42784ce864b11c43a3421d864a087412143a792da0f8c4de83a68a47139c17f85228217042c127472d8b320e32271c63d09c51cae0ed812d0b191c7e36784ca8a072fdc5e18338881f103c281446388ea) (ReplayFast.packedGroup 6 0x82c44287270542115c0e1407988d6084a01dc96b0662009c1da896100f625a44b184b310ca21642f989270dfa04c441e86cd070e12ac3418575128a0fbc2ec83090416149403c8053007623d4468814102e6054a050cd0b03b101ee4b084ab124e01ec4b58027076a25a418b86fd107a0cc404d815912c61a0c2f986190bb203b41848457024a137c44282a08137083c37b409991ea0b7a03dc96b004e1bf41da8969026220f4366833112c2249c255865712c613cc25983870d060e0430c845d10b221944a280d105da115c1338079924e150c1d0849b09bd009e41e896b066201e405080af12d2258449380f112c6009c4b58079014203c44e6807b04d20c0c2c1809b06b6112203dc96b12c202bc4b48079014203c4493883d0d9a0f3422184cf098e09c40b2836500ee04d40998099023e063c03d40278dfa1de401380e512d20c5c493883d0d9a1a5442f84a307ee0b043d5846d090503960f4895f0d3e191443384750eb60be42438837048a15bc073865f0cd60caa013c3170dfa04ac22184c70926048434a843108e6107c20482710d2e03944af817b012a0c1c01341e9881209a41728307091a13b425681e8848b257c34f88670e2107a614683e48347025417041798d3e1e8a078c96112d602bc4b480a1107a0cc407883db12d625840578969014205e41ed896b00f202bc4b089cd12d20cc40d18135136a04cc33a896303d204ac1c284f30d06195c16d812907ee17f408f807f072a073c0bd8247048a1a8216dc969107a0b642fa82e902421eb43d7843107b9068e366883d124e071c4b489630256195c16d82d90f7a0fda0bcc26306b605e409a844882f3098c2048927107a1b3417185430742258c0958179124e20f436684a909460b6426984b508fe049c22441798f560af4282862512be01fc27f869f07ee0b6416d82e90e4203442c4839d03f202140c340f18dfa0c5c0bc896305d204ac0d1831310ce10244af80f104c613b414683e281e325a43bc812b062e249c22184c7092604842398431083e15bc072862f0cb6199407883f2883f082c376812487bb0f4c2bd820287b725ac05080af12c2249c4b4883d0d9a0f3422184cf098e0d9409a813303d601dc2244365924e20f436682db06ca15ac16c4385907a0d7443182d905d10d9617185430d190bf63338ca882f31ee44b140af814201e441e896b06620ecc37e8961124e05e44b182fd0be605bc05782e504e20c1c24684ed095a0a342af40af92be13fc34f864508ea219c41b87550eb60be40578947128a049432f87e685fb02844b1817912c212cc189886712be0bf413184ed057a195a17ec96102dd0ac60f585e900cf063c03341ad88da1d320bcc96b0766258c198885f0dfa1b3441e8961124e071c0cb85f3023712ac34180ec814325ac19889610142258c0bc896112c617cc34c8927107a25ac19883b30dfa06b44b583310d9a258449389630d3217cc1d982b10806028413886fd05fa195c3ce82bd0902189c08d89610be6249c1ba86828237108c3a6846d024a046a17ec96102dd06b64af84ff08ea219c32282f907ba20dc105865f0ac905e64b4812b02f20cc40d682710d9a20f449389690b0a04ac1838317089a0bf4221417992be11040bc8461024106b64b4858512721e7c3e983d2829306b40a442b18dfa20f442f82b1055315e431e87e4814325ac198883d12c20aa44b180a112d204ac2c289270d9a0d9413183170966113418982fc86cb2584154896912c604ac4b5833108860c5c22642fd89460fdc3d5807f057a1eca050c0a105fa0ba216dc2e30a860e8424d8602855325844b5833105520d241a3831712c604ac25987b90626113422183f700fe17e2154c96b07660d7c64e896106d62f5c5ba8167012e2f045e78be317f2002c1a88b87171e258c25987b90626219c4af8b03080603341328733179618c43598195082605bc13182b70d720604167833906ca199c6548cbf082a0ecc3dc8bc116ea12cc4338b03019a09944af831304c61ae420182b703020b3c19c8d891ad2327468b896106d630043778c93194a33bc1af896109561a0c32b8db30bb23554154841e8563065c0e3c7df09b9065e105851708da14ba0bcc6990b5211bc0bc4111928e21a433440ff93ea18da03cc83d12c613cc4b0861908ae195c22986830956249c03c896b066217cc0e183ef020a044408d89690b0a03fc1ed847f0c3e0fda0c3c47f030e048208dc657021a04142f984f307661bf412e88170d6d028638180a112d101e64b184f316ea059c5c38b8f15d607041328733107a1bf4174831312c205bc3c880790e5e1a1c30b895e80f320f41748657023613cc229879102de182c4a289470626345c5ba8167012e002c5e8834f12d60cc45eb836b17c62fe403c86990be60c4c19883b312d20bf4095858504c6065c090847f08fa0b6c2a24079993a1cbc343895f160607241318bcd0a061acc0ca862302de098c2f9861908ae195c1c080d109561a0c22e8791124e25ac6c4833107f61ae403c83af03860fbc076870b038e04442928c8911ea0e841588141070a07940c4462392d204ac2c2831702420fdc03f82af0f360ab230bc26309d9018e03181248beb21e436042a99af235ec1a082a90c2d120e4b482030f6e1eec3ca42db88220b6c241450b85261cdc3d344f184ae)) (q (ReplayFast.packedGroup 6 0x32741af87608f3f1c24152479d92ce110c17a479b80be258434186cf093e15bc1d743db8dae0f6a178c2f112d51e5e37e85628f2b0bfc079450b9aaa32741af8ca90826142a178c3bd04120bc209ac13512d91e4e4b683f10b0a186a3bfc96d026a1e1c3bf47918492092c2fc462392ca2584311810a829b25b4201826c80a7014c0a644c784da0fc44b28787096508be34188450b3e15c422d822f08d6031424f855d0d92131a079c68301e51dfe4b5839705911a1e42286868eeb05f436485668147028c3a8477392d6085c164475f8d0617623a0c96d080a09b2360c12105b21b021e3c56d08d50f161e28174877f0efc50283c687b321141ec47278a8612d2285ccbf0a1503ce25280f28e4b0cc41c74455893e1152129c6fd04a51c8619886688e270824349433d92c21a0419e471180fe01f4387c95f0d3e13fc17044958242166c07643ff942e1c8a1fcc3ff07f2125417d81488a8b35c4214854487b30b64417409192d20ecc048413588060f62019c135042200ca385c635017e18b232bc7750bda195a376c96b07060a7a18bc96117820c5a0a3c9270c821fdc4758146827f1fc409f459d8a860cc41c742d58822100c16a859c87270e841c946d18a860b8a360c5a105e50e4e1048392856f100c13182b68d670cb431a412f844204ba357c30b07c51ab638482a486f7150c1bd46a5942e1c9a2ecc961094a1762296c75b0a590de641e83788d4307e4357469792d6085c2274229842e08a2159c1f7061e0aca311c6f102ad186e208840307a5165e279894710ca165a2e4c96b04361722134c96b076a0e3a114c2690345042e4b284f310821a0c255810b070106d623a8907045105a60da804902d1159e3118728892b0fe424a4219831a063c1c140d18416084a060c0d101820862294c313049608ca0bbc1771732025c0b38b7513722e6a077c0ef12c90bd617a8966835b14a42b3407180de01c2083c06f0359020e041810686130c244b144f792da09a41f8447d90f211f2179c87905e50e5e10b839689df1dec27740ed8b5203b222ec7c712c50bc622e896a832308240c8414985e20522088c6a50221126e30d896c8733126c4b34207840e25b21aec7c112d9026e04d896a8013241400442878e1e2592136c96d050e0fc2033c26d00cd03fe07f863480ef09d403b43538732259210cc35312bd011e10c80468043086c27b401d8efe0d7200cc01d0032060200fc021003e06021e6c3cd12c91a364b58221043e0b74224410b814a042a334c96b053e26d41c84665896a0cbe208832e8cb30c2c21c465791fe050231bc9610d9e17d41d7462f84e6096a30fc61f12c1188e4f287248c3f12941b9451d89fe219c061451b92d6123c30541398d06146c28e8457094a11a2035c96b027206fa033c06b00cd186634d890302210436082810d0e91185e384872e8c2b14942f98478867b0cf44b04611802e00440f58409054d182e2a183888beb0c2c1d345df86260c1c41745cd92c6139c35b45b98b56258a2d7c6fd0f25128e1c182c885e71b0c30842398626217c156420590be08e2070c383094503764af80e101b906ee4b1849305e503be0dd82048193032407781248a0710242dc417d8a061dac0be45ad97962f941b7457d803e006403a8227055915ee4b489070b9915e64b481f5081d15166c081df0a8911ae22d88f90b59068e17281a2874717f41d144678b560a7a1bdc96b076a0dea1bbc95f08d2119c23583768abf08741f7414b993a199c0a545238eb61962253c4a70afa147205ec0bd08f101c603884570a45010e4af80e100850d6e644835a8a8b078c14081bc888725943c2844288fb1b7423e409d84be027228cc40303ee11dc1c145038a4a1db40be44ef8dfa16ba275c2d90d591376149841689a704c42228168894713dc08f433d89460cf21ccc77b12361f7438743978e1220f41744353873227f41cb411992d204641a9441f86260ba209dc13b083d03564af8049036a0352266cd8903bd094612886fd0eba1ca2264c5df1af1131e16c84cc892b0ffc4bb448392d2100c2c8446791a2234c3b9445d82621852229c92705e9110641e82d9106506461d08190885f25a420184c881ab257c18780d4883f04e408f431b97822f2c18d8960882b1e5c4b043f397ea1aca0d8c49303610f96233874c829732a40a5410780de15bc083414b99de052a1eec4ef08a50f6e4af869b06090d964278364815f1bf42f980ae86630cc44b5439d944a1b421cdccbf0829052e644835f192232fc20a814a870f289c28c8156870b150c1d083798d9a1c821b2c74102ad0d6e64e835f085d0c763af86e4848b1a644af84ff08ea0c74389824483b7083c3a2401b8036076a18bcbcb0c61080e10185ed03750c2627586b685c3149c31942db841e1a4a161c4bb0c6d037603a80dc8583009c4b342a992c61a0c27987e885431f444b142678b320fc208dc11b12c106b610581ac83d3257c34f81e8848f073467b842706f107a637e895f09fe219c32284750c0105ee18583a682e71a642f982a882b31bbc0e54153897e0e6a078c47505f103b6239849481cb123c1c4407b83f21b8433f403b8a62180c161402792c225ac013803b01360cc441e83b50dfa258c03d40af90ce1a6c23d8079841601e4243407b8be6249c36684ab0d0615d418485d909be) (q (ReplayFast.packedGroup 6 0x17240c080150f51000600289690b320004353800512d216640068015025200a40c787a912c2258c22e866f0b9a01c4433810c800300040c680410fbe25844b1845d0cde17340e182e30a86259c0d7896b0e2621144a2894712c21a0c3538071009e09bc24f881b0055070e4b08867021906be131864b02dd01c60e085a70b562584341896b05c61c4c4a389450a86259c027884505b201c401540df90ce1b743798746800325844b185990002117203ac11f03d61be2017c907087900062cc800512d2037c0d786a70b5625ac2d48599000a25a406f842d0dda0b8c4e683b903020c3c1d68543073e259c5c38075005e047c0f58343000207bc24984bf08860b541f1828907e906be433810c827f1b2433b410d88ea139c353810d0dba1b5c24984bf04f6194a03ac967000a25a42cc86a708f610b45ba866f04ca0c6c1678b99173606141b181e50f7601d423f8443097e0b543df40df800a25a42c28b750b3225844b1845d0d0616ac2d4896b01be25842cc845d12c619bc15081c1035e2baa06fc31b038625842cc845d12c60704575813f120e037a0e1c033038608640c0860b12ce2e1c2ec8265059e0d8c3dd847f04de127c0af862107a607e436c864b0a05070e2cc896312c21a0c4b385d912c21a9c3a1804f0b5d06be06f813f827e038206fc96312c216642e68867021a1b74249849f128e251406f821d0dfa190a0c0c96b077a1bb209fc001025a1154249412d861e01f40f78610821b11d4483823281bf25844b185990d060fbc1858743074d03760e08264810716641904005800a258c2d582a912c10016002896080e32bac24f85150462124a015c5d9019a2c0c038815f0eea0492012c17d02bd0016002868312c5001600280cd16061a9c00281c115d600940668b03005616640418025000a0334581802b0b32258c356869712ce17644338643041609c4027408388ea219c4b184e7092e0c1c06e8475098a14e428780830daa1dcc11940838a7a166417f84e30105037620182710dfa1dcc119874b03f2082c35782a700fe14ca041c0df07cd0096012896280ab25ac1d0826880a31a0c25589270105009600280cd16061ebc0158b7502ce25ac012805507421fbc13480510fcd015634180cd16061a9c3d7886708ea125c2cc86fd108a1cbc325805512d6166422782e30432150c3b8896680ab16bc027896680a32e1c3d9404f8aca17d419784d6804b1a9c4338475092e14ac1b180250dfa16bc02783630a5611d437e820b04c61b7c36a86a0809f0b8c4b2854309bd00964b583930fde1c2432281010e8d00160158b750cde0c6c4b187df0c622e1c13282cf0a5615244b087e516060724027800d0126014438487d1004a25ac3f3843f000a098c35087ed12cd0016422859709e61a0c5cc8b9b0be217ac2cc89650956100c02a80050eaa1b1c0c0851101ba0c4c2ef813f128a107202ac9650956165c279868317322e6c2f885eb0a9216643f986510c962514259885908390146341852b0c161fbc4b386fd108a17643e5404f8cde1ea402787f1089d013e33787a912c60c6c5ba8631170e09941678549003225845cd801f0fbe00ac02a8051009e258c34c89610d0613cc3d480010b3230041ca81af0b62124c1b0849f08060f8c1fa83170616089c29d81c306260434382405592ce1524295801f00321fb420181eb063e07d41fa822700aa25940968927058e1c12350c01f00320adc2018227025a141c1fa875506261a823f9c3e30616070a3f8c21512d51fbe4b583a107111fb637e868310be176428b47e58cde258c18d8b750c622e1c13282cf00561fb43f282c88fdb219c23a84ff0d3214ac2d784968fcf083410887a88fcb25ac10a821b0f5118c63378631062e30040d747df801e005c3d447718f96135c197856488cb18f419684648e47087c11087a88d5f09c433f463192c60a8c4b583b512c206340c785990e12080434189670bb20d342ba89270bea098c4b242cd89e60b321a6c20b108a0e3c2a1872312ce115c2b1419b89e61ada015c961180206bc198802b0d5e241c3b8804f03361664150863117822f2a0cdc40503360d32150cb7502ce0a823b8cb7502ce16643d48961054319bc17682a08d5f0cc414f402b866200ac012829e8b6717840c940338b8616cc5c38b9b0ee100ae4b187e70d32100c5ba81670b32024c01587090066170c154896080672e1c5c789eb12d600cc279884512c21a0c3ef878106360b3c13280cd16061d0c433859d092e1abc3f289668fcf2bac0e0866f063613cc57581c10d322dd42cc89610fbe1a0c1678265170e170c1ca47e58aca1f2a3efc9610d061a642cc8b9b0b660e523e8c00f001a0e0c4b547cb8416119623285628f8f25940ab816e8f83055c01347bb92ce1b2446a83be87ff148c3ad845707fd1a1e2d0868685db170c2d98b8717361eca09cc2ed02711ea63d48447062d1ece5c7878082e325842df812b120e1b740908643016702cc3d9415392be05c40a981208f73055c25947b798020f3a3d9c21d02bd0efe1df896686370c6c60081ae8f5f033458184e88f5b0cc433444158d1a12320c4c18912c2249c20a407b84e201ea33bc67712cd10be23a886f121a08ca165c9630d3e0b2a1e0c96d088e07ca0c1c969078210ba02ec18300b91eae5f18bf88f47239c47689788ec3) (ReplayFast.packedGroup 6 0x258c1ea89610b3221ec43c885f004a035c34a85a109b10f564b1896b07660ed41a3896d117a22fc45d887b116e21e451486fd020e0f520b8c3070a4e05c21ecc1270d1e0c4c2f443d58dfa166409186990c5a18e438889610886138c196826303de1aaa163c85f058d09861ec859907aa09841898349068e25b445f88bb10be219c4af876f07ce25b413a80e487cf14ec316869912c50f661ea896b076a0d1c45f88b704da25944b186930d32173c239847f07ee25821eac963068e22ec45f896d12d60ed4106821107a609b44b288b710f21a641ea847f09261b12130c96b068e25b445e88bf11760984384820d04221264239847f07a609b41ea896484c322f44b583b3116e1a3c23f812912c625841fb896504c203921eac96107ee258a1e9c599088e0f4a072c0e512d50f4e4b183c58d3218b2072c3a101c90eee48386e10ea50ee61da84d2876f259c02f806912c21b3c19e8065045a1f02038c07112d6082434982a8875f04ac3e340cd819a1e0439986790f890e761a68b8f0e66037c5ba87c4869725943668927073a05ba041c34b01050d8e18b8323069e0c841b143ad8c7e11921c9ccc10e6d0dfe660879886fb32fc3cc40238cce008a1b7c66719550ce6331802282ef05dc5e7433382ee2f42005c1770015025e04b8bce8647025c5e84317812e002a0a8c15106710a760a88bcc8383070414e431583820cca066c0cd0539050e3748142809f013c4b6407b881201ea085c10b12c10b96251896a85c30c5c4b2410d89d2043216ac0690f3507ce0f9896c859b0b344b140d984be036213fc923077507f620482d4820f01b40834171866214a20a2c6fb08f903b637f80ec80e301c46008bc1179605141bf8096828b0c545e886b1046a0f3a038c27f00e228044a389450dfa038c33780cd06de2c0c40681450d0605c433780cd160611d434f8b7502ce25ac1d081e7170e2e3c3c0852b0be6125c15085ae82e325a43c786cf02e2259a038c96d05ca09fc0fe807105c217f42fd866d0b36205c1be42e180e219bc34082e083fb25b40fe80cd1602076c4b542e592be076c4b5407192da03340388b0083fb0ccc04b8c0117ae07f435883cf06460b921bfc16701c62dd21bec33312d619bc06f869f06fa04c438f80550f1e25a21b7c0cd160621140e442e78e021e24179427f89e630044b6827f0a6a2c0c0668333012e0c545e886b1079e2f042d6427f8d060b9c341836f0cde1c5c1c680cd0b4e17f4580896b10ce0f6413f84ea85cf2c0c066866f0b3e19ea13fc2e704fe083c246436f8b3e1c5a041c34f01050d8e1e786b08107020c358434d819a0cca191c0e30cdd0c865eb836b0f550c560058bd1069d0b965e88be306dd07f65eb800b06a20d3c1b58bc3179d06d62d3869f036906e60dc83150789048e483844c81b30b9420a403d92be048c0fe803d01b10c7e4b1849308b90c6e384820f10650c5e493832285ff218c17442f799de156a170c4ff05950b4e1db8a0107290b3e12e86990d65028e0518746858f1bf40cb40c588b60312157c5f30d3611ea156cb99173600642f78432853325841f583af0d0a087213dc64b12d9003e00b800f078109964af84f9097e0b82118c84f0a4507be36483d50ff20af44b241e98416084c483846d090d079e4b5813104d107966aa8d5b03cd07264338298838707e436e840e836f161c2c28482835f259c2b58488835b25ac104844e835318ac2a2418b8d3e251c49989050ae5054e4b28153058105d60db817482a709cc17b41458e061652086c6a70219050e15783f500fe1044316410d88ea219c24b40df970e0dfc3d940838b5a0f3a02bc2fb12ee0e3c02b815480e31a343a2404f888e06a2026c20f0c2d00ce29b83388023005c00881f0805704b422340258dc2241c3474023880e102c3268ca8801b100c338400589ca257a000c96112d6000458080cd0cde0c6c4b1848516ea00145c38265059e013c2d585a70066258c295895f0d3e2e6c273800d004601344b382e30a86166435b802b0d0625144a38845004a1af425f82d8804b2e641b18143028a042436481ad0a2a0092027c59908ba257a026c1e912c500ae23a895e801b257c2cc857f0b621172002c13100022c04066866f001a000458080cd0cde0c6c242895f12c613fc34f82e10976219c23a87150dfa1a0c289850f0b2a0b4c0388331076a12c42d789690dba020c0a9400192c200ac0008b03019a19bc4b58131004600144b3402392d61f9c3f7400580022c0c066866f16ea00ac4b1896b02620034002857b021a33bc4b4812b02ce025c5e881810f6e037c37e8d8900160d3c64480ed0f8e0a54027860b0a861c8c68b81a50cc6062c0008b03019a19bc015815d12c625ac09887c10312013401187a88317336c6d9850a809f21144b186830d3216642ec804f0f9506065e085ac821b192c131816e81bf259c0d7807192c61a644b5813112ce06fc37e86830b321764027834c8057259c0008b03019a19bc18d800512d2241c4b18b870d322dd413281c912d60b3c00c8961030a007c5cd8b990b3204ac06f857b12d2241c0c5822704c600ac188830107f201c41f140df92ca1184221844c80e30fa41f6897680571614276807100fe0ab401582ae80e311e416a863f0afa0792015c1f90c3500a623a89070b4e037c249400d8fbe))))) (q (q (q (ReplayFast.packedGroup 6 0xff402b406b9af223bc6bd404f809e037c5ba405f970e0e7202dc7c3072601663268ca480af1da42c9829c80a725ac21f82a4809f07043c087330cf20372020c66100a5009e2a98780802b11140f68445057e0b140b6401180222582009c961002300444b6801304c6110a009c96d00ee130c20184b7016202dc00a807f117a22dc51483e306161bf4009401190f621e401380110545009e0918962802300444b28709002a01dc03f896d117a22ec43d88b710f228a4013840304c605341f185990616258402084030e1201fc05884b70025010623f81270d1e11cc189886510b21d3415381f5088e258c21a80d7067612bc4a280a90dc9004e24081070846004a013c4c30f4a11fa009c6ab03de0492008c01300ee01fc4b5896d10f621e40088211041a272c0138041080604d40b883e30b32258c06b804f03ce048c094805f0986123c08f8623037e112c1d88349029e0a9c155805b03560c0402c8056809f258c4b085f312c2249c4b1833d027d010603b8027008211fc058827b027501064b6896b002208440f5805f10f621e44b1812312d60ed4035402792da009c201896c804f098c03b807f004e08e414683e2804f25ac008820d042200544b688bd116e1a3c23f8129023e09b40208963076e06fa008c709002a013c03b807f12da22f445b883d004e00442018263010e25b4131840301160a3411c868e811725b4131840307c500463848010810f01fc43d847f02ae02d44198239051a0f8a013c77b10be1a2c3a380b5011611fa008c015117a21ec45b801104f6055c09a85990d1e203421a401192da1b344b580e908fe049c0088077009e25b4074847f024e04ec05d883d00fe009c0c6818f12c6107c2f4402788fe16640b8804f002a22f445d887b116e21e4013854303ce048c4b1402792c208941bc811d0aca021c2d2865b12c5004609a81f1002209dc0998335009e150c013838e82e3249c4b0413b907a133c4b040e98886258200ac015027600544b2896b01d20824366804f107a085438483b3002601dc03f896d10f6017c0b8801512ca03a4384896b0412013c02f86cd00ee21ec3bd817912ca1dec441828712c61ec41cb417986f2021c22087b1079a25820b8c11108060c3c0fb848f054e0e3c368827b070a1ca40438735088104ee23f844312c103a64b583b30cd100560a689610b3203a443c887b12c6035c03b896d00fe004c00a84c305b211fc45e88bb027504fe4b185710d02122c1ca861d065504ee4b184c3067610d42498947128a10c40be84e3033e1ec423983ba81d303a44b6840500ee25ac3e487bd089e08640a683e106160a1a074c96d12d6004c03b807f0d7604b400a811104f603a4247813a81d325b403b807f002600544b28111145202c423f812700561ed44b580e9089d04ee4b582c904321ed421c40e98d9a03a2088c40303ee11da00bc7dd0bc6080a00ac403061e07dc2fc401380ee25ac4b688bf1176257c4b1801308fe02c405c815b0806005400b8219029a19641f04017802a25ac1d98668802b257c45e88670dfa16fa009c95f10ce257c00a896300be21e424988b710f622f40e2807710f213f400b896d0e0622fc4b1896b0026049c45d817908a204ec3688111088e25844b189f10be618d41ca86730c12181409f4111829a1dfc4b2401592be01dc26288b7117e01dc4af8963117a21ec0e28171002a049c02f887909fa01fc4b688bb1452100c0f581f1089218944b0859913e2044431a84930e06258c22883550ce625140be81ee843f111c3a041c580be1bcc1924171916e22f44b581c5024e047c3818669042a0c92027c96312d605c4110821f009e0f044b6835d0b32258413882170e1201dc03f88bd117e22ec45b8a29020e0b3c19d831309c60cb40f783fa844b082c373820b07ca1422027c96b02e2087c1108217117a22dc16e87a5009e13c20b8c8bd12da01dc1128669068e0d24334807f098609c40b882a6844b25ac4b6807700fe22f445b847f0cd20ecc1a383490f4a1a3c1898271054d07161d988670d1d040e0fa83c081d308541c1848f02061b4420040cb92c616a40e2407792c61c3c4b18077029a25ac09a827b044a25b420183e1061610e414380cb12ca1b341ae887910f6035c32884c7100209dc00886fd01d2123c1c7854309aa0ae41cc8960844b01dc07488bf116e05340df822512ca16ac12d847f07ee25820bac31102e9096e23986990b9d08964b5896d002204d40df82770275088e189885f0019078618e84e283a31b3441e872880ef166443c887b01ae258403b81d10f1613620e8c59900ee258443c887b061222dc45e88bb117e0f144b6896107ee259413186bb0dfa21e443d80d7128e25142fa81d1101a13620e8c9610ea20874341896102be0cac24e856f03d101de45d88bf0b320f1403e896d12c206340c788bd116e11fc09383d303d6074443c807d12da10144b588bd117622dc42f869500ee0c3c159854f0fae1dec4b28289074d074635d83d881d325ac1d983b5068e25b445e88bf116e28a413083d50fc209b41f0896506161b343c3835d002209dc37e883d08721afc0838531004e158c074847f08862582013c34704da25b43f089650f0e25ac1d9851b11f2009c0f081d1044a088c093847f08862582074c47304b602242ea80e90d210f564b583b3116e) (ReplayFast.packedGroup 6 0x52203ac40904c61414096816b00f1011e4b68303008e003c03a81f280f702d4020896512d6300466d8c891b1204dc68b8b7502ce0c5c1b58bd706a209646d9807b12d60154020896512da098c2f980630d3625a41578241047e08dc37e8967026200fc2c28143108a0ffc113813d0da2158a03dcb01019a0c8c19083cf06720a4c14c805b0bca2f045e54079877a04c4070811302d10106031896912d6015403c83a100f605fc043896708c2219c27f8039124e1b3441e86fd0966094c1098785128e251438c875b0e361d54047821d073204940b084a90cd60102043c96b00f2083c37b407b85e201e64b48063015e01ec03c806312ce25a423080870d1a1c743c2808480f325144a386fd10ce259c366892712d604c42f9860b047a07441cc8079043a12a40af868281830d7c64e8c8916ea059c18b8323069e09642098db312da0fc45e080010b5a0f3c0a540858256125203dc0af00c625a4043896708c220f443384ff0dfa20dc3c280c30d1a047c4b684090d9a249c4b58131074e0fc422f860b047a0a2c1cc867705ea01e42b58127038a0214254844703f201ec0e780c105220b82057c96b12da021c204896901330ef44b3896d0cd208641368190810f018c4b4896b02620abc34d84370132018c21b89670d9a249c4b4896b02620ef404387090e021c0c1c582f4810f25ac1de8063086e1a6c4b482af02620a7c0578947128a021c17140af886e13fc1b387830361026637e86190a6a251404387250c321bf4433869b0be6259c3668927015e14b41a281af0849021e2f9883d12ce1b344938543070a07441cc84d5021e049423f876d0ed60224169867d12f224bc0a34063810e345c5ba8167160603341918d6712d20c5c6d9896d00aa3004677836b0132259466d829512ce35541758d8900c636245ba8167160603341918db305e20354644836306420f3c19c82930532016c2f28bc11795018e031807117822f2c2d683cf004617940008220813325a404c877912cd026602a896b0132259c01c83a1026206240ae81be8133064c4a28098832717cc35b409992ce1b3441e85f3010e25a409586830956014405882a902be16a4320863b0dfa08c43dc80990ac5021e4b4896b00aa259c1758d551b12257c4b681db19120c1c04a827116ea059c58180cd0646359c18b8db318020dac0c9896d12d2068c279896b12be25b402a81db042e1c244b38927107a17cc4b4868302fe021c2ba83ff05a2170c3f441a392d6257c02a81db107a025418382710262160c305896708c21bf449386cd0be60e643ce803b104210d20c9c96519b6068c14a8583193a0d7c2f0814e82df241c6b4412192ce249c2f38469064d04766c481e480c725a44b382eb1aaa32246b38cef193a0d7c12d405580c6259c4b4896d12d604c402a86fd03ce03b415485a703821f1a031c9670256047448384f30d0617cc154838d0b5217042da83c900c6259c2da83c90b82241c2798683108a1bf405285d905a1018e252849f02421bcc36e87470e9a203440084bd00c5053e6778235069e0f3c0ca841305261b4c3e18cfb0836091c0c987771a2e329434687e2823b06a44b5813112ce053c279817f077a0aa434c85c30b6a0f2417f896d0d0605bc1318309025a0472184c96b0262259c2da83c90d320bc442283bd09e602f423387090da21f2a17fc95f0afe0a7c384886704160f6c36f41a989e617cc35b416f92ce25940b784ab03520d920bcc27b02dd036e06d878c80e7139c0398178833b33bc17f40758812063c0ce807485ff10ec02c8cfa81d333bc20d841719f60a5466c805a80b30df402c837e8047008c162829301d10bde37887c685a3082c3758124848f33bc671843b048d0b1664e82fd05890b3e109874d06261ce2164cc93194a181a12fc25f060e141a162c35f0f850a666aa8cef052a1e9a032c7b908c20194047428f924e1ee428e883d03a21b34250856b128e158414c427f908609fa0f2cdb305ee0a3c0eb81e4858712e424e83a2857f0c8c0c087b6857316dc2e38286856735e46bd84c90b6e23bc2a0429d84c6089c31242878c7e0b0a13cc5691b6613ea130c2910f81096e14a8d891b6616ca0c8c1310d9a249c3688399026220f4366827903221bf4368803a835f11841578471086e11a4090847f035d089609881910dfa1b441bc4221881209b2101c77b05fd07b62a1826883d716341e141a3842e068a0e0c543108a17cc341826312ce041c18585d9035715d43e541a992ce21ec0d7417f89e605fa079c26f030d02f62f9863f017a03ca0bfc5cb0be61a0c2e08394804f2e3c013417d911e22442b3417981021e520b8c52501fd05b62ce8516829f25144a3884509e604e2070c06701c101be0378073096904fe377835b19c904ee25280f3019e057a09bc217016904ce3bb837e811f259c366845280b7324402d408d811e023202dc36f00b5047e13d883304e225b208ec5c90891041e4b6840307c50236046852081d7127c0af404192c2249c0af817f00820faa02bcb8716022bac29f813700ad03a667d84191a1e07542b481a881bf07e412e40d786260c1c25940bb86d233bc67b4093882209b201ec95f012600f205bc321178616b205ac96b077a19a2058c75f12c1022e06282d0810f258430f868312c501de0a8876701d60f7a02bc95f1602)) (q (ReplayFast.packedGroup 6 0x338a03bcaeb00ee1d9a045c6890b3e116c47c80c5011604242ae83c680ef14ac0a8807701020cda056c0ad0a410346231895e819b04342d7404f862a013a05ac2fd0169030e43384e90fd5025620c85ff03aa356c2158d6d1b060252057c1a10249018603080ae8183078428640998dea0bac04c409385fa32440748ca503aa1ddc213819d012502d61af839a8133109c04c402d805a259a04ac063012902be02b81bc8137105c28f81d504f102660318d81012b02540de409380c615a404981bc812b077c02b40938a02015a042cd5b0109023e64e835f082502260eb8428810f18ac21440858c5635ca03dccfd1a2101c667d841a8017002c1a8406f862e0d3a032c00b069d018e6d9833e80c336cc0f140579b660a0202ac52f059d005e3ec801680a70b4c4b1404980ae257a023c40d02e900b6016896a801f32240074041895a1eb2016c699059a01040168047042e0ef4098829e808f000c0bf860e805b01044b4809b104e2084404802d000604c41bd85f3124e1b340e881c70aea082a016c9690082026c1da866905ae0b74098837b104e20242f98683075a00b40af830b02ca14543178296808717cc0b8404189e6000c15485a90b4e1a1a01fc8450f9500ee41e82028063150c1c7401380261922016c0b10355008e36b8755033d0056264806b03420aca009c2710f0e1c72001c0e30005003e6488760800725ac0118003076a25ac09881be800725ac4b6802316ea059c18b8c0119de3224001801512ce35540078d170dfa01d40168015001e13fc4b5896d00461bf4098800312ce07b420181d106f220f40548269002625ac4b680230006100c04c81628027219c263811f074e16640188867002601943518061116222a40e240318af204642238127051d00b64b28cdb052a05341318599000206340c785f51782324404b834f04b200b44b5813105c900b664e876106be219c2098293082e07546c481e50ad2067436983cf0b5a0a842e684750c8608cc4a381c30d060c7c24f855e801f25b4011896b0262000c138800f0936014a00ac003191225ac4b6802316ea059c18b8055180233bc4af8b0301aa033464e832306be0d3c12c84131aaa005468b802d12d60154011800312be005468b896d0262259c0f68d5501aa2dd458180cd0f3e100c600883d03a213543ae87590eaa176c01f84330eca36241528bc1179600c46b485f312ce1b34493807503da004c0bf8121077e0dd445888a911a619f416f823280630d7c5ba81670646327464483171b6625b4060864f029d00b64b28cdb052a053414980011782105c64885ad03aa1d841e786d3033a15a46c481e4802b25b420186af025e040a001c02d0d3625b4011896b0262259c6aa8c0119122dd40b3831717ae0dac1a88259002a32741af84131b6633bc27f88670006008c4b5813112ce07b435681d1124e17cc05884230955000e4b28cdb052a05341318293082e00040838c9106162f043b080970ab60c841e786d300b6067467d81cd03b236240f280311ad2091c6bc8d7b0aaa23c41828d17060e35e46bd837104c61a6c2f984030d72097c1eb80030d060ae414d83728063259c0f686ad055e004c0bf806f01a100b66aa802d12ca0a54677801506be322464e8c0116ea059c58180cd06460c841e786d319b61f0c67d8d0f008232443b0855b03b20c5c5eb836b06a20964209839b082e07340188d55005a259414a8cef002a0d7c6448c9d18022dd40b38b03019a0c8c19083cf0da6336c3e18cfb1a1e010464887610ab60764315831717ae0dac1a8825908260e6c20b81cd12be259c6d98055012a0c1c021803b12d600b44b2896d04c6008c00a8107061604c44b381ed002601bc34c82cd14020aa437e8821102e05140f4865d092500ee6b48d8909ea0f5c05840319a2e36240f2402d92d604c4011896703da1ab441e86cd0e52249c2f98575041602c200ac02d12ca25ac02a8023002a25b4201826312be1a6c27f81f702fe18cc03f82a704820a8a016c96b00aa008c00a895f0d3625b4098896703da1bf42f98403107a089449386cd09aa10dc016895f0d3625b427f81f70806098c083828d0b12162c1d28510805b00b42c880910b0e1284143803b0b1a180c0f583a905c2034c306808905a500b64b382af0026048200ac96d026207b4201804900420c3c0dc8111002a0c3c024896703ee100c1da883d0d9a094428c811503060d5c0098046802b25940a6826300f20adc35c81070c5200541f482b505120d0c08a802d00620ee2023c8d9077d01062f28bc1179500c60aa81b305f5008e4b6806308122dd40b3896b0082011c4b280551782025c038896912ce0a5466d82eb1aaa359c6d98c0119de01ec0428d171b1200c458080cd0b5a0f3c011800104d900c64b6826300621bdc1068448810b026c023407b85e2011a031c96d12d2018c020804705e230045ba816712ca01545e0809706420f3c2f98071052a336c4b382eb1aaa359c6d98cef00f6345c6c480230002161422e80290126056a03dc96b041e1bda023c17f00c6011c4b488670dfa084c37e886712ce17cc196878f010a1a0c0754075928a09fa023c04119b630046448b7502ce0c5c4b5896512da01ec5e08097069e096402a8075160203342d683cf06720a4c2048db3008e345c6c4829900b600041364079873e) (ReplayFast.packedGroup 6 0x259c1f1830b12c21a0c2cc8709108a13cc42f805107fe01b41154059810200fc4b689bd04c60f8c185866906620146007896112c61a0c00880810b3213cc03682c6807f1bf44b1869912c21a0c040859912ce00fc2dc8052807f25840088963001e02c40b9803e801f259c040896d00220d7c6448aeb062a25844b18003009e0c8c03780590302069415f8339193a1b4c1cd86830b32044c0008c91001e03a40ce807312ca336c671813d03ba022c040859912c2258c02c807312ca25b404080510b3225840088963000601646448c9d06be2bac18a804f057e0c8c0378181034a0ce4369839b0d06044c000800f00c204ac279872d1042051424a849f0c7a057a045cd17023901ce493811a80c309c43698c91033a03a42aa85991ad235540e684270aaa362403085f51b02046c37a8cdb19c604f2028c96112c625b4040805912ce01444b282630b321a6426b832f0ae901664b6896112c61a0c040805900e6165c279808b137a1c44396894512ce004437e896309e621144b080ed0d0602042cc83af027204c4131813b0295022e4b180730b2e01644b68967002225844b186fd09e61a6405e81e910b2082c2c28845120e03b434183af00ea04e4098804504c6049447a86d70c2a186c0f7807f047101ce4b3805912c2258c341801101021664279838d0276052202cc96112c603b402c812112cd0166008835f193a2bac18a896112c6000c027832300de3224040896d00b2300412c8413178216b43db86d30736098c6b486830b32259c6aa808b12d225b4040805904c6100c049896712c2258c040896d00b21a0c2cc8073084216ac4b584ad0c160112049c95f0cfe1df40fa809512d5022e68b884509e61bf41ff808b0002362404985f500da16da04ac18d095a02740834059852a00444b18d6915d60c544b08003009e0c8c0378b8706be32740408c8917ae02dc1b581a50f6e104c36989671aaa0e6c600805919de0a54008835f193a3224575831512c2258c001804f064601bc05b81a508261edc369839b082e25a46aa896704c635a404a808112c2258c34180110b3201cc21085ab008a1674066409592be2c0c18386b91802004464e8c8915d625844b18003009e1b4c5eb8683010216645e0809517960f5c2f28c91001e06740e684271802258c4b0800306d633bc00880e302063624377806106b6036a02ccd1701c62dd40008d8901ba2f0402c403f908a217c01f83ff02d9025625285d280b3322464e86d3001e32440ce856900b233bc1af80930dea0ab404a8767027e33da03bc0770762031a03bc349068e0fd2024c5510bfd011637e803e806716e415440118022259c3668961124e12ac4b1868309e6213c05282a900a216e42d38387094e1b443cb401192d602044b680110066258410c844f12d2259c173804392c60aa41b084928067258c27989610d0602042cc838d128e2514422817305521a641b085b90b52169c24985a105b2259c17981310d8625a41d98697006202c41748567024a215c3b681b7008500466008c8915d60c544b089630006013c191806f04b225b44b28263052a33bc6c4868319b6020442284f302860f3c19c8293082e259c6aa80330e12085c10d82150262345c3d481d500b60aa405881470b7216dc2b4809b013235a4083801105c60c2c393403392da25844b18003010213cc2278d6712d2259414a8cef19b630046448aeb062a013c191806f04b2098c0a183cf06720a4c20b80331b12259c6aa82eb025608bc000805b021e026c67b8d1719c625844b180030d0602042cc84f3071a2084227896912ce04ac1878c01055216a4024802b0a06066404f804503f203cc2a54049991202044b384f312c2113c4b4812b045e000464881cb06d61bbc5c38aeb16ea03745eb80490b5216e40db869912c21a0c279896702560414040859904de11fc096404996062f0403b4033810225b42cc896112c6000c341895f09ce0b2c0008c8919b630045758315009e0c8c0248235079e016c4b2806f04b20ce4149811f084235540a381cd192221142e682951b12053c227869704322f0468b8bd7006615a41b5815903c9053e4af84e712c2134403989670b6e322457583150006013c191806f04b2012411a83cf06720a4c6aa805b19de25a46b3809b1a2e20844b085a70b5209bc24986dd030d04b64b3847b08d21b44332812c806f00dc1c1414799de0a5428f4037806e1642069c69912be0994069406183be018209bc5b102810206040896c81cf15bc073832a82430bdc4b24105908a115c0908130810325844b18967026e051c4b48081108a1a0c50086fd0262098c323830b0209052e483820b03d20b4409286ab0e7607ba040c96507ba0eba036c06d01021c1a0a4c827102e07a2090c12105b1051e09a814d02f1043e6aa810f12cd050e5e085ac820b25a448385f30aea02c40928023020a1e4a09eccef052a156209bc961025d0276142809c8263115c26d84bd0d4904be4b18699059904b61e8829e8243127c12a411f852a106208cc58f12c9043e28f80a1021d045647a8656822717742b6859f08d5043e0e68098821b0c043df4109812e01ba019caeb0065040e5c38aeb16ea037403b409992d2359c04c40e192be0914132802880ef1d9c2c980768067257c580853f0065035616d896a81a706d409140c58592))) (q (q (ReplayFast.packedGroup 6 0x5dc60085ad00c213740ea83cf06be327416281470ad2021c03181bd00ae024c37a80850176359a006c96700fa0514249890704c601d437e8409108a136424f82e902be08e405f821d057a0154011846d024a17d416a400792c600b45c3804312ca03145e0806502ee01dc32f89471402036468b859f00f20a54131806719b6259c03a86fd06be32745ba816700fa33bc05b8c0112d235a40a685f5000200f400d880d100a00e4644825908261374003804700b60f3c0a182ed0f660064006400792ca0a546778cdb193a0d7c5c38bc100ca322412c841309ba35a44b4817712ce01f4581805f0b5a0ffc1e7805b1af235ec035806d11e20324003824302f9006e021896912c601dc2cf8965029a000413182071782036400d81c91089006e4b28969056e35a44b1802d170e05dc68b829504c6019c66d8d5512ce1bf403e840919de3004581805f0b5a0f3c03082c5009a051c0ea85690dea10ac422806305d206f418980570afa006c2f4404788ea01ac00a806d0a72001c05c8243092603ec3a7403d8762011a00dc03d0036024a062c6b712c613ca03bc9630be602dc02989630d05012603b8cf70ad21bd42158063037a015c0498049012902ee01c80bb00f5010e0218966818725943bd87210cd2175c1608273002e0f32021c34b12c6036437e885f008616a42d385a105d22112021c263081202dc4b1868304ce014a01fc04305820a0c1d34039807209ac01f40c192ce02f609586c08143073405040bb8b461d8a05bc69912c502d603e82b0815f0ecc3a082190cd10226366877b0dfa217c1a986bf048603bc3ec8017120223d40a087a3032d00e63a0818d00720e84177803f0402074c22c875d01bd016e02d85570a3e1d8c2b48cf7011102ae4b184f310820aa418d8692811317fc04440a1884e0284057403f92d61d0401f8211088d026e48385850d3217cc07f809b0013251c004408983ba1c3404480aa815f1bd4055c063015502b6388824b04920a9a055c09300ae06f2054c96d00fa1024312828d0631029e23a86a88147257c34f80d0800b257c23a8867000a0be437e80a70b3a028a053c95f08ea219c30086428147144c3e5409f8dfa24043ac8644813b1504057409b8182138a04bc9070dfa01d42c285f30d32104430d833b0e16135c36b86410c7604940f482df11a20452047c95f10ce03c2046c96b0da20e64250809081170334581407b99de0a5439540778e6202ec03d404f8006217c00886e10146023424f86f28007000c4b6404d993a0bf4045400392c201340018962809b2584071800f12d601341048961074219d4154404d80222584026896309e617cc02784110676026c4b3404f92ce00444b180a512c2027c57583151782025c02785ad02120dac0268bd709c20fcc0ca808f193a2e1c5ba80dd0256300415486b505fa02744b58d550b5216ac00882eb052a098c00783a119de0e3c1f182db07da098468b8cdb03aa0b140a38569010e018c0de805701261bd40428d670bfe01dc67b8185014d026e34c86830022241c2c2812b0c361b7436b812309c6127c23680ab0135029e0d38050813f258c0538966809b25ac4b0800f074210240268963055209b40c6818f04021242026c40912c225944208963009a09dc13a8787013d01de4b58011075601da053c9610be6259400886f1124e016408587850245029634c890701c1027e4b5848f0956003c07281bf0422054c22381fa809b003c388840912d60e840bd826707e206340c783a704020e444b38011108213cc4b083810d0612ac052824f0dae0fbc067811b120e1bc402682390d1e0984311404d851a0132032c17700c9009e01383328137026c2e8409d99de0a54045400990c20022046c08d0e9202a4056409b814e1482012c85f0049022e1af808a810717dc0754051993a0312008c96b0022003c4b1871305522582026c965024a1b2c02840118022257c433804d12d225b44b5800f12c61a6c4b085f30d06014c2dc81bf066211d434987090132191424c896706160404041409984c6041a026c01112be25ac4b286a704ca2104007896312c217cc154831f0d261e0c026404987ae01242a6402780be0d3401340959b061332049cd810999018e6c4806280e30a4c038408b8736105a041c0c312bd0206073896080e701cc4b0406f832a023a030c083011d010e14882c0803f168400f40118022038c4b0401192c601bc4b68969001e06b44b085f30d322bac18a804f064601844b58d891ad2300409782a9128a251c06a85a90b4e16ac3498d17037e1c24108820d06622f042d68083079e023c008885f00861b6c102825d014616ec0f0821f01fd0046677840304c60a540a683e312ce355400080b10022098466d82c5013635e41eb834105760fd2037c00f12d625a41da8961037e16e4154401f90be1bcc415400d9736007c2d8800c80db100c194810d06d900362018223001a089c18786270e8d01864b189610be61a6403084f3099501864b0868312ca01844b6800f12d60e842d586750b52169c0df8157045a0b02030c4f30fd101664b289270f0615da028c96510820f2c08c8612807f25ac1d0848f0711004664e80b4801f25b40408961001e00fc008859912ce0d2c13185f50ae900464b0800f00220d2c4b3401180b2020401f896d137a00444b18263001e) (ReplayFast.packedGroup 5 0x1f343e783c4801325ac4b1802d000e004c3d0895f0d3217cc2c280ff04ae003410b8229001216a406040098c7616144b1800901c61a642f980530d0a030a009c9690d2e003600382a912c60d8442f86fd0d3217cc24986db04ba0cb407f85bd0b760812003c96b12c617cc4b18967001a004c00a8017000e04ac22182d9124e1b3441e801904f609dc13a83cd0a62123c17186d1011a0e84301401988120fc410c80ad0cd1001e4b18967000e257c0068013002e04ac34f84ff0996098c204826d07c606340c78219052219a41a1812704c1005e4b48483022e113c10d821903e1005600989670d9a258c03a802d000e257c34f84ff0996003400e88630ef60e5c227896903160b9c05e849308de014c0ff867d002e0f3401f86688027258c4b2801304c61024006826d043202b4334401392c600b4003800d12ca259c4b1895f0d3e13fc37e870f098202bc4b48907017a1b842d486e2801b258c2f98963005a001c4af869f09fe132c0098409001a259c4938d550e1e01fc047871510ce1bf41af8c9d170e2c04013805f180200541f88cef031a063c0008bc10b5a01841e7801912c60e9c4b388670dfa0a3415581f904ba082c039401999b2110c162807100321a3410086551a2e32243c181d50aae124c3b180a702de012200cc95f0d3e13fc047847510ce1bf43348331014616bc11985ab092603f43058580802b258c27f84ef128e1dec37e803b124e1b3403a809f0d3e132c00a826d007e12b43344015879a02241a987db0cfa03e404e856f065500360068963000e257c009840904cd00364b28963005a001c4af869f09fe132c4b3801b0026102466d80751aaa023c23a871510ce1bf4580805f001a251c2fa826d002a063c00080191a2e1a343348331014616bc32f80808037257c4b18013081201d434f84ff011e1c5438788670dfa027c26087bd0faa1f4c217825d0be617d43ab821d0416006c2b7832b0cfa03d43d18358803711d437e896309fe032c2a381bb003e081402084f6800f258c2f980070086258c03b80210b4e16a44b3801b107a055c0118443099e124c0b280290dba061a014c30f12d2120c08b80b480372594021840900fa001c187801b0bf1008e01582630151006e3c8823f0cd100360cd8962800f258c00380770b4e16a44b387c712c6010c03b85a70b52055c06b826309da0a341d3400792c6259c03a86fd00ee259406c80c51402251c32f8007120e003400d80290166191200dc0c512c600b4021807712ca336c06c8a01128e197c003800d101a259c1758d1700ce355437e859f08122c0c02f8019000209b200cc29519de258c0168b871782)) (q (ReplayFast.packedGroup 4 0x186c19d86d70e7e1cf436e84e30ba2048c2f680b90a4a20ec419400992c6001413185f307c60c2c15480330aea02c438986d100890016000812f12c600b40038907012e1bf40958947128a280413185f307c60c2c34182a90aea02c410581e9101a21640a2812309b2020c03f863b0a4a015413e88f5026d000600489690806098c03c8001090602440fb804b089e04d401b811112c6257c27f800904c61a64387871500fe162c14e85f9006a03dc186824d04760172000c963005a0aa42d385a90b5600244b48d6904c60a54677800701c62dd45c3836b17ae002c34c85f3180204bc500865f026a02640008bc112ce355418581770aca0c841e7806f009a001418585650dfa20f4366837504c2082c01881bf0e51001666d82c5028e004c68b80d5000a32744b1802d000e038c09789690012098c09a800118022e1c2018bc102ee0c841e782fd052a0dac5eb800b00de33bc02682a90cbe17cc4b38099061615946aa86fd06be35a440b830703b61ae464485570266051c00680a119ee1d8c66d8375051a082c313825c80270d7c64e81d50ad21bd42158063037a015c0498095055a153403d876300a2155c3778c890ece06fc3e28331011500361eb80b0801325ac4b18007001a0aa400485a90b4e168409786fd140217cc4228833036e) (q (ReplayFast.packedGroup 3 0x13cc4b1400592da001400889070006258c341800b12ce001400389630d060044483812b009e000c01285a1001e25ac370800d025201a424f82c30bfa11a4004869d04da063410080e504d618dc2b782c6801b00144b180110006009405e400b84ae1fa409785a7128a013c2cd809a801316ec2e28052800f0014008860f00050016007896b0742082433a82a8800325ac4b380010886258c1548059092500064b38963005a001c000812f140225144a3800512be0abc052869901a600bc433837710f21b0c2d586d1077d0016002822912c60004016812b025e251c4a28a01000e161434c85f30dfa241c004841103fa) (ReplayFast.packedGroup 0 0x12da25840008003000a25943bd885f12d602ac0074005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080002000000004000014008000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080002000000004000014008000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080002000000004000014008000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 87, 98, 100, 122, 157, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080002000000004000014008000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
