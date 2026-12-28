import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xbe1642b817) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234467891)) (.fork (leaf 0x10c169) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc21742a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1b21e42c857) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3d479873)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1141a1) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d232462889)) (.fork (leaf 0xe619431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc2d7e23c)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x10f1ed)) (.fork (leaf 0x15226444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x10e1c5)) (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb9d6c236)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14224447889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1111a5) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ae15c29817) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023045c8a1)) (.fork (leaf 0x10815d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb5d64234)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10716f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c6588b)) (.fork (leaf 0xd219431825) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xb215c2a849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15623c45883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021842e859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5a034)) (.fork (leaf 0x17627c4e89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1141f5)) (.fork (leaf 0x16a2644a893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1be36c6989b)) (.fork (leaf 0x1e61d439833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d239c54869)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcdd94242)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b897)) (.fork (leaf 0xee1642b817) (leaf 0x123816))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043e871) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x118a2f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11a804)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11518d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629c51883) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c658c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1181c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613d) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xbcd722e2)) (leaf 0x1da2f45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1de39c678c7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcbd9031e)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee15c23817) (leaf 0x124818))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x109147) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb7d68236)) (leaf 0x3542e8570ac1562884502a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11018f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437851) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b452825) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1b432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc7d8830e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 2 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1101b9)) (.fork (leaf 0xc21642b849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea354698c5)) (.fork (leaf 0x1da1b43284d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232463889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x72064)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x202384688a1)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61dc39853) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de3ac738e3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43d83d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122814)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xee1642b847) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e234467891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2844f81f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1141bf)) (.fork (leaf 0xfa1742a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13e2644b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10f18d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15629451883) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e434839) (leaf 0x13c848))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1722dc5a899)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1922a444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x1da2b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1161a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xcad8e240)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ae17c2b847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x132834))) (.fork (.fork (leaf 0x101147) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10a16f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10714b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1a432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758723e)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f22e45a839)) (.fork (leaf 0xb215c2a819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x114a27)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1d3)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1021842e821) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x13e2744d81b) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc39857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x109151) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742d855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61dc39853) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x10d1a7) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1101e9)) (.fork (leaf 0x10a17b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xced96242)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2dc53837)) (.fork (leaf 0xee17c2b853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x10e1d1)) (.fork (leaf 0xf61bc3584b) (leaf 0x106605262))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ea1b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb4d62234)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x19e2444788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c62ac51883) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1a432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11f80e)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19623445883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021842f85d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5602c)) (.fork (leaf 0x13e2744d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61d439863) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c678cb)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0x130830))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a473869)) (.fork (leaf 0x102a03) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ae15c23817) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x15224444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1422644b889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x11518f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434831) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x10e1a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2844e88d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x120810)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5589b)) (.fork (leaf 0xf21642b849) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1da1b42682d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0xd619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62744d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11e80c)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1742d81d) (leaf 0x129822))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xb0d5a2b2)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x107169) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd0d9a244)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2c857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3686b) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1101bf)) (.fork (leaf 0xc21742681d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x112a23)) (.fork (leaf 0x16a2744a815) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb255d2b8)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10e18d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35462895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14e29451883) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b234464889)) (.fork (leaf 0xe619431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1161ed)) (.fork (leaf 0x19226444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc214426849) (leaf 0xba56d236)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf616c2581b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224447889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0xee1d439833) (leaf 0x114621440))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1131a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be33c6388f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xca58d240)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0xee17c2b847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202304588a1)) (.fork (leaf 0xc217c2d857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb6565234)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61742d81b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x108a0f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d633c6584b)) (.fork (leaf 0xca18c22825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc6d8623e)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c6786f)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842e851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5b036)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0x102151) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba16c2a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x10817b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xce595242)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53897)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x20220438861) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61bc35863) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x138840))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb4561234)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1aa3144a855)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x101163) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1d239c718c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc4d82302)) (leaf 0x16e2d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10b13d) (leaf 0x4f01e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbd5732e4)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16626c49883) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1be3746d85b)) (.fork (leaf 0xea1cc31833) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x10117b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x121812)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(filled h 14 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x124898))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x13224444809) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61ac2582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b826))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x110197) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb8569236)) (leaf 0x10d1ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11318f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xea19422825) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc8589310)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1141b9)) (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2744688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e821) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac32863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x79072)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc157b2f4)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc738e3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c2344678c9)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021f42e83d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2e45b837)) (.fork (leaf 0xb215c23817) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc35863) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1161bf)) (.fork (leaf 0xba1542681d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2644b893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb355f2bc)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21642a849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11218d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea35462895)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c629451883) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11e23445883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x10213d) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbc5712e0)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b616c2581b) (leaf 0x128820))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b23544c859)) (.fork (leaf 0xf61d439833) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1171a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a473869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcb58f240)) (leaf 0x17a2e45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x105147) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e27c4b817) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf617c2d84b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x10d18f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c437869) (leaf 0x13583a))) (.fork (.fork (leaf 0x10914b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc758730c)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1b21642b855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023c4778d1)) (.fork (leaf 0x13a2444688b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc32863)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x6a054)) (.fork (leaf 0x1762744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba16c2a81d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10c17b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcf597242)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1ae15c29847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1101d1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023045f8a1)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4b893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb5563234)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10616f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219431845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11f88e)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642b855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13623c45883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842f851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x13e2744d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1111f5)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc29833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x10317b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcd593242)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x10e1ed)) (.fork (leaf 0x19224444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b635469853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722644b889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb956b236)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x10f1a5) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120890)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b21642b849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1a1) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xd619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11e88c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742a84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x10a169) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4781f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa6458815313b506460c88f48854706447a34297852e2ada14dc6ad0cd90a662d185908313154c0c4429787ea2c8c1fb4295955e151c14241919e8606447a241fd83fa2aba149c6b3135625fa148c115028205c2147c8b113a90a362c88aba85170cdc198816684ff0d0413f424b956605ec125428982f21d543c4874e850f10d4218816e850b07dc557428391e22da447a428187b20f6c0b3427f8676059a048c0910fe909f609a813702dd09ee55985b90162090213cc5b90b1909de489891702d909d62c6827387aa0f4c0b34157956e25340ab894e84e3169c3fa426f878a0f040b3426d87920f1c0b341d39222074a135c49d095209a6488898084cf0e641cf816e84cb3d947ba41c7838e3692131c1c71b4509860e38da084bf071c6cf425d838e36720cbc197196909660cb8cb284a3065c658423f832e32ba11ac1971959066e0cd8ca68467066c65242318336328a115c19b194108a60cd8c9e833f067c6444227833e321a112c19f1909088e0cf8c828443067c640421f801631e210ec1bb1845086e0dd8c20843306ec60f421783763072108c1a3180106be0d78bf083e306bc5f741b183622f8a0e0c1b117c106765e981c1033a2f120f7c1c1178107b6552875a83d72aa432a41e9954a19020f3caa706250266551809880bf2a9c02f41e5860e2ae20f1c97d16da26020eacaab0166128409341d3934625ea0e7c3cf02cd07360ba8679123a19b20e5c12b155507266db88b71b71071e6cc80011b3507166458759191906f60f98aae83032a9c0bf8180836b2aac0938023025900ae1b4802b06e106b65fc8bfb03571a0c55840b78d2e02dc559419f98fa05e463f419b993632740bfcaaf02fe1dc4559419999162c0c64641979952062c65541958d822ad2091cc6918ce2bf461e40f398a2048c629400b8016318c6288c53024a002c0dc81bb18c603cc6098c23186a002c0dd81a318c603cc6328c49189630f46188c21038a3042092cc2715f230a2079cc5318a230245768c0a8017071c07981bb184a06e460b81b5180e06bc5fb8125032e06640cd819f032a002c7b98f71170d002e0058b94832b06545d1419f83562eb20cdc19f177506660cd8bca832f065c5ed4125835a2fa2079c1bb0372068c0d781b1187230ec6138c291846304c60a8c091816300c5f88be3024a06740cc8bc3178a2efc5d980f3176104965e98bcd179e04940de41c7837606e40d18c4d189e30f40e18c35184630540e2cc0117f22b9c5fd41c3987a309c57a8c28838307045d78173176107060cc8bb2837b1c1c55541bb9832060c60d41b9834606d460241a3837206ec0d1819d03322f545eb8bcf17862f145df8bb301e22ec20ddc1b117c906e60d78bf2836b06d40d881ad17cd06d60d78bf483632f740018bde835f2fac0ba8bec835b065c0d18bd8832f066c0cb8bc88337067c0cd8bb8833f06ac0cf8baa835706ac0d68f711ede2e120d6c00b172506ae0ca8ba08347065c0ce8bc6832f066c0cb8bb68337067c0cd8ba8833f067c0d18f6f1eda2e0a0d1c00b1721067e0ca8b9e833b065c0cc8bb4832f066c0cb8ba68337066c0ce8f6d1ed62e020cec00b171d066e0ca8b9c8333065c5d2819903363da47b38b7c8337002c5c54199832a2e620cbc19703323dac7b48b7e8333002c5c64197973606565538b9680172a8c5c4400980122d04005419380122cfc005419180122cf4005418f80122cec005418d80122ccc005400780122c740054005800a2b5c003418b800a2b540034183800a2b4c0034003800a2b44003400180022b3c001417980022b34001417580022b2c001417380022b24001417195522a94561416f954e2a8c560416d954a2aa455f416795462a9c55e41639532002a0afca9100150576545800a82b72a1400541599472002a0abc8bf000d055645d800682a722540014151911e002a0a7c88b001505363c18006828f1dfc00341418efa001a09fc779000d04e63bb800682331d3400141178e86000a08ac6a5000d04463518006821f1a74003410d8cd2001a085c667000d04263328006820f198c00341058cc2001a081c65f000d03f6318800281f718ac00140f38c52000a078c627000503be0038625000903b6003861d000903a600186190001039600186150001038e001861300010386001861100010376001860f00010366004860d0015034e2ff8008819b17e400440cb8b8e0022064c5590011031e2ab8008818b0cb400240c386560012060c329000902fe1928004817b0c8c00240bb8642001205cc31f0009028618e8004813b0c6c002409785d6000204ac2e7000102361718000810f0b7c000408585ba0002041c2d3001102060ce800480ff065c002407d8322001203dc18d000901de0c5800480eb057c000407382aa0002038c151000101be065800480db0324002406b818e0012034c0c50009019e05f800480cb02f400240638176001202ec0b90009012e0428000808f020c000404580fe0002021c07d000100fe03d8000805f01d4002402b80e20012014c06d0009009e0358004804b01a4002402380ce0012010c02b0001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6b65df81ac84cb2ef40d6421d84ca087418b8f5a843b08747b1426584ca0c6c18b8f58863708747b0418f831e3c6c18d8f10831f063c7924307860e3c6418d8f0e860f063c791426384c60c747504263831a3aba130c261063a3a7a130c18d1d59097e12f831d1d35097e0c68ea884a3094412f81c91b85097e0028dd084a30c7c6ef423f847e09440e48dc084a300146e7423f863e3772118c231047e07246df423f800a3732118c31f1bb508ae1158231039236f2118c0051b9508ae18f8dd8838f071c115832b1b1108ae0038d968447098c111832b1b0d088e0038d94842f098410b832b1b09085e0038d9283e3097c0f8832b1b0507c60038d9083df07bc12880d7192608c20f7c313197d07060e0823f0456088c64841c1862632f20d6c217060e06b40f881c103de0c821ffc9b3094a2aaa193c029026e00bc0a4836b13221ba213acabb0b7209d20b0c179036e05f40b042e59cb63974172832687f7000446488b111310fe6402880113a90c160008304811305d406780ad01110aee55d85a305750a6614c8aba85d705cc175429b82ea0a6a1ebc1a3110109e655d83d704f10fde36987cf03990fd62158aeb08490fce3738b490dd90fc64be8b5513090fbe55887fd16961fea05bc0b7025d0fb62ca8aba87d7163455d43e98b2e2aea1f3c7f915610f963fb8ab087c71ff455843e187e22ada1efc0011131064e0c985fc87bb214455a43d3909a2ad21e8c951156d0bbe00082ee879f02d455486988797253c55b43c589be2ae21e0c17902c10ef61f78ab6876b0fcc55b43ad87ea2ada1d4c3f9156d0e9e1fb8ab6874705d4044439582e600b21c9c4e715710e3e26e8ab8871b138c55c41f583ea2aba0f0c1e11559076e0ed8aac80f3000c03c41d783ae2ab20eec1dd1559077e0ef8aac871705e43a74245848a2aca123c2471565090e1218ab284930924559400980122a7a1c3c85315690d963fa8ab0825304a45554127824e2aaa112c58f157508660ba866c8363213c55a413990962ad2092c0090c0d045e5568ab902d604e408b81ec81af089406b8c710246319c6348c730e56314c62b8c410362309c0ca8c2881af0d9410c8c5318a2049410c8c5106ca035c0d88c431856085c18381ad03e2070419081ef177a2b745df4125987a310409281b081af309c06b8c2883b30764556434d931e1afc0f14347868e0d340b3438381d6039c0b3438190ba1a04374437f955e05ec0ff81fc86fb2aac1638053024d0dee25f8166825b04b4555432186422f4210cc21918b50b8e1718f3886f30b8c79b4365843231720d6c1ad17f90c1e1838c0c86bf2acc05982c704810d76558867f06b72ac441287f886b33c4c5178f1486ab38241d08e0a86a335044148d42868b396c4af8e5c8687068c252871502510cbe0da816e865b0da405e836a865735fc0d18d7c8653353c6a88d411a8634d458c8d2c864f2584563432586e22b6c1b6432386060fc202dc05b0ca62aaa166cab7050e087e55b83b708e60fe20fdc1fb155d086e4ad8957158d084655c83030b46137a0e1c547034e147a0ddc7890f2205b20dcca8d0c85068e55a81a3059a2aba0d1c87b1555067e3c9879502d9066e55c84bb0a4e137a0ccc1730c6901d603a809702cd065e48e891902d904c655581cb15d604c2090c433085e2b12079c97f16e225ea005c1990646065c0cd81af1932067c10d82110016068c0dc81bb18f2319c63d8c27038603cc6148c690dae2fea079cc01182a03cc6148c2718d2319c6048c0b02421bc455540f3984630446108c37189203cc62f4211842230c410f81231889086e10f812304363124630800b18f50c8e1898cc28333335c66a8323198a06646634323835e32541198259044f0c4c66041af844e0c8c10c8c61035e086c625432398ee086462d8c5118a631d46348aff18cd08660d78c47188a070c0d8c19d185906be0ce82111865067610c8323064a06bc0d8832103390c960d68bfe86470c1c607432186422aac5e68653179d0c865e6805b179d001e6c580071b1900166e280051b8d0c7e6e988d91ba90c7618e8aab1d2e129474a431d9d2a26cc74b431b95723c2429c8f0a85c72aec79a82e31e650c5e7aa81931ead08767ae80091ebd086e1088c37043a0c1c0dc8c128423086c18b81ad04210c5e1838c10862732dc55a8797197109061208ab286232abc101804d05090c1e60480b5181507de31d86e483e72abc0f9807b03ed060e0b8818302dd0c16187834705dd0bce171859685e3000419c82f905dd0bb63fd8ab085d71abc31d863485d31bd43744255875e0e940b7424f9566092412080ab02de09541278ac485cf02ac0b742e59cb6397415c8965156d073e1e581ce85c7169455c42e18b262aea05cc4210172109a16fc78f15690b76392817085b70dc40158ab909ce137c061807f02dd0b6646588d102d9016e02d8aae85af2ae429484bd09bd0b564a68ab685a72704504429987760a62168c99d13522b1a162cf3b0b7a3cf2161c863109907e658281f8858326fc4de816c857f33cc68442bd9356261a097c12f1555063e78e818f1e3d0aee25d85968573396c21b8e5c856f3b9c77489ef13e205c2158c131155504ae1dd8592816f2aac574812a816b02d405b8aaa855f38b4721418d9d46063475242a39e7e0a8a156c4bb0b1d)) (q (ReplayFast.packedGroup 6 0x13522a8caab026a02a4096454b894202cc21042dd8e460b722a1c3030a4e0da22a0c2fd06e114f6062816e855b2aec2d182ac89fb0d9c594836e88832adc1de8b2d07c10d664d586cd12f507160c58170835f071466d8aaf155a331c10381af19c633da113c359044d099627e844084bf099427e825e831b13f40c64411838a10420e4c4e1039108c62708230847f138411f441f89c2107a0f7c1c503dd08ae0e281ae81af071406b41ad835a13840e2822b1c95001e0e284e1035a001a002c1ad038a1384002432b838a06b419541f1835a071427081f11c4908860d681c504423572114c1c5035a08a2091c1c5035a048a016c1c5035a00b469b440f86b2103a0c7c359031d0c1e1ac8306863b0d6418e444784ca111a222c2650889098627e826084c713f474182628a77099475d453384ca3af2298c6b70d7605b2297cab7060611cc1db83e08a570ca468a8d1e8a4b20cc41881708a4307d458681fc830738240c18e0a8a2b28141e9450786720cfc0b3450598d21cac63341c1956e38cc15c81c08a030e6c1ce8ac489eb268c4c344f386b23b84277844d031e0c7420ac19106f20a8c27a400b838a10542808cd909fe13cc005450183de002a27fc2071989099675889c11d65071655c8c8b191a09940e28ab084cb05ac55641ad89fe06b431f826489ff2ab41328041035913f674384891d0913d67a9821c89e706bc06b44af83fe12ba14bc29705d205ba0aac15513b90a260b682c10ede0a22018c05500620e521d3c1ab0d020e9a085c72502161baa278c539157105061b2814107cd12262448999156d0436086810b0dc505560aa89d4814b029404544ef9dea3b5476e43df91360f7a1d7c3af06cd0856676821519dd0f9666d8234838338ec7278e64833b2ac41f28b5707cd048e0ce8123038113b60498498852f2adc0498435052d081e676820719dd139e72d84431cb91396556816f093200dc0f044e39a2e347a1d1c821104e2b1a045c08b074513866d381e51b51137e02b84b084b3285c50c8ac6844f103c18e819106f2089c151825889bb20940b844d78a52070a26ac6910431134634088670dc9123e534848f156d0bb6086810b0dcd04461b2811105d9133e4838903158d1336391867b0dd1037e1f585b91565036e06d80df02cd132e296803d06d113261228b05048d056e0ad8ac683c32ab40ed8b0103c10ba655b830108620ea214dc67705d20a6a263c13916b60f72262c49b01aa11aa25fc78b0f0e05b225cc36b16420dba107c85b0f1a2152104c209041e0a1a25bc1a307b912d655b8ab906060f141c9807f059907e655781f905090dee25e837a89670bdc17744b18062037c0d28394895f05a40ef44ad957616e41f584ab845e08b40b344a9806a1242252c2fb05dd128e0ff8203050d0a8615083dc87830be40b38165098608b40ecc17d0781075e0eb8b0703b112660ff820302dd1246181853706d1123e2d68ab8891b2ab401d820303b9122e01981bf0729120e3628218890326442448ab688eb39a473582b91c9e38c471d440d9d8a3b6212fceb71d16097a205ce611ce9102671b8e50880f38dc72544059c1e3892002c0051bf1100e6f28df884bb37946ff41c984ba0722200cd471ab90cae0168d308643346c698431f9a3634da189cccb19c908d66658cde845708ac2068e38845707c42058e2683e3001c1958e10800f001418f8dfa800b00140f8822b000e36ba002c0051bcd07c611a81f1081235d211ac221080e357a110c221080a3522110c02d080634ca016c02d08023472016c02d0642342a016c02d062633d2016c02d046a3382016c22904423332006c00f001a05cc02a828b0059060e1d788ff12120e940c14471946a196a236ca8314dd1186541876088ab2a3c4414413951e1a6a1d9ca8f0cb10b3e546873e85570b3c155431989560c621abc4ab06ad0c6e2a98550862f154c27e41878b7e061a0c2c5f103090b8e2f683b2854f17b4153409b8bda026a0cec19d082507060ce8c5703820c6c6374229833a08a418b8c58831f063c171440f881e0b8a226cee51df1112e7728ef688933b8c77b44479d7e3b4a222cebf1da111067408262887b395c737443b9cae39b221cce2d1c8910de7028e1a885b381c70d44299c0e387220fc2511be1071e6b481c6883b35ac0e3441b9a7e354a20ccd3d1aa5105e69f8d548017002c6804415801633fa209cc5704510676209819d185d104e6158c42843b3d3410e42599e960872119cf4d1ea1089e7a58f5081af035c67441ef81ae339a005c0d7001633aa0d7c1ef199d035e209822704b208cc06b81af192d104e0f78cd2882307bc668421d9e9e08720c8cf4103210b8e79782e286f33cac1bc418f9e0e063a207cf05031d0c1e7818306863b3c0418342639d26098a130ce9104c10636747818d063a3a720c6c18d1d551036711840b9c1a0cae6fb831f800a378a128cdb504a108fe6d9823e846336c411841c99b5a08aa002c007063e00146d581c91b7500160028dc8863f0c7c6eb41c79af6071a111cd790445085e6bb821684bb35cc0f84007881209740038d7106563602003c0071b1d10266ad84079a8a101669784039a321006683832199e20c4e66e823584423322114cc6d0381088618d8313046a08a46478c6b04410c4e1898cba8637315418bcc2b187d) (ReplayFast.packedGroup 6 0x144c2878a2d155e26f445883df03e22ac442e8681079a037c1488ab3072a0fe420a461f820a23ca1cac3e707de123c30f429195622aec1e680df0d0221742dc84ad07d200d42478369072a0d941f3848915561ac41484673806a0e52338c16b06c905360a681f1069913d64c786bf09e9105635f8854829b21744c786bf052104fe09f814d13b507c623d84ca800f19741df8639000e101433181f0831f0b140c784148cdf26ac336c8cd12fd19ae59383668cd30314040816e841f21d43e1820e8ccf01b401785ac893f127c09246658a6e0d9a331c40b1be90b161628f3b15023cf2162c2c515650ca669d83288417068c1ee42098412082c090425b9052096c55942918fd60e043728109052119860d48aae8cbf0d9414883e683b305940ec465d9a06183c682452b956634b469c852a8cb72aec2d183c30449196655d83cd0b7218ce55d863307d519560a481288b2700ec1cf85928ca72324467816c8c9f2aec25d864d957616e414c4599890e16620cdcab90606066a200c4010391192e55c83030c9518fe31f80411559192e2d183928c930104372464386060dc2320c16903b918be35f862e8c7b16e41af4229845218e66138c290329183e3078ab4825716e409543f1832e0fc231bc53b1c0118d62d184bb055a2c541f44633966e0b82318c7cd0f9e05b2114c22902461414629462f90c606c21c5c793071511be014802f06d90bae23782ea838b10fc4b181c486ef0c0c248837706cd18b60b583e28c57382412a8e0a88f3085c6a58d60886f382425e8e0a870b1084596842286b7016c1c288ec82830d6c0a0422782ca0f12111c3e100d20ea210bc615042d071e30a81631a76071c6a7841f1aca10dc11182af0a7610ec70082651c2e11247158479044d072630a81c88c531854111441d8c2a107222fc615038d001e30a8006800b185400241f18c2a07c222dc45b08be10822e0c6b30b8107160e2816e8c4f0c2c1774625945a284a1bdc37b0a4e147a311c07b00ee077a1cac0eb00a60e52276c3a9075a0bf4276404b84e60a32023c04700960902271cd4f06520d4427145398a7227041e246219c122424705440d9de23b0420646139dce3ba44f886128c3f0f140b5c16b1561187655c819b0a4e01fe03f83928c3723340e946198a722ae230bc0b30936108230acd6f055235b206bc0d719b6338a1dfce211c3e0efc48f8ab68c273b9c0018ee8839b1ae40e646118d622aaa0d9c52705f20da2018c1b30061183e3e98ab08b2b19dc10c453394262d7450444e188e60c0c01544799c7e3bcc7298edf1cd218142c74447832e1652222c3bb0baa165455b400994fa00220a0c14102e1106e54089d4868b399473383451c8e101a20bc041033106ee07181ba85d711e456242139dde0c1a105c20b04260a1a0ddc1bb05d5058e20d84171a82350c69c8d2d163234aa0adc16302b50cbe0ca83d2839f2aac0e7849b01720cba131c263088d08c61318444842f085c11841ef83de33ea06bc0d719f9111e299844684a314cc767418d831a398473d423f847e13841288df28c1b08fc6f7453b847e37b20c6c18d0a75098673f8260855321b4558415382a622c41548b5913bd16c61e685b0895f12bc556403181a200c206fcabb0fa61f0c06f44838f9e19e4241448b8682122a144c48f14d903a6074828889ab24a426a44bd91fe095448481c4800713e400143b9897a0ee417d83048a43148455744c7898e2ad204cc1ab01310c4e20883128c17263c35989808c132aac053812c8c0f235c46a816c8c0b39f4130460393820892300c0570729129625281668bff18fc1b445fd8982130c0b3428981ca03843e2828884d3263c13445fb955604b4570812e84cb099422245f99cca17c629d8e79031917b643185de8bcf050c3958aaa8993132455945c98b920d0a2f2cc6918ce050c2828aaa8bc721d455545df83622d941e945a7919a169a205ce091656382a12fc40b04bd177655584a100b204ba2eac91f0ba9176e07985d587762ada2e9cab511aa235c2e8816d0fb20f4a2e8c8d5033d173e55a81b107a6068c5b282468b93016455743ed9576089459783ec8b8f1b5436982c08b8b2ad4438885907b9170e3c989bf141117064d585bf931e261a247c48f156116ee2d2816d11aa25ea2d9c6b90cea1f1c2ce45b187762adc48f834c8b5b03040b745a9956634ac1a88d351a95169e4c28b5112f51696492892902d9168646a892512f916764948693043116660198368865335441948d2b1a69165e31d81988b2b263c4be45259a8214946a1459386da2c7c1b543238902263c1918ab682d705ac3ac8aac8b23033c0688166800713dc0b789ef0005163e2998ecc8b1b151c0de458b963e0eb22c4c6d50da605b2180cab7060215ea2c3c12715e204a22b5cab50daa15aa2c2c8b707e916062138b25084915f646483588af72adc1d48ae5076915e655a84bf058515ae07180dd0ad62ad22bbc48112f915c605984268adf02cc555456d90ba1a04372456b90b612fc1e94569809a05ba001c00302e1159655c830305b5158e559824915d20912088c5590221158624385428abf1b34555455d87ba068c0fe455b955a05ac0ee455990b621840ed4557816604a22a8c1cb00c6049a0b5c16b157106d62a881b5017205ba2a9cdf51c2a378420144d58d8e))) (q (q (ReplayFast.packedGroup 6 0x16c02f41ed82d607b2206c40d03810886037866880f304dc101804d00f1072611081c8871b0e3455c45e381aa178c1ee45138a263ba2027c04f0292072a184c30905dd19ce15483d28297052c1df4041956a05340204249849213de19f84f68ccf08b41178506875f00ec1d74645834a06840b344f7834a19ca1edc4f71dcd029e55585e7014d0a064668a0884930f6c1404241848201941244281850217f40ec42eb85d60db2229c46708a518e62d183ec8b4f268c2d342219a2a0882305c98f0d6618e20efc1df15b207720d7c1af09e9144670a85108b3f1ac443a84428b2b12640ee45878da6181a2aac47b06e514d65578cdb040e001a23ecc690292319a072c0e50d250a7e4c4899d1309064e29a859f08fa0a7c0c94455807a14dc23d850706e5108e42e853107a5104e35f844287af123c2d1865e82ab1374402880102a90f3e2ca816c86eb2aec1e6863283ab075455543198b0e2aaa168c4231555096e01d866484af35046a181e784ae096a020c2d115662ab45168abb0b72199c1e68041007a11ec55c85370cca1a6c1ba80c9067e0ce408480d308ae15342aa831903ce02c428385fd155e07660d081d880830b445588681156a217455d8667079a2acc2dc8aad00822ae429b86bf131e19243548632821f0b1c093404185a2199c55a8ab1145a0102084cabb079a196403ac4ad045e01d2020c7950d0221745598aad0d7e263c30588cd0dd21b944c38041021226a40f486450826115408783f70582284c55c86190d52196430783dd02a20f5a087c10f079d199e1a68ab48b0f02cc16385868b8b13cc7608ec8853b080414e42d1956a2ab455c86a715760f3429b8ab10d0221743e18a2d131e1afc2e283d307ba2abc3ca887515561aa4356848f14ca299c46682d10d560fa41ca865d15021a9440089e70ccd1ab655887c310ba1afc1e9879507ba1a0451683e70d4a067c16088b107f11aae4668661138213e4509817502b2067c0a983fa8d531194228869b06d218fc37241eb80b607aa353c34d15691a9635b859510060f721c7ce091206382a1c6c38d166e0e3a0b8ce091c1618840b846a384c2163a350c0fb0dc9139e27386e48d3f22dc1c2400393e2000a15fccc7155a2abc66d8207057d154e288840b0aa51a766b2862888871f0c42e83dc838b110c0e2469b807a19f234cccf709e90dd61ba83688a830e642a046979c2614420eac2c703a90dd61ba83668aef19f42bb8368857f08d415f469580ca01bc2c046938d72111a348c17d06bd13de27b8ee88d1f0afc6904095870a02540f3c0b9084222dc0f3468d8a722832016caab18a214140164321857e0c82173c28705cd1a2e03e8244838b259c0e242e78856109c18682e6842f358410b4689861e1082343c30f05dd114e229836886df0dc456f836e81cf039c057812689f3130c2fe85070ce513de27b84f902dd186e2c4861a881b38f47278345081a399214ec29d03b51a1605485fa8917014c068848a8ccf0b044ee41d9845a07621d9c3b30c890c161828166801b00cc00644238166161a050caab07fe268c096827d0cce0284211468390b62ac233fca6714ca2b1a241c16d0d22120a202c403080919f623d836881f3161c55540f581f203d41b4410d821a1afc55a467795760f0c31a4671879a11ec262465d87260e3424786708a1722bc47f88ee84f32ad43c683d2821b0434556827910ce2ac213cc279156911161e6844484f3043455682790f1a2ac43e183d284f32ad4559810d155a142c287878d10c6192413c8ab9119a196430f46498c1e0f4a086c10d1571139e08486e88893263c37242138892163c109425b84b605ba21fc4e702de396c21f8e5c829b24440a642d185a2261a109cedf1d923bcc76e8213031d18e63038615934e261a305c8cd0b810f7e1ef86e8800b0014202451393ce27b4563410d821a2ad20b8c8ff02e1103615c8e308747209441183a311fa05c2182c27306090de676a8edd08190a8e1bc82a2877f166c2cf8ac4858b24444d3860a838f0efc16281c689e70b142794405877e101221cc3bf08710abe1df82ae835b0efc31c865d0c2a06b2002c6390cba0012195c6390cba0caa110c6390cba0882091c63902450afe32e82be805b197431c802c801719740058d111a510646162819085470b141514511877e38a2281c65d1a1d13d632e8d0c83e30efc715410d83e20432175c64906e107c629f8aae829b233427a410d9562043448f850b0a1e037c42e814c82af21741c0851307e5053648e86bf1232067c1e9410d8a16143c086814d15662aec1a683cd02ae14441a681f115621f0c340885d0a06263c35f88cd07021b944c385c10c7e0ffc1b4845307a62aac0cf8aaf0b2a151405a82eb029617ea0abcabb0b3616bc1f4414d9576142c2878ab110ba1a041a683cd0c6a037c112848f06ca0f9c2878abb069a0f342858225091e1444340898f02ae0532112cabb07d22c54112465f82ae197a324c4890c91137641184dc8c3f263c35f897c814f029c09442dd8d02217435882dd0dda0e04289c63f07bf12241b44291806a03ac006410d80022aec28585030a22144c2878a2d11960d3433b8a05155e151c45883df03e22ac442e8681079a0a4406f8ab3072a04fc4128171131e1afc086861f070119de1a688cb00022aec28585030a22) (ReplayFast.packedGroup 6 0x5a40ff81de83df07bc67680d70456331c6628b1119dd07a631f81e887cb0f94557409d8e560272305c9110c15012e0258aba8bc706542f14227844e2aba361c7c31569177e3618ab483870cd40e1454d945a153209cc139156916ae1e485aa819f010c07b80988117033c04543eb83460faa26fc5df15690d2e1a584de88bb1b1455a408788e612a200ec01f003a021a03ac07508ca196455c4075867e0ce403a441d883a2aaa03ac46508ba01d455d455f858e157c25b46ab80761aaa32fc4e70cbd075e0eb8aac85e716f417946d58a4e00aa1cbcab50f1a0e5a356c39715691aae1cf84b88d0b2ad425f839689af12ec26b46438c7e0daa320c6ab156918ee55a885d0c621b121f2c1f903f601441f2463580720d9a012c1fb004a06f2311c6cd135603ca30aca2d0b8e0a0209cc1b116c204e2036c06d1419172658381f48b57023c044458b8a4e190a2bbc9290b4d108651688cd0a65004600a801104e616e4210456187e61bb437381ab09120f8224ac3ff093625fa12dc39f04b5109645b88b5084904ee55b84850b560c0c1d4412d955604ec24a812c8a972ae4181861c85d70c941754523804e05ba1a3c623050d00c61a38030844f07fc113411d823a047c0ed422782f607ea051c19f0d85022e051808a826b089c55c412f955604d4097424f82f6093a16dc22305b5145e55a885710e20f720dbcaaf034e151c0db41b595562acc05982c706be06d2289c5c907b914462dc854a80db2de4505406985ee0a2c343405d80d20174213406380da018c21343f18c0e0fc2277cab70b160ed205ec411155e336c67180bc89a31a044c786e8889b268c46688b511d90a7614e8aac831f3bcc18e818e84331f3c10c43ed955604d434242158a263b9a087caab015a043a0efc1df1559021e6768cef155e085404343eb816a1c3c0934081810201f4121435f956605ec1af4307816602e2182c5170ac10b7e143857a837f109c1ff88ec836f080c02881f880d72ab414384a30c8100ce19a8abb089a00cc55887cd00d6113455887c31566183c55c85e10cb101ae4c786bf09a218ec31888d5088d00ce226803315621f0c3648ab2806706dc226860f157212ec0358547037e247c3668ab110b61f0c3e687cf15660fb4293878d064a147c303839b073e0e642eb85cb0aea15dc0d88033034609cc0be824e837f11343078ab9097601ac558885b0f861f3c1f58ab30d9a037c2f085cb07da149c3c683250daa06c41cd839f0732068c2dc824f02f6099c0558695048d06de0db81bf04e61134277806b1572149c1928399073e0b7c0db81bf089a183c25d86cd1562216c3e181b103460c1422682df15621f3c1838ab9089a2ac425d85e101bd0c1e42d86d4860b0c1c18244ef95621f0c3648ab287d71f0c55985d70b6e0faa26cc9110c29113643186bf0f1a0f4a1e2c07d00ee0e3203fc07f0789083e366820e87db148c1ce832487cb05ec0b740318062059a164c2c907c908363ab851080d701ac55d409d9556029c3564087841a05ba035c3350f1a151c0438aab00b2128455c809d1562216c361860f0f8618d45598b0502f616e40ea80b3025206542e7806b0d0205bc5908326810f1e3436680870bc22ac442d86c50f9a1f3c1bd4379942e2852183cab30b7202c413d85cf02f61a540b7425f880e17c412f8ec91dc213bc226818f06f20c1a1bdc9ab0ca603ca043c08709762ae2043cab106f6151c5588ab90dae183c06f83ed010e0f5426c86c70a3d1b5e366885b04f10dee55c86d7037e06dc1bd827301bd0dee55584a100b21e3442d838703460dec0578127032a09e21bdc1bf0a8e0dea36bc5471642147a235c0db08f611aa36ac9a70d9a1b1407987cd0c0d120e13b84828d8f06fc36346d390b60e1a05ec0bd0da313fc34c46c99556016416386c88d9f21c41c346cb8c0e261a24fc5b515890f962da849e872f216c31883d2838714b40e140bd86260f9427a404b8b72012a04ec09d017a0e5a364caab09420b421bdc2f906f61b1e0db81668d8b0f4c5a983868d87217435f83d28d83352c31446b98a6e2ae235ac9c114111ace09181d918a50ece1d981ea8d5f246448e819f05a5010655a8041123224740cf86bf15662ac43e1885d07a51ab60a4816e8d571ac431e44e58032005c00d84e48d53385c0f84041821a0102195cab106560d4420046a196e21a840cb468d8d1a282229cc0730a710e8e47d83a28ce30cf4338421d81ce059a0c8c19104391a9e42e8414825f02a409743eb8c1e0faa352c48f04491a4e1e686928aab00f42aa4617916e22d430b4693893615c215ec6cd05791a46010837c8b5318347004089845e02222b8c5b90ae108b655985b9045a1a42288c7c309ba0fba1b2c55b06c913b62d4821688bf048c11a44399c2e140a201c6970a22188420185250801107605985fa81cb2adc24384ec81bb0374072423f883a08fa20fc45f047d08ce22f841e8323064411941f183e210e2334c1f11c81140e0f88e3e83df07bc28140d781ae140a314cd670c5113d667c84f48b7b2a042de8ab2814326ac050441388262ad2221c4431569039e0738aaa8c7b110c55a46358c7a2aca2cfc635157504ae0958aba837703740dd42a585520a921a9c8d906a507662cf8ab48327130c0ec40d18b9a064a006c0d10019082e0ca820a80bf)) (q (ReplayFast.packedGroup 6 0x105e46b841688f30e6437042a987320bfc1b64137955604dc154436585b214ca114c22909ea336c11a41bd837a2aba10bcd15156211e410b83511a5a0c820efc55906c9012e5168a090a661984557849903be136c269804a87cb0f9455744dd8d3213fc091425184a217121f2c43508620f92225caab058e155a0fbc53110c607da207c0d70a550e8e2f080f2863b0e8c26e42a38c9601fc29e419187b6112c207819105460c747798ed51dbd048e09184f519b6117a306c31301ae058c26586ea8b1b0c4c06b81630a561baa281ce190a05152670c866883e338640f8453b9c2e19a2185c60d0615138e3068e02882314ec18543639a9a18a210bcd4d042d07be0f78d24801707bc00540d781ae3492189c0d7001508a6114831286c308a4208412382460c4a0d0c1a1155d01a61b083628027004c03444418b721b0a1efc33507bd0bee17d8ab480a3014455843d5851611021a7c58d155d0a5614a8aae83670d3c0d9401f803e2ad2164c54905910a3655d85b9045e0f54146441f82ea0b02119cde1046510662f08670817b355c66d81ef156634ac20c86b3083e02f427142bf99b607bc0d786df1aae107c34e86e9057e1b8a375c69d083d138e271869c8dd3349429542338466336c0f742338016345469181630466355a0ddc8d103751b9e09184108dc734946908328837719440dd44cb956634ac1a884ca8dc30bfc19246df801634940b144e39a4a34e427146dd956a190643a8640883334ac559800b0832058c1a88d171a4508761608a0883432aac24d8311009a06840d2821c80c72aac05480630251009e013816e8d8f2aac24e83aa86c7099c1b1807e8c5b0cd436383de894f06ac31642cb95722adc18183c305b5049616584a702490eae5558059021d0ad615a8ab682430eac0904301945a275215ac4310601048615a82cb02410d16204834483ab2aac02c81d48d172ae400c8169071a08843454627956602cc163835f085a09f4313816e8db7391c0e0411f9c662adc204811e82232ac42ad8110820f041c47645538aa61a5a05bcabb079a17841f44027804e00bc05b45d58baa2aea04cc22301320f8236ccab50f1a17b228fc33d0bc2147a14ac059052917b655a86bf0bd915b635f856c8d5f31a463385e50e6210da2e4c48908e619ba0dec5c903791a264bb86ae8cbf0bfc0b7418f8b1e063a312c8cd0c49189e026813285ab2adc08681e505a90b8635f8448851b0b8459c828c8b1b069c2c6444387fe26ac07c442d956602ac032824683f707ec55744298cbe2ab2187c5370f1a2ab2185c429085a198c70042df82ce09cc3444011894202cc1878010817f0c2c31380bf07e908d611482348227044c098411d8b9a1764562401f8d7e110a00dc57b156e2ab400d84a3023a1b5a00dc01f00360b7c55b46d7955a088c1f084990236076a2dfc9110b7d048655b81210af50bbe19d82ee8da70d042cc46c3879a185a164c5d9059106ce23d81b28d5b2ad443a83dc899734e46a744278c862604494860680cb0194037842685ef0bdc265417782ee07f2343c98f0d071a0437744ef81e6263c46b819713010b9e2c982e680bb2adc143816f00ba13ba0fdc17b03fe07ea32fc03b0406076a20ac8630829041e08388f6882b1e3420a465583560f8a092c5490249190e4bf8b7512f90c264d383090b75158631f8560859b010c1f04281945a0a0204bc3030599008604b802102cd12be5568537095e2ab231ccab7050e13ba2eecaaf050e0094026854504121482257c4af09460a1c01d81e08b5f2aac026865489cb18e455d44d5890e00f424843e584120f921efc5270a8e147a024c04907bd087e181821e898f2adc1db82e8861319d426a42f585ea0c22252c8cd0c450b0e55a878d0585096e181825a828f37f434b81471c150c7e68a8ab11a6a0c7c69682bf8d660afa1acc8d9067a0d620c7cedf0896063a24fcab50d9a131a220c5fd02ce09cc17c868688071a0417541fb955e07ec57181fc87432ad43c683050d9a235446b86ac860b1e3403642fb8f861b4a16bcab50c1e1a0c22e42a9809a04c2150c53f0a8a2b1214bcab905f60b5a105c3c3156d070e30c806d0a4e2ae20c1c03303862ab200ec01d0305066647688f903320e8432141478d2e100c47f8e08823f0ae473240f7834604e2057caab0b7202cc16380b90252018c0b74051956e1afc4c7885d0d02197c1c040498c7e1bb2018c14713b9008e55b802307762aea011c78d155e2ab433085290d8a2adc0118031090e0a5a01bc5af093d00c62d18aba80471e345578ab1156e2ab401b83050cc213941018abb0d860eec2d18031004604dc2208aaa80632adc55d85a307761e345568037060a2abc55886c30cc214a410181df02ca139415480490772014414a8441041600c45554049956e2aec2d183bb0f1a2ab401b8305155e2ac436186610a52080c0ef816509ca27fc50380af00b601240268aab0d9a26ac15088ed10ea22dc559864f044a08bc28e84a4815f1e345568aaf0cc2139408f878d155a2adc01b830515621b0c55b8abb0b460eec3c68aad0cc214a4557820303be059401b830509ca110455580f70262068c35f82a08063177405780308d87183c361864d156511063c68aad0cc21b3415081a310ea0a14559850f044903de55b80f70b220bec22046c5955a) (ReplayFast.packedGroup 6 0x5da05dcd150641028e2758ac480fb079c12140458896175c2e58aab077615c4219842f04120a140fe82a102f60514057400380062ab435f885d04f1008651685c28007233400186bf088a2aea001c003131e1afc02280210df61c441c088cd08f6263c35f897e80432174001868100b6068c022802105c203c435f898f018607ac32b81b903d20b0a022c003008a1c4438481cd119a028a022c8cd155602ec35f8003131e030c0d1805b092a011403e833f0672039c2338167026205e407c80f101fe07ac0cb8657130e06e447381e90f42283203ec00301ba187c48c819f0bbd0116001898f15561afc24a804510ba1a0404f81a300b6040c27b80e700fa0f4c234878d0aa2039455c407d95561afc4c780c30d02217426285df04f20b8407e807c8207000c06e861f1232067c2ef40a3931e1afc4c38919014503fe07887ab00f903e64c786bf10ba04f42b640e58a6e0cb41b482f902ce05942ca40bb8006263c35f80bb0df61c4416580f1119a263c35f8987032e1e4c2ef40c3820a040c16540bb919a2aac001898f0d021afc42e8abb0176106417084e704f2039205dc0031576263c55586bf092a2174340809f00b603cc05d80cf09322ae429684bb05fe13f4061865c8177000c06e86bf131e25f4079852d034e2174340809f0346016c1428a2d11c603e419d83410a1214342568ab3017503e635f800301e6016c0d188e3034e28b44c7897d01ba190c55d8aab092a14b442e8681013e002c55980ba81cb03c403e40cf9556068c05480f90686179c26840bb92321a042ef857901fa02640cb811907f1027e01e863f05c1002e555837f015e0c9c2254003956e000c1dd8aba80072adc0018473119a000c55b8485163e11fc00584a3040208140ff820309121afc0d1885d00b6190c4bf83ff0e222aac55d8037015e10ac03185851566126451680bb0d722adc55c864b071a168c4e0816b0c720fe432a408d820601f2010c0ff0225002e0018ab70346016c005806b050a07f401081a300b6002c035850f0509008655d8b1f157214dc1e280d3090a11cc24486bf00b6172433688eb013e1afc55588cd092a190c0d185b901660e1401081270d220234067835306ae17d2067c4690bd1027e04f84c3030206142f785e8818f130c09a409f957214dc1e285a30c9604d406380cf03010086149864312fe2aac1ff834308de02ba005cabb0d7e000c2448ab708e62c7c55c853710ba027c02d81a3008a0a1451681fd02fe0f147948ed51df63b0466d8207090e30f41b08ce30d3207bc7388de1057238cc00585c9119a19b432183ff11b6238c4ce88eb1c8e382c6fa80e51556168c29b812b044a064c05980af089608bc093802108dd0396559835110e203944e086250a6627544ed841b02b2331c0318d5702b608d40af868f038e184c1ed803b0221039655c8537078a168c325813507d2031c0c085b5019f061c2a7854c813f2adc55c81a300b614840bf82bb0b7a19b447183010a29026e43a82408133156c1f1407780b61bec55584950292112a035c1a90bbd000e55b800309462aec55c802f956e0c0c2d183a8800701ac08180f10346016c0178045050a07f455d8a2d008a18fc55b86bf10ba2ae429b83030b46129c17483a9044606ac21980030f5617fc46c83048007078403b81dd0036155c0ef807102ba033c4e082c10c9605d40638099013e026c0c483170bd6060427d82250006033406985e9022a01d402440cf95722adc0f484910c8e23642368a1302be0a22022c6610bbd00be55d81a300b6069c142853f0a4214b4035863f156e1afc42e80e50356177c3d080770ab607740ed827107c601c408d81ab156e068c02d8ab9060612ec17483a90446192c1518433008a0dcc024802f0df604540988003019e13ec18b809e808b143413f8045055903962538ab880fb0ecc0f4406b95762adc03580e50b462ae2035cab700d6168c55c406b8346016c2ef81a903fa1e3407e83a7029e2adc35f885d157214dc18184a7076a06ac1a3811b0dca1bb44c581050df6045455581eb0cae0b3c39e814900d60a1c0e8807d0719039655b84a3074e053c35f885d075a0ea407281ab05fa1b9437684991316041437d81150bce1cf43a085df08e203f40f5434788520d1a1d3c53d00b61e340d48ab70d7e217455c853706060e9c251855d1576155e55b8ab90606129c0d583e302d60e34246807d050d14f655d853d1572270425d82808a7b2aec42e83e6894f2adc18185a307c10f9e55b8ab90a6e0c0c2d18211094e0f821d3c85d076a0e9c24783e68a3323645168a088a0721dc438867e89ff065413c41f795621f0c41483ee81c7270433085191411038607080e303ed009e2a880268813178433b413d827a1a1a10bcd35042d0b46555849b05a1063e181837280f7102403d8e6b04c208c40c7431f9aae2abc5568207035e1a3c18f8216876b0ea42bd83b50356122442e86e488b32ab429486c4889b28b4226444f87fe26ac4d1856f01710c1e252861b01e62aac1ff830687bf23641ff845912f50d1646c8481089e25f2165c85d0d05058625d83de800f08d419084011bea10143578006823f2ae455b85a308e60b2a007c00f0956058203dc345023d01de03d807703b913d62f0897a89b714b428f41f18d52134c0f844398872140c269c6631bf9)))) (q (q (q (ReplayFast.packedGroup 6 0x344555812109ee17f2090caab01aa14dc25a8135026e048422a4155919a05520c3cd2b156637d40bc86970d5e0caa0aac6bf156e263c55987c3155a1ae401085df0f2a065c4c3899d1bc237d46ab8aad040e331c559864118a6048c66d845f0d1e13b46f48dfd017a217455b86810f861afc77d8f2906a201ac20981a31c8e08ac06b84cb0d3a38c408d8e530c1a0c2c157843d02aa30f476088770a2e34ac68a80510232001c53386971c7a085476a807a82ab3b0455c8aab093638c455682071a562acc72385e307da04dc3628d15087e0c847348401046205e471d8e4f1cca09842c78190817b2acc3e180bd10b61e3430a8278817b355c663822b156606bc06b84cb0d3a055415c80bd19b62ab410388cd004239c43e183511a5637d47948efb1c8e3b0432080ef18a638cc22f868f09da0c2c08d82af1ca610ec73482650c0a163c2798ec90be207040bc84011a2a0c820aacab3119a00843e18ab701df177c30f8795032d03b642d80ed01de0832064c03d0a6e0be433e40978b26025a030c7230cf6012202fcaab08e60c0c1b8808709c20edc2d1814902aa051401784c70e460dfc113842f097a017c06483b105c601820c2c425037d060614188f307fe1a7a025c04b00ea11ec01e84b9065a148a099c72b0265057655c84f902b9003600683d482f337ac6fe855282ef215c36740fd956602ac34a82df045e132200cc0fd0476160200bc017003218aa08dcde10279043e3688228800b001420340ff8c1e065413c40fd846e08e40de40f98d9a1ab2078cab70776121c047854308b203fc13f400d834a003206dc03d090e0c0c26a8b270cc9033e0d384da819b06a409c40c19a5a036a05dc193021e059a02dc60f07b9005605d84008017009c35f863d019a03f45598abb0d7e0054013885d00b6033c3c688cd0b622ab435c81a9001603343c68aad157600540788465018103c642e80f10d7e009c3e783dc80172adc340898f029a065c4c382bd07fe2aac03a82c7001503c606680fd004e033c00a878d155a2acc03a816d00022acc2398abb157212a42558658818311cc42e8ab90182124406cc681013d034e68a8d1e819b1afc0138138811b055455b4015802a009c04688df01a61f0c35380fd0199034e00a808d13562aac46f83ff004e016c559844b01f203c4066c6bf019e111a046c0150d7e263c3364015804e005455986bf0c79005600a808d156e183c3278ab8811b217401386bf07b9006e08283510d81005655d8027019e1afc4668015088e03f409c40159572009c35f81390f1a2ab435c81a90c7a2acc2dc885d07ba183c00a8ab70b62016c2d18633003619bc2e48323028a00bc1748499095e07e4066811b01a617a42f985eb06360a9c2a680d90549006e42e86bf004e0f743078633156e0c0c09c878d155a06a431e8ab31556023405982c706be0ed42648287095e00ec18880cd0106006c06985e9054a0aac2fb40dd919a28b4169864c802b2adc00a82b91c8e38cc77d86bf1ce23784013805b081623ac33684891aae18f409c8ab31a5a1e347948cdb057e06bc5568cc703de081c0d486b90a561a7420882af087605dc1638aab18a2141422f831f1bd203747298e690c0a098c12885f10db61a5c12e81c9187a00f41bb8ab882ef12242d8837f1572053e55b802f04b60a1a00ac6bf004e033c4d185770b7603f409c4013877600542608012820b1a3c0a740cf8f9a1e4c35340778692178426b4027804e000c55d87c3156621043e787cd0c1e01dc06785e10cb22ae2067c05b069a0dec4c78653032e2aac4bf80f1016603e41a1407780061f0c0138ab30c1e2adc3278ab880532adc2d18114804f000c3e18ab31576009c2dc8841107e1f3c3e6860f0346217402d8ab900520f3416c8a2d00ee2822014cab900061f0c5598abb0b72210441f87cf0f9a183c42e805b0c0e111451680290501031629b8ab30d560dac0b7839b073a093a03bc9c1058219340788651156e2aac16880b306be126c08283f280530b4c4de82c10c9a03c43288ab70d0e2aac277898f060e0d7c1ff80cf00ee05ba013c0030f9e20fc3e682d9145a2824160865113821f0c55988410c1e016c0bb81a3156628b40368619141227040a68ab915762adc08f83c30b46196c23983030c96115c231802f028a01fc06281cb004e0a8c014836682ef2ae40e9864d156d057e55583830d8e059a0aecab9156e168c29b830308e600bc0a2833300fe099c151803b06e5056e0ca83d282b30cf428c41578f1a0de20aac4730606051401784e10b5a0dba060c47315722cc401784a7028a0c0c29b811f010e0dbc015857f0ae617f4060803f0d1605ba0a7cd2d1a6a02ec1b14149878611cc18185a309aa158424841458606168c1114141894e00fc093408f956e121c04784a6827b37a406e412b945a0d9208cce091c160e3c31088ff120e140c0a0401d9bc237f40a38697003a0c8208bcab90976149c19e811e822b2adc181802f0b161b5411185ac81b71a3c10b40a583521172025c0750d3612c4025841f0781012e17c82ff0326036c25883c1095605d405282d90095044e34d815682232aac059837f020b16bc0574103901a11044ea40ff955a2adc0b2802f091a0a1a018c15507c6045c01881ec81532aac05485e702510236078808c81bb138c21c40c383fe) (ReplayFast.packedGroup 6 0x59409a80c3091a197a006c7c315722aac02c84a101aa04bc5568333007a14dc00681a90d8a099c03c865f0aa900365568537007a2aac25080590c2a19cc07b81d701ce05940064017919a02f2002c3cd0776129455b400380061e340028017156e28b400e86bb0d6e233410e401d95721e3442d80dc802f000c00e80170d62008200bc005155602cc1638abb0b62000c3c6885b0b72233400b86bf002a263c2f6860f0b9e034c24a822d06be0194234837d039d00863c6885b03620f4c01387cd0f9e0b6409585970581007655c800310b62aec00285b9003a2aac25283750c1e005a00eca2d0f1a216c466801705020b4c3e787c301be0b04116817304e5000e0018ab88037034c00ac7cd0f26177a001c85d000628b455685371576001400e801500961ac403d802111b2232c4688149010e18c431d819f07ba029425b8a0102ea19d400587030036017a010caad000600542398021067e12a2010cd57198e08ac00e8005155a28b40018015009606bc207869d057e081c66d807b187a08d4060830b1bea1ac4282830308e62aec2d182b91a5a21741e685370b723ca477d8e470016018400280210d62217434085c10d420372030ce330a5e087c0a282af023606ac21d8e531cd201845568abb03260f342dc86670672141c084864d0162173422b80e3012a132404c84ae80c301840248437010231440e48179038209841318251031a101c6f0840481330c5404182a70549020630b870511d901ee0028aad00060054181853700ea1a6a025c3031576168c29b819315561a4c27b804b005a1384143402d81660b1c2dc835f010205a411785fd09d10056466801480372aec1e68537032617f40b383c105e2100c0898395116e1c0409f850b05b90056718801d00062ab4663822b040e355c7948e47002a336c0d782bf081e1a740168c5108be0304185811b055e394c21e801b1c6237d40d78aad040e331c66d845f018214146968c3d039205e471d86b1156e1a0442e8a2d1df626ac4c7800b050623b4266810b1d8222bc15b85251bc2345429a8ed500f5006e00a8003156e008455d83cd145a00142dc89ab0036002c2e088ed0d12065c45b82f102e6116c256402d95760f3451680050b72185c00589ab11d9005600e8abb00060f345168aad0a6e00142dc8aab0c2e1a4c00588ed11e60054016404b9556126c05982c7079a16e4333833906be10b41c181ce805b2aac24d80b3058e2adc340885d00ea1afc4c784d1013e26a44b982ed0b5e07141e883cb03ca299c532836d08a6133c39c85fa803b000c0028abb0c822aac3498aad005a128c239885d079a1f0c0c9801f0bbe01ac00e8811101a201c04c83e6805b000c55b801d8c822aac00287c3157628b400f85df1022203c3ca81cd0582040a00dcaad00ea0f3405880ab00360324322401b955a00f403a847b0a6e1b1400d817301c9006e4668021009500565568075079a16e405980d5093613dc05c8627019212aa001caad198e08ac1038d57157600142dc8df51e523bec7238e71119a008442e85b10d7e034c55b8e330572168c06e81a919b603bc61e81af057e08d406b868f0036331c55d800510ba1afc2dc88cd004216c40698ab701ba336c2d18aad035203bc61e8235057e06bc18182b91c6639c451685370456081c6ab8df51e523bec72380b3002a001405982c7157616e446680210b62034c55b83030b461afc42e8a2d155a14dc0c987c3003e137c0358811101a201c0018185086a128c04c8299047a07f402682a2802b34b4079840f020a0304005830b023606040c282af1ca610ec734860504c6094400a85f118a607042e48de1075e37a41438d150316007200accc702462ab41038cdb08be03046968e4704a217c40e08179039211f400a401b805a0ca45558c5100360c7c32085050616046c69681c9055e394c0bc843b1cd2070430285f104c60942079c0b30b7210c40058184802b095c00a40ef956e0c0c5568537007a0ad407740dd8c92037204cc85d145a2ab429b89c109822754458819f02ea19d40b38035013103be24386d681a71afc42e88cd094a263c07780f31556125430787c3089e0b1c059842d06be05bc02685af0632134205ec5df0f2603ba020c78d143201b2002cab3000a216c3e180178f1a185413c4005957201047198d57198e08ac559864118a6048c06b84cb0d3a183405e8aad1556055423982b9040e2aec1e683511a5637d47948efb1c8e168c18181451d82048461e8cdb01a613b4185811b055e394c21d8e690462345422f8ec11c66391c190840102f20704130858f09e60644764801708fa00140c640419572055415c8e471aae331c1158ab30c82314c09180d709961a743068d151a3e13b41858df50b5237846f481f1087637f405e8aad06063b04020868110ba11cc10387c306a234ac7948efb19b6117c19081470a92394c73482310312055415c8e471aae331c1158ab30c82314c09180d709961a743068d151a3e13b41858df50b5237846f481f1087602f45568aab06063b046fe8d2b040e1f0c66d845f0642051c2a48e531cd208c41a8840100821a0424d885d1e523bec2f184d507da0ce435f863d034604640d08405032210343514189987a001c20682610b1e13cc764818d013e104c24881a302320ce40d081ad0bca0642090c3cd011e)) (q (ReplayFast.packedGroup 6 0x6ac048816f033a05ac17f825301460e32016c003000e2aec009885b1556008c24584bb005208b413980b3058e16e4293828d04fe059c05f82f905de187419288b704fa28b446684ff01420d6c098401f803e110a015c02b03cd0066555848b0a4e12ec55b83bb090e0c0c00c802f094e0cec25983fd01ea150c080841c8053004c01187c310b61e3451680e904f20bec2e38589101a2044147402380261b64559401794320b9410a8016804303a42c48278803f01942b4400f895609cc0be800f049a05ac0fb401b8f8621d424f40139572000c55681a71576001c2948013007a03c2009c003155a069c00385290026006c559803d053a129401e8abb032616e429484bb034e0f342f0851f067a02dc29f8545077e124c0d9846a8037190400940178bf2084a009c003155a2aec0038aab002e2acc1168013156e122c2d5848704fe0bdc0b34013800e005c5598aab157616e411680130006122c139801a802f2ae43e18003000e005c01185de802f1f0c0098016803312ac327401380062aac55d8419000f001c55d40118b5e05ba006c16d097e165a003cab90b62001c35f800d000e1afc42e800300221b6400340119566193c3078278801b2adc4c7868101c2003400184bb0bc2037c161400d869a247448c8684800f2ae40038ab7001a000c25d85b1000e2adc4c7885d0d7e1a04273856d09be007c07d81e90c8e11843e18ab7131e217435f868109ce2ab400a8a2d0a2a005c35085e1019e0b541798030801b2acc2dc8003097616c44c7885d0d7e1a0427384d1002a034c2f08659016e037c32486a107ad001e55c80210776000c55681a70d7e21740088003187a336c6638235155a0c7c00680130042378435f885d1aae0d443e181d9003e001c08b8002800f39c400340119566167c32784090a3a143c307855f044e00a424085c90cda0ffc00c40078572391c1b08cdb19c6043c06b8207046a1a3c194869d1c66046c7298e690626058c11f8411055e10ec302826318a62aac79484bb07763b042c78d15000e201c00883e709021252003cdf51bd237f47198e471a56061c00381c104bd0086556898f0606000c25d852d034e1afc009810d0a3e188c4bf801707fe1f0c00c40118346004400ccab30b722aac0598385077615c416381a70b4614a4327859f008a0134029828709560214016401195560eec2b881a70b46193c2cf823d0b9601142ee805302d20a5c255400d800600340198ab70d7e0b0c36c860f1566193c55c400d95762ab400680150d7e21743e180f909be18f455c8aad1556128435f8003140e11140d381a30a8e0c4402c81f3052a0804102879500ee111c55b85a3050e04ec017847f006e0fd4186805c801b2ae455986bf0006064c0068273088a05cc46a8010801b000c03b8ab3036e069c2a386bf10ba003403d8ab70c9e0ee42cf860f0956175c2e5855f00ae0f9400c834e8027235446b8011940e18c42ef400d956616e455581d500b21284163801100c6011a001c6bf00422ae45568003001a016c06d8ab6801b355c02f864100b6331c55680030d62003477d8ab9156e0ae4723822b187a08a4207869d040e336c11a80c11c66378409e8e531cd2163418582af08762aec794806115762adc00983030a6e168c0c9807508e6087c04b808706e210cc217817b0956059c1ce827b0cb20acc08e40619ce218141318061156e0c0c29b85a3187a08a41038235018237846f483551a5a14141dd86970b9209741bb814f039200d40168c5080c307042f8825080bf016c55d800d00062aac55b8aad077612842b884a30b721444163805907120e4435c81f502f60b9a00ece470039016e02f8abb000a017c252805f0d9a0034001805b1572018455d85b9092e2ab41a5819301fa034403a82c9019200f423d8537095601e423c80cd0346031202dc05f00f6005402d8ab880f71b3442e84d1131e005427787010dee04e41fb879507e1019605580650991016e006807500062aec16484970d02017c366885d089218fc03085b9155a064c02d81a9034a033432480fd03460dd42e6845109720e64062405b801a01d4340805f0d9a2174224863f09a2263c030800300f205cc300819708d21964307805b0e020a6c365407980ea2ab429b82a91576064c16484970b720f5407e80b1045e12642c084c906ea076c04180cb0b9a114428084b880c3190402fc003001a1b2442e81d5032a2aec555801101660b1c2508059155a134405385af00be000c00686c910ba07540ca84d115560b1c2508059155a2aec3e1863d00d6203c08883f70ba6111202fc5b1008f2aac05982c70b7202e4057849902f60d7c023860f0c8a157200ec475003a394a025ce47087a10ec72982b91c6204f200ec53b09a61522006c00d0c822aca006c01d155a2acc0068abb0b6221740018aab0942016435f863d09be068c0d480e702b90076663822b18a6048c06b84cb1aae1a743068aad040e2acc66d845f0d1e13b4185800d1c660abc7238ab7057210ec00183511a563ca45568e710816081c6638de1156e0ae47198c5308be3bec7238de9027a394c734860504c609442f881c10d2e09742008d150641003655987c3002e000c55d800d155a2ae429b8aab09ee1a043e1885d0942016400a85df0d7e01ac00f898f09a21a840d184e707ae02a407385fd07aa) (ReplayFast.packedGroup 6 0x2d40fd80a70021009642e8681013e018200ccab9155e01743ca879315761afc55b80190f9e18c4305800100ae2aaa00ccab7131e2ae4557805d0f261e542d28abb0d7e00943308aaf00ba217401681fb156e0ccc3c987950b4a2aec46a85d1090605d4555805508d20062012c4d91556015c000805100490186181853700c100a655b830300520dba00dcab500a60174557400f95762ad442e86bf0c922ae429b80650666003c18185a3078611cc00484a90922017c31f816900fe004c1da838d0bfa129c110803f155e006c125400f9566018c0328333156a1f343e78607157214dc0298abb0d7e217455b868109a2027c30585bf15560ffc55782c7001e016402b80a709820be4175836908a60e6c1ce80690296072a032cab500a601745574063956a217435f83d280bf14dc42e805f01b20da2014c02904cd01863358490803314dc35f885d0d02263c268809f04d60aa400c405f8416023202ec00b0899016e0d1841280a30f64260805080af0164163849d032613dc1c1816702be263c0568133070100965988277093a0ccc340885d0c6214c4241816d006e0e5c21183dd02ea02d40128aaf155a0c3c33081a30bfa01640c983c103f604a40af804905ea0272012c49d01d6009202ac4f7049217f4028c6a500a1014e55a8003155d013e55c85fd05160b6a026c3ff134e0eaa025c57703760b04210404788e60ccc2ff404588e612042134023956a1e34011401980322aaa00fc01f156900f62d2803b9346194c4bd40398d7a165a01bc531079d0036329800c80630cfc043402d858e184425b402580aa0faa010cab7043619fc1e5401f90c61e3426f401d807e010c0934009873e002200cc019009e05ba00ccaab02861822004c03b003d001e55a8003029a001c5568ab71572036c00c400795722adc004801d0a4e001c0168abb0976168c2a58303090e1b34018885b000600dc01085d51252249408a808f005200bc25f833b0a3614340b382a3036205f40124021956e2ae425d85a30a96149c00189a70d9a0d6427a857d022a159446786310b0615d4136849f02fa008201bcabb156e2ae41dd859e804b068c012402d841e2aca00ecabb1572002425d8ab70b46216c555801d00b2121c29383030336152c24583350a8204542b2827d07920f1c13680930c5a01c403983bd0aea01bc033802d0f86158a00ecab715760eec55d8ab70006268c45a8ab9001212ec2d184870a4e0c0c2a5802f00520b6c15188d9007213f412a801c80132adc55d83bb15722adc00484870f1a2aec001802f0052023c01b803d0c320e82004c78d00622ae455b8abb0006121c0048045005100263c680311576000c022800915662aec55b84870f1a2ae4001802f0d9200da016c78d09fe00b4158403d95720c0c24385a3007900de55c8303090e168c45a8a2d119a268c47b86b5038601fc15182550c6900263c680311576000c02280e90f862ae455b8303090e1e342d184a7005e023c0d58009006e01b4278803c80131f0c3c6885b116a28b446689a300121a3408388f7008205ac18e83e2808b23344d186150bb500f601e82a300720e7c1b3403d8606130c2fe828b0b3100de2c3859d0c0d00c655d81170f1a2adc1e184771572168c1818029011e00c451688cd03861ad42b2403191b211940ac850700da14e4301402d83460e1a015c6bd082d00a60a28ab6801321dc00440238c5e2ad2002c6bb0009005600a8ab4801b14c400640218346026a00fc537031d007651688f68037068c09c40198006002c2264017818e2ae2009c98f0ad9003e2ec85b70249001e18186d2800b1e2c2cb400395722aec00184bb001e001c009800501bd004e00386cd0026216c13c400f800e000c009801b1566003c0018abb000e1784252400f956e193c3c682d6800f2aec00184bb0026216c0038aab0916007c00b85b9058e02cc00c801d0006001c55d801700322aac05982c7097616e400f848b0026216c00787c30026216c0008020801f003c256401d845a09cc13a878d01fe037c2568649026e000419d80bf0b8e16243aa838b07de05fc03e4017803e000c2938abb0976001c0148de11aae314c37380031576001c555841900262acc66d8ce309ba007c68a8d1f09da37a4760823301ae132c34e84111ce212ec79481831bea233431b8dfd03e2012c132802301da37a43e18e711daa216c723848f0b460d7471881710d2e007471d86051c9e1e3451680e904f2171c1c381770ad6065c50a815710ee0a7c00b4029956e0eec243830309ca168c108808f05b601cc13f4023800e000c55d8aab0832004c55984bb119a1f0c293885b0ad61e3451680e904f2171c1c38177032e162450a83fb10ee0a7c0f2815304b227b41c9401f9576001c0018aab0916008c00c8029045a09cc36480b3058e16e425d802b0c1e1f343e7835f0ca600b4000833b017e16241d183ff003d00b6555835f1576122c11682730a4e059c2c8808b036a04dc1ff816f07460bfc2c488b10a3a28b419283a511ed00ae55d800700062aac2458023003200a41168273097602cc16385b90b96175c20c85270026216c2b5802d091e166c2b3835f048e00c4000833b017e0be401587870eaa0cbc1f7813703cd00ae0cb816d0b1219e40f1819d090200aa018c273155602cc16381670b2202240458137025a))) (q (q (ReplayFast.packedGroup 4 0x460298009155a012c007cabb156a0024556878d1572019419980110f9a1f3c303806d0c32003c18180470026047c51686b480232ad40048aad0f1a177a007cab50f1a181c0368a1700821afc029885d156e1a044c7891109a216fc4d2899b00420544011400995662ae40298abb156a1afc00787930f2a1984557819300222aec5598ab9155e064c3ca805d0666006418185a3078611cc00480290c1e18c4000802507c200bc55c8537060611cc5598abb0062017c0b38169078a00fc1c682210b720912014caaf00ba0ccc23983031576198442e802d03f6017a008c01b00222adc01487cf0c6216ec2d089a709022aac03082c7006a07ec136814e80532aec55987930f2a19840088ab70b460c0c55781930b4a1afc1848aab00b200a419b833105160f7c1a2826d059a02ea014caaf0d7e1e543c98309155601643308ab310ba00b40fd8011156e2aec0c985a50a6e00a424086430ba219d410c80b50606012424080450dca0ffc289863f05520272007cab90a6e2acc0298abb156a1afc007801b0bbe1f343e786070c86263c2408ab70606168c00b8aaf00c200d4136804f0646010c005802b009a16ea014cab7095209b401440118d7e1694557853710ba1a044c784d104d20b14223809f0b420ffc55588d9055218c401b82c700b2) (ReplayFast.packedGroup 3 0x7a006c03b124a0032003c007155d000e5588aaf00062ad2004cab1156a014c00487c30b662abc466800f0f1a03a420a802700720b04095400f956a014c00488cd155e16cc3e18ab915761afc556853700d6003c00883030b46005c00987930f2a067c00086dd1556016c02c801915560004148826f08e60e0c24e8167004a050200cc6430b7612041ff8061006a09b40b3801d0645004e55a80090d7e217426f4011956a014c0a68ab6801f2ad40298aaf00161132004c053156a0024556878d00221f343e78607155e003c2d2800b0071003e00785a700a5004655a8009155a1e3442e815b00222acc00d81d5155d)) (q (ReplayFast.packedGroup 2 0x120445a8a2d000900360048001155e069c55d8161157100164d181990079000635f8009157600042f08aad002a008c16187cf155e009c35f800d00050006556800900022adc0198aae80032ab435f800f155e1afc5568abb00120b0c01180150f9e009c3038005072e000455c84bb0b3e0f24316400f9566) (q (ReplayFast.packedGroup 1 0x655a8001001a2aec0018009002a1afc0028795140e16944d184f4800b2aec0048aaf0006178400a852d0d7e217419a81b10bbe009c3e786070c86) (ReplayFast.packedGroup 0 0x2ac40038aaf156a0004001800b0899))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404089008009000000040002000000000000040008020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404089008009000000040002000000000000040008020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404089008009000000040002000000000000040008020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 87, 102, 157, 174, 204, 207, 219, 228, 231, 235, 242, 250] 0x404089008009000000040002000000000000040008020000410000000000000 hsat ?_ (by rfl)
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
    exact (j3.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
