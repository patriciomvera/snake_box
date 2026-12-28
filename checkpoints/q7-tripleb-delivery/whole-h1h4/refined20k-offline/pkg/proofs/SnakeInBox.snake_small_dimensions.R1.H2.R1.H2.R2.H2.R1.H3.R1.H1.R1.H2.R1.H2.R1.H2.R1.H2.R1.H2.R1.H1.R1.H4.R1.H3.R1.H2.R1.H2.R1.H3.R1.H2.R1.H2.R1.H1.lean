import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108175) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16e2d459833) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de39c71867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6d66234)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd5da4346)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x102145) (leaf 0x18620c21803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x13225c4a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe37a)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x126645488))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbfd782ee)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762cc4d83b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1622bc5388f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda14426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a453889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xced96242)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x118629450))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc54831) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe7dc8250)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023e460881)) (.fork (leaf 0x1762dc598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a22c448889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xd9dac248)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da3345686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822fc5b8af) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1288a0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb824c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822e45a899) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d22e454889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xd259d338)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17e2844f81f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xeb5cf252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762d459833) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd7da8248)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722dc53837) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17a2d45683d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021f43685d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x72064)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c629451883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc588af) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10616d) (leaf 0x12689c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722a452889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd0d9a244)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11519b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb0d5a2b2)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc48831) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe95cb252)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43b875) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x85)) (.fork (leaf 0x1e62dc59893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xbdd742e6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13625c49883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x121892)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xe6dc6250)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 3 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3945a875)) (.fork (leaf 0x1de2bc5582f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12781e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45a899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2b45588b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c71867)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xb4d62234)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xed5d3254)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762d459893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec5583b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x1762bc5582b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124818)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x107145) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644b889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0xe35bf37c)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43a86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5b036)) (.fork (leaf 0x17a2d459895) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc5382f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a453889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x122814)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c457831) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129822)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20238460881)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d2394718c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0xe65c5250)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xc4581300)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x144681286))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x123816)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x138840))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11a804)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1e22c456891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x12a8a4)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 5 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235462855)) (.fork (leaf 0xee1cc33837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2cc51833) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5989b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141852))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd8daa248)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1922a444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e639471863)) (.fork (leaf 0x1b22644a889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1822fc5d8af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0xe45c1380)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722c454889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd1d9c244)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14227c4d81f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xea5cd252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa611421803) (leaf 0x87)) (.fork (leaf 0x1e62ec59893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x11d88a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x103153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xcdd94242)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822c4578a9) (leaf 0x1458da))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xe75c7250)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822f45d8ad) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x145683504))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xe25bd24e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a839) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd55a3246)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ee3a473867)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5d64234)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2d459893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xee5d5254)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12b826))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762d4598a3) (leaf 0x150e9a532)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11b806)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xea1942a845)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1762bc5588b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x105145) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xc758730c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x146685286))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe35bf24e)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x5a034)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc05792f0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62ec5983b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a453889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xcf597242)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822c457891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe7dc838e)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1dc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c460881)) (.fork (leaf 0x1762dc59893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x19623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822fc5789f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be35c69897)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2d452895) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a839) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63d479873)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be2844f81f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12a824)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62d4598a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb956b236)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568ab) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd85a9248)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19226444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c124e)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x73066)) (.fork (leaf 0x17a2e45a895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2c45782f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b23544c859)) (.fork (leaf 0x15e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd159b244)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14227c4d897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb155b2b4)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e22c457831) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe9dcc252)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a869) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11d80a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x101153) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f23646b899)) (.fork (leaf 0x1962ac45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2bc53827) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xcd593242)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc56831) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11620c05803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13583a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2bc5388f) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12789e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722d44c839) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e2b45582b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5563234)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xeddd4254)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21dc33837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce38c63867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb8569236)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x124898)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x17e2e45b837) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b452825) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644b889) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x144858))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xe3dc024e)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43a83d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5d03a)) (.fork (leaf 0x16a2cc52895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16629451883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2c45788f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdd5b3364)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44680d) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x122894)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c457891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1298a2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea35462855)) (.fork (leaf 0x106a0b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13625449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023c440871)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x121812)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d2394718a5)) (.fork (leaf 0x17627c4d893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1a233c668cb)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5388)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee35c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc4d82302)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d454839) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1762bc568ab) (leaf 0x140850))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x123896)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4561234)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1161fb)) (.fork (leaf 0x1622b448831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xecdd2254)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc60881)) (.fork (leaf 0x1e62d459893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xba56d236)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x133836))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac32863)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd95ab248)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x11e23445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13e84c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722844c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822fc5d89f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148689510))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x128820)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c63897)) (.fork (leaf 0x1021fc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xdf5b736c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d22c454889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c336)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xeadce252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5989b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1de39c6786f)) (.fork (leaf 0x15229c52889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xce595242)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0xe75c738c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d239454869)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xc6d8623e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e29c4782f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xd5da4246)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de39c718c7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6565234)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x150699530))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xee5d53a8)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 10 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 45 6 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe41158a2c86431d14384877a863f0bb41c3431b83460abc38f87b0807f28a41958333007e0d6c0d04069935201a218cc4650bae166a18ac83902aa20fa188ca25139e195a187c1ad0c1614e42984309823a0d22183c9a913210bf62ab819c85f717b42f9829a85e315542e342eb8e5220e2174c84115aa20fa173c9cb0fba20e2170c9e71346253c4ff42d78cde0aba169c6c50d8e28e2165c7ad15a61ec2161ca2d132e2b844c942b3919e23440ce42af8f7a1edc0d142ad831e0752155c4650f7a1dfa154c2ff054b10341f042a38822276c512429b90920a6a150c2cd056e0a7e1498295033509be1378821053721340d1406980d218e2147c55511a214c2142c5d1156e172a141c40d081e1972140c4a9143e02ec13fc0dd01be068213dc9bb13520f9a0ddc7db0fbe06720dbca25037629b40db427585f22334514427380de273c512427185ca2124421426f903a0574410426d85160a1c0cd426985220a3c0cd42679d9a3b720fdc1fb1a1d09960fd8d0c84c707ec685426183f6342212fc1fb1a0d032e0658c1c84bb032c60d425b8196306212cc0cb182d095e0658c14839f073c6074255839e3032129c1cf181509460e78c088497073c60341d183a22fc2124c1d117dd091e0e88bec848b07445f5424383a22fa2120c217171d08fe10b8b8c847b085c5c5423b842e2e2211ac1f716d908361068b5c846708345ad421184222d3a10dc2111699077e59f821b03be2cc2117c21b165908ae51589cb0e5a243a114c5d1154a173a113c3b1077a28ac111c54f0b9d08862e9853f0b31087e28d851d147108765148711124223aa10cc1ab094a1f9c24f421381a628820fdcd03000234120fccbf30a8e2fd20f6ca250412156432c41d380ce01920e8cbe5035a2f9a0e7cc03180a047e2ad855d144a047c51541cd97e629a45fa40cb982206d460940c1977203045dd400b80162f2c5dc8bbb039a002c10a82171796032c5bf8b8f1742002c5e68ba9176507365c98a631729032e5dd8bb916ea295c5bb400b843a032c10b8b91042a2e0c1098b73041a2d8c0e881cf03a607b40fc81cd00163b6c76c8af28017002c58041cd839a2c3a0fcc1f9163107b60f68b2683a7074c59b41cf839e2d1a0e8c1fb16a9032e10b821503ee08341088ba5174e2e4c5ca8b8f16fe2e045ba8b7716de2d745a780cb03be07445978b3116562c7c03f8b1c81972cfc59c8b3b0196086210ecba9176d086e10d8b1b034e2c7210dc1d1163d086627a8a20842f2e140d78b86842b07dc1098b7083ef085410b81f703be07445a08b4316762cbc5988b2b163e01f458e421784222d4210ac20d16bd084e109821103f62d4a109c20d16c108465a48003169508365ab81ab16b107ee0e781f71689073e0e981cf1669074e0f681d3164907b60fc81ed162d07e60fc81fb1db23b5c57841fb80162bfa0fcc1cd161907de0e781df1665073e0e981cf1645074e0f681d3162907b60f681f71dae3b5457741f780162bf20f6c1cd1615077e0e781d11641073e0e981cf1625074e0e981df1daa3b4c57641df80162bea0e9c1cd161107460e78b1103a2074c7688ecf15d1074e0058af683a3073458241cf839e07447698ed115d507460058af8839f2c1c0e6ca1b1605002e50b8af48013002454e800a8387002454d800a837f002454c800a837b002454b800a83730024546800a800f002453f800a800b00145248006836b00145238006835f00145228006800700145218006800300045208002835b000451f80028357000451e8002834f000451d80028347287450c8a348343286c50b8a32833b286450e8a308337285c50d8a2e8333002c50a8008832f002c5098008832b002c50880088303002c507800882ff27f4005417d93f2002a0bdc969001505e645e800a82cf1d0400341658e7a001a0afc73b000d057639c800682b31cdc00341558e6a001a0a9c733000d05463988006829f1bfc001414d8df2000a0a5c6f700050526375800a828f15c400341458ade001a0a1c56d000d05062b58006827f15a4003413d8ace001a09dc565000d04e62b18006826f158400341358abe001a099c52d000504c62928002825f134c003412d89a2001a095c4cf000d04a62668006824f132c00341258992001a091c4c7000d048626280068237130c00341178982001a08ac49d0005044624c8002820f125c0014103892a000a080c491000d03fe247800681ef123400340f38916001a078c489000d03b6243800681cf121400340db8906001a064c481000d02f623f8006815f116400140ad88ae000a040c455000501fe228800280fb113c001407b800e11340024079800e112c0024077800e11240024075800e111c0024073800e11140024063800e110c002406180061104000405f800610fc000405d800610f4000405b800610ec0004059800610e40004057800610dc000405588620022029c42f001101461e28008809f0bac004404584ae001201fc127000900f60408004807701fc002403980fa001201ac07b000900ae03c8004805301d4002402780e60012012c0630001008e02b800480430154002401f80a2001200ec0270001006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd841b38a36811b091c0468bd917b62f445e78ba9143e03945dc8bbf175a08445c980991729023611e8bb90b7a287c5d48bad04222e4c0468b9485cf07fc0f0424f9b8e123c6e4424d849e09341738a2a8137027404d819a8bdb0b4444582b88bd71cb417345e993e60ad22edcc510bb6314a19ac3351451179645587470f610bde17b819a8bc7002421a40d581aa288222ec1a70e9211e422e42238ba6088a2e1c28509f2175c0d1456f8ade2cf211ec23d17850fde1fb8ea08b830fdc74f45bd847a2f122b2c56516d114de29b8b788b771c5444b881c84fb35dc13e8d788b5f32943368ca68b570e641da82ed071116a651186670a7e19022d3cdc7109e37222d2c6db08de17422cfc0050341163e674820319cd16366598cb5194a329c64c8a7d1921162e6bb87bf1af1162632b8a248b0b0ad452e82bc876b257c1da8a2a8af70c0c1d983808ae3129c44b852d855e14b40d144eb813e07821a6c9a3133e28e2152c84b108e28e211fc7dd0fc208d61528a2c842f289425d83108413118c3bd42038406082451286e5144108560f381d683ef06440c7819a83a315642e341cf81da03fc3bc41cd94520bcc1cb832a81970d3451540c1834e117205fca250aa2199c32d40a58fce1f8c0ce400b839a15c406581cf041a30040e8823f046a002c0fb8215042e2f845e78be317262ea405f8b93179e2d940528a1e817f2db45c080c1172a2e4c5e88bcf16ea2ddc05f84eb144103065c78b7d171a2e8c5d980c1178d08d611a8b9d17522ec211fcba9047e2ecc5e4800b17c515c660f8c2a839b30f461d8571039a30b22b8c20d17fa095412e8249983e30a2106c2490ae208f45e4820d047e2ed22b8cbdf047a2f0c5dc8bbb17ba2f445328bce847b08345d48bb08423077c5cc420d83be08d45cf41df847a15c42bd820d042215bc0ef457b8aca2daa2b8c53716f515be59c847d167515b667a800719ed15ae69a80051a6d15a62b48a211c0a0b9470345699c0a22dc7034491892228a4739894b1ce11246738839b1ce50fde2488e9d07ee3a6a248c4911459159e75e81c31d7d090676280091d8d08fe11a8ba3048214dc10a8b7e846b08fc2b385650469159e29b8b7c8acb2d9451184a916cd158e693872f1a5115860d88a248abf288c4d3855d8a8a18e22adca250ab21b5432f453796ea01c45bb452f8a9e1732296c70f0f0514ae3be878308ca05440d14529912a224c51c452787ee25bc1f441598f661eb40ac84710345149651185451446269c364863e8a4718fc51145218a8a18fa1b9ce5706e63962288c7c70345143e08f80710ca606c21b2ce5706ca3962281c5cb09f204040d14501945223ac56788ec89ff2884091812d0a1113f62798671072113ee31b8a2289f3171c09b85ca89e719d433c82ae89e31b842a985c689df28b44c78add132d13b61d8838a87ef0fdc2768a2887cb0f9451644ed9372288a274c09f05be0ae2273c09f05711396396884289ab060c0ff81d489a7022c51044d186b60d740d044cf811e024c0cd430b861a0c2c0cd439387260e7c51b44cd916e2882265c71511161f944d2881c89932884285811b0a0d131e1fa82f307d513164738a28869f210c1a788388987395c4928e588983219c43581a2897f178c51c410f821e0cc225ec20503b10f361e681d484eb09d41c1449d944a0f7c1eb81b0893732940e48ca68933201c6cf44978bea17cc51c43278ffa0c9a24ac74b0339124674d89ab1d39123e42f8859034500be0178a1e884f22b4213448d98ae31b2245c70f03451226394848790862aa441e40d781ae2882242c2ff07620e02241c96108ad1206396895d068911fe17f846987660e0222dc8431556210222cc725029621021e3ca250dc212d430c83c686f30de451b44278dce109a22bc381151e0e1220fc3b1083d089e1dd822688ab3a140de8e8688a727bc503445194f2075a06cca2103fe03621a7c123069d113e17983e8889b395c72c892f1262068a225c72d1396106a224ca2104160362223c0d9144111160d1870f1049110e45382e888830bbc51440d394422954069443f93262b244cc443d85722a2415a407180e212f4510443b9b3636ba21cce1303723852216cea7085910de38a8a2888672a2c1f344318cc22892217c2f307c506fe0df8eb0885b06fc75744298aea1554187442793da281a212c915145510862868aa10a1d064e51281931446199c330441f85da0e0209ec595027a164a20eca2b12222b9c48a43d593960f521e3c3c71449106e1d4883888331c7c42044178c0614c21e2c9d70789103e2bb86cd080317542e743ff8baa176451c43fd9cae0d7c72c43f392ca0e021ecc7b3154a1ec21eac72d10710f4e3bd8ad70ef106fe75581bf1d590f2e2ac890e8793187430d819c878f27341e2c5590cad0ea63fb83a8878704bc0d143c18aa606721dfc8a310810ef60c381d487531fd40ce43a79292254451482f307050e8e2e38abb0b910e463dc87bb14710e1e09681a286ff164c55d859086e326fc4e38a3886ab1c943d44331865e2a0c198434392a20d0c549838286a7210456f883a869f059c0d141c1994a070465343458f562b5c3d443439292254418f8a28867f16443be8143055d0cd638a89a511cd0ca651582b304550c9e3fd819c864b06fc20f407180e212fc512432385e6)) (q (ReplayFast.packedGroup 6 0x141a17bc2f505ed08b611682248e6f00c404a802c82e706340c5819a82e305c40b981a08e6b0fd41f5473383fa079c0f04731918209d4395c39714511c76019802c8e27135c21a47059192232c0ce47038bfe288a380c8c90dff1c9431a44ed91162072170c39705da13b20e1c88f03861b1c17046fd943e02ec52980b48df738d472442639c4e37dc13146f99b9a378237bc5631b791a466d18dbc8d1f368c6db468d9afa364a345c23b1acd1a0e6a98d668adb354c6b6456b8ada15aa340ccab198119e66558cc68ce3108c64a466198fe325232fcc7f1935095e12b8c6c811f023c624465d9862312232dc08f188519666188c428ad315a432c86911c5115a62b48e368cb3195c131868f1bf1195e2c7868d1bc5163e2b7868b1b9d15be2b186831b71158e2b186811b49158e12f86791b29097e12986711afd094e11d858f1ad108ee2b1823b04a6097c68c45638ac6355211dc5670476198466c45678922197c661449188aa197465644558846196c64b442388461964640442384ae195c6374257848615bc62c4243811e095c62241d38356004c13481d2811f092c1218c3280cb06ac0478067030a019220bc581118a06b42aa853d082d08be36381c3112a253c4da89fe81fb108c07e41df83be2efc117856717ad092e0ef824b09222f021fbc45507ed1a7e34f83f68d5b115435646f58d3e1ab2379ce531cc91bc672a8e628ddf394c73146ed9c5e390a375ce2f1c811ba66f683048dcf370c6ed46e59b8a376236fcdc31bb11b766cd8db08db335cc6c446d39aea3622367cd751b151b2e1308d5e83f733340fd46b7999e07ea35acca3196d1ace6508cb68d63328c65c400b8016319212ec00b18c5077e12e81df173509765cb8bae84833ad412042559d660902124ceb31d7102360468c4c84670234625400b811a002c627420d846630d2046c6b10492097412a808d041a2ffa358c23318711abe1198c3684833adc12041bf9d5206fa1fbce9907ed1ab674b83f68b833a542e046a39d26170222ace6f08a91a7e73684548acb39ac2b245379cd214da2b4c6911c490c16700830484cb37f413244399bf610e42b48e0c887310e470d46918d1e1a446fa85691c111a4621c8e168d1f377c346cdcb0d1736d4341cda10d03364433ccd7b0ce335942c7c5631aa10986691826084b7347c12d42599a3609622b5cd1704a5158e12f858f0ad634542b18d2a8ad715ac69c458f9a8635120fdcce303f5094666f8250848b336c122456d99ae08ea12fc66104be15b466a858f19d515b62b68cf88cc332fc32fcca90cbb324c32dcc7d0cb331ac32bcc550adf310412bc243185d092e5ea822e8487159c2b7825704962fdc5e982428adf307c6114567977a12465cb8baa84372cac10d42679652086a120c2670482159c761424184823b2a133c2670922159c760449184823b2222ac4551d06124473c445588aa3a322b2c5651d02124473b456588aa3a2a29bc5371cfe124473a453788aa3a22182c3050ad23842182c4391c3d099613285691c1d099621c8e1c84c7098c2b48e0a84c710e470c426184c2098c2b18d3284c715ac6a042619a86353212dc25b04c2158c69842618ad634fa12dcd431a95096612c825b0ac634ba12dc56b1a7909666a18d4884a7094c12c85631a5909662b58d3a84a7350c6a341fb83f6094c2c78cf284a715b4680425184ca09442c78cf084a315b467f424584c609142c78cee848b15b467e423b84c208ec2c78cec847715b467d42338466096c0468bfb04a508ce60f8c26845f08bc12c8251048a2fe2117cc1f1849086e11d85370aca08cc10d822f0add0be61828a2b05f2231c514452f9cf60ed473e44e5919614f43058530897f212c42384bf05351046206841109ca28aa082c1ad02320412251c0010e9e1c9c381449f8356128c24f44cd8ba614ba172c65705ca133232bc86d057502160d5808500de0192227ca2d07ea113a229c09f030607fc0f0410f94520d7408740098012114a213c009084d0c264e58a2b139e27441848a2486470bb41914193830e064a0d8ca2506820d1c0d841ed83fe07b2320ca2d134e23244c8428f835a0a3a154c2a9145908662708605043118fe5118641154e18fa32ac6e70012258c45c8a0687cf0f9c51640d381a6035a198c331145110a64688428810706bc041465387ce28b21f0c3e114590fa61f48a2c86930d24515464f8cbe2892326c65b144918f631e8a228c7718ec51146458c82288a31cc65d144918de32c8a24800f001c379463580021c0a0dec1bd12d918ce4748a288c632444515462f923228aa316c913145518a600287428c4f243c5154625922e28aa215c1c3085502de05b8a1e844b000411244938006124a0dcc1b9117d0cae1958a288ae706b408241b5836a15ca311c1ab00c902c60588a1e817702ec50f40b38166287a05ac0b5143d02e605c8a1e805b069c0164333866628a2197c32f14510cb61968a2886970d2c515435186a228aa298c1ad0a6106ce0d98a248c4323b4514461d91de28a2306c1c313fd18264c98a2c8beb265c51645f38012281a2dec98f1459143631c8a228a1723945144509932a28b2283c991145903460688a20819f033c51043e387c628b2247c50d144110d60d5849e86cf141c51043618a122882123c50b144108f600484348423) (q (ReplayFast.packedGroup 6 0x92e0fc821b0495077e0fc821b03bd108e0fc821b0846326a37bc1f906b2086c37b46f58a5e1bd21fbc52f07ed1ab629786ac8acb14bc2b246ed931e1bb2375c98f0dd509964308264860b21846f783048827263c715423d931e38b2107c413075e0b8c107823c93f30bb4515467b8b1a31e464146778cf619dc0d1495f92be0e024fbc0b9149602da4fac7271131279640f8acb1041278e3f487eb033927864e68919934a24624efca21011603524eec59b156616524e8c47b12ba1ea2254c4a9144527165168615139e16f24dfc4b310791c6e0d1871b069d26f63828867033926e60fe81dc936b395c49e8e58936307fc04481da935f086c0fc82430bb612324d6c3a113570e0c549838493471d444ccc8a3110909060df86a3085a090231bc637158216224cbc8b3057926563a28749033918063008a2286df24941b78a2a93271afc51148679452269438684c484bb22cc451843c801707e412e8993187e2644433800a932708cc005499182ee30b24c7ce2105f2388a0fcc1f91445090675d824090cf083404644b589b212d421a435781120814433405594560d24065805506ad0576044815c931b0ec41c6498389ba11d43af497d83d6099c286497b812e200a49fc15302ca210249ec93f127a068a25ec08909791dae3b58a2892ef2f440728bce92e3011c4558a2092df0b2415f496d820e01fc0ce496b89b213740ce4969869e142a3d2c7a514490576024895082a305740a8884292cf273c4ed83e892c305940a9884292a300c4016494b81b603dc1b0448f8a72164a020c48f01920d9a017c02f008200b23aaca29144601cc03b85430eaa051c291494187660e3249dc72d12350e6e4a5839a8c7b25242a2837e87370e6c514413f8a1a04fc31e45c98ba6153c2e449398272172228bc3ed07d5145628b8515147124de0f381d8926b0e641c149338ba615341144855855e2152494c3991451249e15781a30e221e0a48cc8c10c111e063c08782922f0ed43d649158f7a21aa489c4bb0cc5244620683ea80cb01bc03242218ba614fc1108a9f0b3504ae47a812b0c75243e1c78a36921b07f40ea412b824204ac1b0490b8ba6068a413c839104e210c09181a2920b273c25d883891ff129443448fb835a067247bce5f1cc20ff47228e4a91eb049408b836091e7288c33484a70c7523be51186c50cca18fa476c3fb085518ee511863b156218f20efcba903bd23ae23380b284cf1514511421b84ce119c10d48e9855e1df2473cd571ad517c662885f118a5239672b893f1cb1008605b8021016505de628817718a504be0978a2491c70a6c24382e90e4612c40d148e1896e0672466c84d096220fa463ce391c9522fe124825490af07442ac8856917b31ec64148bb944a15342e78143086122de512854d0c9e050c2e748ad81be2882454c20503b113066e384c11b91228631c81390b112276511853f0d8a148a44dc8250252207244cc7090c6922460c18185033522360fa81d8810701b4041487b8f5a2b443d7487388e21eb2435c46512a21df2434c5390339219e0f381d890cb2a9418d441d8272051c20e48639446199c07a45e198a2178462948619be2225c6f943599a221c5c689412f896620fc097863886af0d641ab485f9086048c41c485d8e2a23c242dcca50cee329a42cc1e903ca28da299c5330a61215e06d85ce906b199441a4855834614b43878781953e1e02429c47b14411da651286670ed114860f58521144505fe252819c829305240bf8a3881eb288c0f5853f0a4503be5e88bcf01de03d40d048518a6206720a0c1410a4520de0d1829b0e3e211241ac66b147120ce6df8dd4906337546f4482f89720672416c20503a903b607680bd06c1209e38f884302ca1eca40bc805053620fa40ac1ff0779203e15781a30e3e1eca402caab09661e8a401c2c9056d03c62c980f10b311ff655885948ff738f47278e5e8fe70b7c2c2435786ae28da25ec1e709791f8e0c38a250f362aac3c347d78cd2068a103c207146d1f560ff8a208fa715d42bc819c8fa3320c64c47cf8f7a018c03983d908e61eb44b2838b12a214aa3bec77d15961dfa3e6c4a508691f0e1d983808f8311ec2404387944212ec41f8315070e123a3dfc4a7104d1e9e06380b6826b04d431f47a58cd212cc31c47a1944222c43d047a38536068c38f88428f43288425d847b06cd1e7e26281410c391e7623080c08f3728942a686670c9d1e5e38a877b8ef603cc3c1444584de0a6c25384448f2b0a6c0d1870f10451e4e1cc83828f0f061c3c38a248f231c544db881c8f1f12dc21a478d83ca07cc0ec478b87760e023c4c1e503e2076a3c3c54d03251dd651285590976275c2c447719442027c0ff80ce824f143409385228edf28a439e87548e7f1cfc512467d936e16ea339c091012a066a288c5110cee19ec3b745118ce619ec33e86770a2228e23b7c7c903451dae2a1893f0a151da62a8864e8d731afc2bb86b88e330ed41d887a88b07160c2c0819c8e0f1c1c38c86348ecb255c2ec85ca8a071ea43d681530a051d8e2bf857d03391d7e23180c089db12944db871509d91c860d182af0e421eca3aaca290c3a188438885430345057e310815f09891d0e46188c503391d061cb83828e7f12bc3348431157218e239ec9211246068a39dc2f905da0bfc5148739934e) (ReplayFast.packedGroup 6 0x11ec36d84f88f9735dc3e58d7895a732c463c8660959f0e6c1cb850a94670dbc5194a5181e229442cc47a18f421b845104acb8ea211e43d44ac79456189c5718630802f005c008829e92631b842ac866286f7395c72c893106f52b163e788549587080c1884ac18b362a7c2cc45478a8e288a55fc07500f21e5255eca23094a183c28648cd919a1e8a35ec6bd0d8628e255dc55506512ae623985d70b9527f64f9860713f928ce1b68a3294bf0a6c52f84b305d12ade0448a2086cf12dc1b34ab380b201742ba853b0aa62a82517c9f3145d127e256849e8c17182c307819c956314fc33385d303692ab62ab8530955328b43fc85bc9547288416f8049005a02a410946ed99a61b24668408d8dda023453b8c46811b023462f4a7798a2314c53b8c3e86f7395c1bd8e5895431c144284a9d8512200a54dca290a8a1c5454cc50b15c6131228cc5190a3e068a54bc0970879010625d8040859f0afc16782c5146d18ce5148633159a188254ac4d709b6067241dc83915b220ea549c8b311620ad404f8a20951f025c0f3845090a7080c0ff88530b95114622881d88d6b11ec35a4a7d840607f431c4a638ba615042cc4a5f8536068c39188428fff1ffc26246b58dc207420eec1d714be0772358c6b50d6232946538c9d192229f464749db9452269c26249b191161f9444246eb9446269c093448f830e26c2182c951034e00b40ce8467091d08f6182823c84b30c143754245848a0962119c23318bd1bb60468c60847b08f43764657847a38fa132c2651b9a379a130c26306b2086c0fc865684b7096c1ac82611ac110e612d8d5c8827096c6ad42658872104a051cdeb04c9028605080a2882b276c20a8a248d931b2451149f980e6298a041c01b010526f64de8a288fc706243f144d98fb2129426c499b8fba266a4a6c3a11299260e2bc898283d7079c0f582670b3125964b2895d13f20e2a4fac74513e929560f381eb04ce164a48cc919145927864f08a2c8e031fd438047138c0a129438941d3801a074a1bec04714a90de63f884d886d7118c1bc43659cae39641b2836a86f70df41bd4a8d81262542545c6030a7215f429844ab8c0a12ac25087128cbb1abc32e4a478bfa291a0dbc1b714492a2610181ff0c6f18dc5124a8783fe2892542c8b31162228c510809f05752a0e4d485089503273c2844a7f86020c0c0cd42258616089253cca2d0fba272c48c4a7393960b0a538c397070529be6f4826494db11ec2e34a6394c628a2025c04b005929ae50f8033017129a62a98a5c94cb1f744e7883e8147028c0cd4a638e7a150c3194a5d8a7a14c252cc5d70b9906de0ff81b68ba303dc06485d08a9315242994911830e24424cdc9a90bfe266a058c0b914b602c227dca2309f6143252bca230d92151427d897c948f12945234a4f85be0afa04cc099143d035e51080d5149e035a374c6e90dd52956043895094a7130c515490b9ba2104c6f284388c27175c48546118c2618440ce4a51828a068a418cdbf10620992526c3fd089a28aa525cd77150e35e237cc6f904c512563a6849493ef22ac23d87ac937718e455a864c914326ec51147fb93ee287a27dcac109f518665128c8f0b5e126e64c8cae8497287c5d4824a86a3159411e87fa8383126c0e08a36810709fc0414045869201141a84387944a01044508386878b0f145124311944a12e430c831094931fb43f8819c948f1fc425c8434842300340198a4281c70384071821104fd243e1ca890e8b1b32d42c68c8f193129160ee8a5b03a910862108a209487066c267802c86d70dac51b43798af211721b9ce571cb20dcc1bc4a1b994a19dc65343c3914218e41e1883c94130acc504492f909e0c921bdc35f06f628ac0d0892f1435290611e8e3c8d831b044a3860c924b28ac1d9835086db0db44928a2a947f138c270819c92c325841ec40d1819e29640684a3d80e220e2086ca23021a1afc2864a3b914620e24cdc9cf133528d636b85888c5b28ac3178ab70c5928ce49e8003034128c630389a9133528be30a89cd1335289e0868a230d7e181c50ec9a90a19286e00181a294331ca431a4a17934e266a50ac8a3090108ae4ae822a94270674159872914231d2c31a4a0f8406193a2afc55f144528362bb859894172304504c9cb133522b626f88ad143d042e511810b021214344d38a288abf181c2af4a078b1636023c7c2c9051a0ada300c7830ef605940d144d989b21e3a0c4c6010312289201ac0b3006a02d2502c097126d280e08f85590195280623d824693ff03840718a36929b0e5c5148545129a164a4fec6db0d7110be51683f5085d092e0ef824b12ee2ee24c7c26d1005218626d857f08ee1d7a34fc9570f7621ea297c52f0d3d1ba643086e884c7263c43082628a6f14bc29b456983f2263c430821b06b215a4726443990c210e2357c1f90d5d15ae1ac856a847707e41ac821b047635b212cc35904b112460fc821b0922331a12dc35904b51b2e1ac86ca846707e4119420d83f20832047c21b03f2023a046c1f90119158e10d835903f2158c6db425383f20d6410d82528d17086c0fc83590d1519c60fc821b0ce111560fc821b08a915be10d835903f215ba12fc21b03f20d6412f8d928cb7086c0fc865a8acf07e410d856693f7086c0fc84911981095e0fc821b04ad090e0fc821b0485)))) (q (q (ReplayFast.packedGroup 6 0x6600c808292e30bb41cc8940896b1f9c25a471d918a1c7200ec01d116625c421e45498aea1522430c74910c115ae5be856a86ef0dd41bb827e97130b2433e4b8789920aba51ac28915212666445899893bf28844ff89de848f11bc12340ef8aae28d2002cbd1179e0014077413985120b2415b4135827204d251aca25097628d25c2c4b90f992e0e14d841093f727ec2b54b77944a275c36a8b7695a732bc33c4a6794ce2b4a248cdb31b75091624882449703061c0ff84ea96ff1ef423987b48c630514318465f831e0a7c2c2448d891a197a5a5c07716952df663c89fa96f712fc142458f8aca14dc2c74421896e10825bcca2513ae12ec3708b778ab218da59dcd831675299e2888cae86670abc4fb40e997a203a45e7432d94520ccc533832c96eb08140f0459f87221eb2288c5af192100160028518838f32942888ca6838b32946538a1b038e07142cf47cb8cae393a0f1c1e303c11c762fd871c8f8b35dc6bc87cb0f89221e4438834940f281c59d4b73812e08525b8cd6b16d503e65e880f9179d2dbe66482508497092c32c4b6d98b629ea25ac4a509692dae6c08b3a96d3087c39e44b58bfa12d2536c48d1909198636d8a6c8b831234330442d8b8210b25b3cd591ad52d966b58dbb16c7360459d8da6884b1cf4212424194823a441204b619b76242a5afccc504892d762468c85193109067278e5f0aca09022b3c5670ad52d6e14d880f03460abc5688b598e1e18a252ec6d5126524f672b893d1cb115062e985410b2d1c762ab8a5c89e7011c043871c85af13cc16b4b578a7e18fa389c55515151a360ce868b896e1c4a13ec68b04a61a3413e8d4e96ab1e54553844496a7215c39e4b518d061a325a7c70914312d362fd85fd03392d2e031829b0962110a5a4c84d13c903460688a20968f10f44f24b0f945a0a24587455d944626dc2ae4b45994a19b46534b43956a172a543c1890bfe2a1c0ea4b418312075259fc1ff013e0752466c5530a610cbe45888cc84bf0ccc19788a104bd2cf63918486937f21344df4b3180e21f3227dca23136e151427d4b2f813e205258ac7d9102d1bfe38686fe8b1f0fdc2e0858e916b22d42f940f78e1a1c02064c0c901ee172a49cc1431271145e202851695b31a2c3464a938a6a068a45fc8a31525223656c881a8f8b1f140d146ed83e60762351c1e311191636396858c8b1f06fc21688be8b1b22c41f6c4bb13ae20ea1acc6a30859098e51683ed080a194a130c3ed07e228da125cb150495086e2c68b15165e09820fcc58d162a2cbc376826306b2086c0fc858f1bc126be5978b15135d15a62c68b2f162a1bb42b4468d8b1a1a3211dcb2f162a1bb411d4491962a2cbc24846dd8b1a1b7221dc58d0875023e58a808e8ac7163458a8b2f0dda158a345cb15165e1a2a338cb15165e19c222acb15165e11522b7c58d165e2c54376856e8cb72c5432d4567962a2cbc2b349fb962a2cbc4fd4257962a2cbc12b41df962a077a246cb2f0919108e5978b150845002e597800b18ea323237bc58d165e2c5437686f6837f2cc40df442d966210b259dc58d1b2d2ce65978c7294f72cbc638462f8b1a366227ec72d0c5d0b5e27e82d70721298651683e914f60f8a137c9d9107504fe09f826e857b0adc53082bc95d30b7c04f82b48c4b28ac2a789230c491f5e33387d68a1b04242b9425f8a8e143204dc09b0569094e597858d162a094c3468a4b04bd090659886ad048124f657481af12790d2e574834a966f14f44ed450388f6132428146798cf2091257dc4c915f52cd638a8b0a966728b43f28a829497292c6b14b31966228ac75189d91d492cc675184151d4916366c687e11b1d051e64f858c8283051c0a0466d8cda071c5124b2f98ce06246344b2d87420e0a33dca251922327433d4b2b812e0b3415b442f945a0a2421743e5945a0f941f04b299482393a593c74f0ea2067211cc1ff17710736514823903991a06340856a964b32940e28ca6964707fc0f3808903c12c860c48ac9121918b651587230c5a059c2434b1f85be022c15c4243962a28845dd897704850e161cd8384963b0bcc3a04b1b852e0ad258cc071019d2c5e1258b15972602645ca4ad3990a32645694b1388f622c43da4b11882635ba587c3f505e610bc53d83e894231fb4508435194de0d42548c2c901160aea1f2ca9107c9180e301860503392c3617987929617222c41249838e9a260a584c39705e60e2a56ac3a1070918962128ad50c492c1e16c82c505711dd651286e10ee900fe51481a1046e00fa06fca1f01be2be2582c245195e3312581c3df03ad0916376824484c31bb4130456b8dda15aa128c6ed04a11ade37686b683f71bb40fd42538dda094a345c6ed0d15097e376825e960326a440e49178762245a57fc1fd03a9027604e804700592bf604b8a1e95f722ac2814af9943e00dc37e4af78aa6139257ac15f028e068a579ca2d13521f743044af18776115a183ca2d0fca0c1a577ca2d13e61fbc2de48bd996616342d788bc941f07642288a0e95db28b430a89ef13921422575c2af0a5a11943be4ae986da0dbc0d04a5988e6296233bc6771445296e4eb84b9107526e61cd83970a0124364dc8a5b121922ee51288bb155622da308ca250daa18440ce8553086117de62885f718a52b7638f884908b5216e42d8a2289f3) (q (ReplayFast.packedGroup 6 0xae01e802b0365134e45988b109a60aea196c2370659097e4278dc880d728a4254806b09a2097a60aca230a8a17fc364852501e21f5a4c6c2ed1319304e4eb84b31075304643d807d0ef9185630a8a2c981f28a42a289a702bd271651689f30fde185630a8ae5138930363038c0b934e1822604ca230c0e288c2a286bf0dd50896112819a80cf019c04248a59146272c39687ef10bd188651689cd1149157e254855e82cb15144d3862082ab05540b287aa8abb15745114c0787360e0a602c8a1134e2982199c74706650eae1d583af13fd300e15189cf07c128663858a189803260c214819c97ff06240c382c2962725745894bfd945a17fc4e682c285bb15f416e4bfb894a18ea5fcc5630b4e1be2563ca2b12ba2b1a147c61b051d2fde5278b5e97eb228c22d4bf394462fc635f8a1c97df228c1ea4a3d947a111a1aac8a306a9285e3038a1685d7229c1754a1d943a288a5f6c47d0f51276e2a289da89470acc0ce832709452fae03587fa94271fbc5094a0b80ce1fea428c9a7141514f6303819d0e0a14f44284a0b8fde282a4d8c74713612fa60938141034519b651189b7157a1c1200cc66d00310e9616a83a497cf1d1c57548bd990619ec64f88bc972b28ac4ae8b9494cf161450f4a4f962e1abc6238b6d190a108c5338a228c0b15dc11044358592293a091c6050869045e08b812313c92f964ca86fe97c711a4515451188aa14425eecc9113f52f6e17c82f30c112ed604e819a95df28845dd89770cb52ab617683b307111f9e6a78bb489db1f9c27642d185a2287a54dca23094a13ea41fc8a7107d23b651689cb15dd1c0e0c48aff0e062892050c0a111222bfa137c72d04dd0e961d288ec895f27342578662931b0e644c64349823e1cbc1a4499988ca277249ecbdb14511ffe3a389988bc71ffc578453185662ab216ec8d10a61021e16e840b0bc500b6043802c8fff24f45148a230d7e2a6c516855f0ffe0be43c547ff945a181c51489b70a8a25243ff8506953728a451189b70f160bfc54d8a2a91af396446988d684e709cc2b046c388761b7a306c949137905c60b8816e8b331b0c306455d894a1572103c6bf0a8a16620f9c1f3040d2b263b180f089fb129c27e40a5814a226a321c8c30c8524f649e878b05f22f745168ac913962bcc511493d94562f74516878b05f20bb45148949066a151451148d79cb224f446b80f097c3175c2cb4bdf935211124d0c84b134126fe4eb89be967b0a6c59e81a297bb1e2c1798a2905fe28ac5118bdb936e2a6a5ecc85903c12f5e511853f0b32050c31f4b998a7e2e625eac55715152b6e4a4854506690c1e516860713e60c1a54dca2912922a6a541ca2d0c0e2a064d48bc48a7728a44a4853b11960cd230aca2d0c2a2a02492ca2b023a2492306c8950c192686423829b08ca2b6a3a6ca2d0c0e2a0a09ec463027918364f489a10c1908263a6820897a7119414d4bd18fb21efa523c4e1148d2f361cd838a9047111414d88228d1b06ec3464bcb8d7e288a2f7c5ef05492da6733856495b7125c2ca40a595b61f9c05284950411247e48e891f16d12e764db8b9c8937126c5af454b85662862299c54b0a652f261dd838081370b7c04d4bc7919e27d25e2c50915ce141a262ccaf04a104c609884c481df28944eb80ee971f104c5c74bc3897618e2599ca2d13e62cca121ca1f1752090a5e0c1e716e6025c0c48a0e977f36143174bbd8d0216bc5114bb7944619c42d786808f0b1c543c24bb59ac6162c5a84bb3858a0b6c15d46199906186241fc4bb107d179e14d85e70549229630a86088be722944ea86e30be52ec617a838296cb355c5b24431895e10c258cc83f15a220f20b5c16b16322dda5c3c1f716e91ebe15787ae93ef288436d87471442137c45589f708f62e1a5d7c8a1135229825d6ca250daa17e42ef44f1944211ec45883670f4213c454a42a189e60a823e0c8b10f812d264db88f493a31cb445889d08cf327fc05d45118cf2144412243678db616042c18a9506cd23d62538b4889ff13fc47a89e49137226c3008824975737440514b7581122dd257dca210db622ac57d4a4f8116293a5d3c4391add02160c680848f5f11cc3d745df944a153433385de8f7f21343df4ba5855e203c239887a9747050c0d148518b062142555caab08612e863928610973f069c14f4b9d833a1d0c29e84c4973707dc0f381e0973317e43eb863e972f1a6c31f41d18b06067423c86d503a1190e3868a1889fb17e43eb864284ab28ac4e584fc837f06fc12a4b959456156459c47238e462b1a064c0c90345177e2188aab0f3514665e88519179d17762ee85df14712e4e56889be86730d0419c83e096eb079c5ba4b9183be19625c7cd6f171b361455f4b8b92d61e825bec73d127502ee05d80b50dfa12a433e4b399456275c3968ac6961737046ea4ab390f602f43be4aa389c22662519c88b1616208e55388229083213442046dd9cae28cc72c4095812a2a8a35bc0610c2e2aca108c011001e084212dc6b704b507ee0fd825a8d971adc365424983f61b2a0dfc1bf049118be31786dc964718bc6d64abf8c5e36aa119c233167102360468b3884a3332c1284a7b98ba29ea543c607150d1bfe3ed86fe93fb061c591443780f62afa1d0c3a107360e6421b83d293f3137c4fe485380ee27e2041c1fd10a5) (ReplayFast.packedGroup 6 0x27fa087c187144631e430c406b83d210aa01fc2030daa0762011c39b076a0e22010c29b0e3e1f645fa401b82661a8404c86970d4e00845158023145a006c0d384db09c602bc0408a21143e079c00f8a25139e00fc01180990036069c27184db1442287c0f3801f144a1aac3c78614807f28a44c685ab117621ec0b18a22803f114c4c7401b80461a8435581a9144a006c30a8115005a288a00dc13314520084515898d0b56008c51681a9003e1a8434480990d2e1a9c50f81ef02aa287c1648a2905da0e6408789d9003608dc01f806b07f21fec1d5838882ab28944e78a2109e211ec45884bb0e4a1fd42e588450c72288c4a581550fad06a60118021003e1a8434480990d5606a426f84e11442287c16481d3005a288a0e9ca1f145628a41cc82ed021e276400d8237065a01ac1fd83f90ff60eac1c441a98046008451586a10d56288c0d48a1f03ce026426b8a2108a62a5c085898e835300b4514839905da0e0a085c03112a2031437e402d87da28b2011c0230132287c4fe8a2109be2a72011c099004602642718a9d143d008e01184e1153a287a011c02d144a008c35080990d4e287c085819d0e4a1c2c5088a9c82c71e94157410b94d2288a06fc415139e10ca016c02114560bfc51483990705008e50f802114560bfc01189fd030e1034510843309b6135c3828a290512131a011c09901be0084515848502661a8404c86970d4e00b40108a2b05fe0fcc011402d945216ac45d802d1539037e51084df153900b60108a2b05fe28a41fa801f07320cb40d785ab11461d1c5d24023944a008451582ff02661a8404c86970d4e22ec54e825d09c2138c3a38705174a008c2598031005a11f451183450cd22e82011c8bb144a2e94259802303ee288c00086690c21008e45d8ba500c610cc20a83751445008604c8a1f004228b454e8021145a287c09986a10d2e1a9c26f84e109c628844fe8a25078a12cc38e802300422c345164023804628a201bca491375008e4eb855912ba2d4c49d402181be28a4011803705e60e64010818f0a1a042408f8331066e08aa010c099143e079c01b80df1452008c35086890d4e1aac08587170462288c0b181a7153a00842708a1282c709a40cd81f703a60784263807103522dda085ca2905e60fd41cc89cb0656288c2a38a311002287206fc037143e026454e86a10d56214451140378d421aac01b89cb0046287c35080990d5623b45548802806f28a446087b5087d008e1cc827480431554187401f8132287c01b81e715f222b41648a23004212a4011801f01be288435086890d5625ec54e8a8d051a09b451681ad02162a540b1864112510fb638289a7087d0dd645b87a5101d04ce1ba8a2b02660e64556432d821e0cb2099c13314520fb451286ab0c2a0dd4515847e8267207c1ba8a2b08fd04c60998130903f1f7451647b5934e288a399c9490ea10fb61f68a23030e28b41ba8a2b0d561a844b88a29134e1f745e243ed81321ccc50f437581320dd41f681870e66287a38ec2f90e8624d451443ed8e3a289426d84d70d4203bc458819d0e520fb238ec81f143e289435383751442288c514871d0f6a06440c7872d06fa2e1c185800112be28fc14f88bf15d20d1452d80810339207e40f837490e71ef4165481f85e60e641c147b594422dd450f44ef861a0a7a1baca2d06ea28a41cc8275145a1a8435589cb09dd0dd651688c10d421aac5168a23134e10fa192c37503920c92236c7bd10e5117e45883d88173207c25480b2816f287c05b80b908ce2952060c45f08da03023b3c99511311d464ed8a28819f09e413b80ce899b062452243dd91222432056c2f911821e4c514407d80fa220c1b5407d80fa1fbc45187670ea2016c02c888512d602040568a2112ba228c3f7888501321cb43da87a90f7a1edc1ee82f90f16133445281a287bb272c3f789a3105a1e2c38183dc9347133445281a28ecf21c41b543dd87ba16f22c1c479090101f6271858308ba27cc3f784e313461d4439688a30ece01f44ae87b48b07016c02b85828ebf15fc3af4b93896621344e787dd17262992196ca29034213441964b858ec6164a181c3030701122e4128117091510d61448434969f11ec4ae82f0936322ac4d849d9943e09fc5f581a0882b10544ec8a2a95bf01e403b89770a322882555c2f305fe28ac49e8a2294eb22cc13b83448fab11f423d87d5019d0a660388bee846708cc628808d041a30b453a8c5282db1f8414c416b82da05aa288c51114452a8e3ef8aa2848b095c1224a4f85be22cc396834484af095c527453180b214c250cc25717ed1ebe03987ae8a97017c2a5436786ce28824c9c7470569134e45184d28abf264c2af416582ca28a216ec61b05b926ee4618a188fff1f643ff45f58fbe2e12283c7db169d10ce516843307c110fe51685f515be141a1d2c9bb14490a4621f8a2c80cf0a44033428f8b020a3a0f7c1ef0749193e5128aab0c9d16664a7859892f31fa45e3468b8fbe1a2a172c2d105c9097e12f8dc6837322240dc495588ce02ca3b7c53917e116ae4ae85ab14550f8e0c488a112f20f8a293ca291182269c3b742a38546149a051c0a30b4e37420dec95503792f165168bc50a0e28ac17c846893030624151898107c117462e881a2982f05440d1403d978a28b201cc9cb1085009e01c80270365))) (q (ReplayFast.packedGroup 6 0x46c35f8a2282371814511407f831a15dc03f82230cfe1814511407f8aee02bc14783970736026439681430fba06344e581b314420b2c4598877115e28d44bc859900fe26543cc85ed020e044421b8b19109a268433f85c280ff166448a829b107a04440ce807f0efa0abc3418121023626740c08390859720e442f8111132a2dfc3d141818d9a0602147c0af05e60e0a138c7bd055e0a6c34189a91445020641c8081022206720c6c0af05e60e641c1417b859a0ae20a1c8d11396050c3ee8a3114450516073882682872344057872d139602644b989e913de27cc35286950d0e261c54e8143130e27cc4f789e911a2186c0d682f307060e641cd85331342121c01c883d144222cc03880d70bd20ae4055829f0139050e4ae855505e224ec2e78473028a05ec1a784bf116620f415c82d1091502be29d872d1396050c4c382711072044442f8039031a27cc34386950d4a27bc4f489731452230404c828f059a01a44ae80af0e1a1e7c30e871b123a0b2c0798101165a2772165c4730f562f245bd428f9452053c38a8995033a1e7c03f88e8815f2a540ce8a21015e020445b87a884e306340a189f3130e25cc5148099116622c45108a3505720b44166814f0e2a16ec4b683d2831b2524514414394521f7446089cb142e288a077c213116628f204dcbbd17b901a61ed82b680cf019c0d5899500d2204414a85851166026c51084f50bd5026e0348811052a161445987dd13961cb4138885f14460a3c2398a9280d3204414a80670b0a22cc00981ab015e0acc3ee801500d2204404c82950b0a22cc0a1861b01de06342f580710c4612a43b740699442026c396874515ae2654527803907921ed44a9884b108e288c35e80688287019c0d5899480cf019c26d8a210102204414a80150026161404d88b30901045e51186bf0a7e18fc0a1859a80cf1f740d5864310220a5403388b314cd019e4f086950d4a25cc0d582b310220a5403387dd0a0e06742f5811714460b2c17987f30bc6288427a83c485970a3c29a82ca8c8728a4321819d082e288a034c53917aa01a40428a24878b0f1417849e183560acc3ee89cb1462288a408c1ab09c60acc3ee89f3139628c4511406793c2228c39689e10356138c15987ef09be28840338a25145e204401c49e181320034009898e89ef13dc27a87a893b70abc3c041d192ba07423b7c76f1445276610081e09363182c26c44898fb61222466c3b315a9216e51687dd139e0a42429c4df13e626c22a5c0610752152a195c6130aee1afc11081a308ca0c642ca854707360caa3d2c8cd14591bfe1cc8388800b1a044fd885b0009149e51489a71182149c0d18acd10a519ce50f86731415053e46186ff029e27d2084ca23136e04242a3871512921e92073c0e70f51268e3a38ba48ebf1d7c51244fb9446129c27d473f944a17e436b873e932f1ef45594683822e2c62196c3b306590d860ce853906c10fae51685ff0fba27820ccc2ff07d5065e5b58b3b14961a0a0caca250dc2154c10b41818332065c0ca81810baa1af4003497b85a2265a4b8c9cb18190b2e15782cb12ba11cc390495b811a2c5c35742f785ee1e4a210c42114410c1e516830715ce2cca4accab9156a2962494c05b00ae25242318b84923f1b2435f81da923710544e5843292270b7c04f8289057d19de03d867691db28b43ee874c867b0cf42b048cd85fe13e245ac6db13e2274c4ad88b48a2711ec37085129177273c5e148b985f209d41cc8a2911822f8a139c415139e09ca45bc2cd163d21ce61f85db103d173663c88bc8a032bd428044a3828a04ec2e6427988fa09e41a243bf94562aec25141f580e20efa068ca2110e62fb406841e383ea078a456c8231445229659b8a2891331cb44ae8aca8da71cb451d46cf8d9e1b4c5258d6e91232804510488598f222f2391ca2b13ae1c8c28646b592ba1ad232ccb170cb1144e25d88b10a2521ce02682df01a1197e16f865e908b28940c3410f997a043c5af481f988e2db2400c251021d1fee1da83808173209444b80b88f6b1cb44ac87aa840307c41008a368f4b2a64514478f88f622e44b183448eeb228c39288388ebf1b8425d86368e6b3274659471d8a720dfa350c54d15611a5e6b1858b16e11a26516818709f1190639e891a848f288439e891f048d1866238887281cf039c3d9461187620e022f7c4bb114e0c52286c1a30fae12cc331440b9142102a285c6d7122513e6516840d0865125651186070a4500de0ce8495006d13c62a2859c898f31e42884005964a001221fc47b15f510ae1da8388881710544e78652848b31e42ed824487f30bec2f743ed8db60ffc2e743c5876a0e021bbc9490a150da635f863c86c7288c35f855c81c7038c1b1836913fd032627c80c886eb133c22843618fa6233219bc54517090cc60f481e083432d140d0432d85da0e2218fc397063d0aee45988ab05750bae3a7835484d310544e583e4846f0a2439a41a18b5e286c5128003164a0682118c057092a1d7a0f7c5d708d617320e9c46f0bae0a12043c201076e021a0d9c8b10e5a217c41c82af096e265458941a98312061c3ba4163945a10544eb8653030e2892049c4b3109a2112025c0930066012a0aac4bb13ae0baa01dca2d081628b40c38652805300a401d81b28267288423d88b10dc212ec1b0411586ee) (q (ReplayFast.packedGroup 6 0x1a5664c85608d0f259433b456d8fb21112299c94914c6184c4cc81a2890f1c9c073445f83a62cf21e8c013001e0bda1bbc3bb07010d361fa8a60809b11f402642e586ee28a211bca91104907762bb8a5c80bf1a1c3a287250fea018402f82370e4a1fd434387450d2a288404f8a1f069a22841e783d107ea288c2ff88f50e120b944318b81175a0772172c2af07b20b943c0434d943e1fd439286951442027c4e786870e8a018402f845f0fea273c3928a1f05920a24269806114560bfc48886951442027c3a28a230bfe121c1ec85df0f761ee437186d1007e0d3443144878fea1c9416487450ada0ed422b445f8e1214cc4c5897508be218c5c086bc88bf2e4c34a8a21055e0f643574237944a1c24299897f131626144ba82370d8211ec243845f0f1e1a7c511822f05ae227415246c19442287c51286cc846f1b045108a1f14560bfc2068187046e288c47a82af0d5e0f62366c9fd030e2cfc51186058d7e1812360c45f0f7a0cba35ec03f0f36288a357c8b3055e027c51582ff0bda1e0c412802309ae0a6a34ac8b112091a1e0308a2b05fe29c231ac00f02e604122b6c4b10bba05120edcd590ad9052e10181da80c3016c030863502961c9c46786868c6b0ea439388cf0e8a18d21e5c9cd07951a1e02f85328d070224454467f85e624d233ec739145919463858700886f288423d84371121023e4bb808f07c213144008c9916ea30b42b94615945a0ea430a40918122263a326cb910b8118765c6861d149635aa321c9f91441179e36486bf03ad07362a3854514520fd40e645818b022bda1a5c8fd069515562aa8b6d14f629dc32c45dd91660ae22e3c4bb0c99170e04f820503a9158663c8a23160a170c2d78c910b8112c6451814487c32db44c881de879b12c4420434792922172026c04d0b8d0d0642585dd0bcd07ee4a481fa817f0be430880bf068e289425c8743034e0be44608a2d07020d041a38a250f8602fc1e6818f053e12e445f85830e850f364608a2d017e2424462890111860be41f083e709722bf43a181d1079a11e410183a2868f230451682f90f8602fc0388909120210340c38381068e190c3a184790746080c32885608ce71b2431e465d8b3a19ea326c8b1107502fe17c80bf0701162632c85c083f7118c0fd44338e2a222c3c143398fe21b4a05fc8c1145a02fc19c82970cba1c541d889071212240c462890115c61f045108839107a22cc44f88af109a212c2198a1f011617b2219c58911820be41a084330ca622845168339052e1c5440e84a5144516263a1899508f2135c43d8b5b0b12236c4a385dd036a0b5c511458988c60f4a05fc1890762230451689071212240c4808187031e288c51285890c9a02fc3708669144219dc57e883b118228b445988bf04ba139c58d829f0cfa069c33946779146268a339c4a50e85197632e88b30ce622c451084e7059a287a339c8a30cbb241c481883a8c8701c425b84b9144228940ff81870ac105c61d9817089eb105420684f48c5f2f940ce449b94da126a211ca2109be108a0efc1df16da29ec53b8b908c4705a443941818b361674358867b0301023e0b4808e8c3b361c55f461b9b0e2c8a2facd870c5d17ae6c28b22887310e436745e9887235c2209c4130d9d094665882508b8732c45af42338466321a2ddc2331911002e119800a811b0234643459d811a32222cdc08d001515ce4d78c848aab2c5c32e454b962e1aba0efc1df0cb914d61cd83b50715007e044801e82d72de40b543c592920f12147c077051d131e436897a84af095c2634015802a19ca1b0cb4d06c114ce03087668a23095c28845318e8e2a8a03fc8d100fd141e3f6877489ef26cc360402180f600820b1c9cb02c508c63998a28845708ac515405980b208c227acc0d1459135e03187ae893f1f7c24f40b18162287a24bc05b0a9509e61da827889170ed453a44558bfa17d221fc0730ced10de26480c8884710fc51043db88ca1ddc3b98822879328845dd897708450f162a2873d0e2a26dc47843378aee184c27842f18e961fb44dd42cb84f61112147c6130a7e1672111c2f90e62088a138cbfd1455088e3e18a2a83f71afc19b41b398f21f420c6c1e708a104464ad8cbd022232240fd8b6f18f222f20c0cb6f03f505a60ef86ae8287289464785af0e69048625d89d71261046e2fc805d0afa14e429841118016322435840d18e5a00e2057c5810db62d3a04dc45501350266510820b01a102061da83b30651005e00b8a1e80ff15541154067872228e44a987b2802f25740a180af05e61cb44e587dd051e0e5c1cd807f02422884578811b010222cc43b8a3512f20444057828f1396019c39682f3028602643ee807f0242288400b8af10236020443b88b30b3225e4457839b031a047c2bb81b3176a0ae405580d700e22c645e589a0822304441cb8a2101321f7457880811166166444f88af07360bcc426829b10960abc4cb8465092e26544c987990702124c0728223008e05a40d9829e822320f4088899504e20602111c0d31586084a040c839010205120d9ca3f072e0e6c1798099146a09c40c089951326041c1ef8a270ae5060648a8c1105360674088883c810304444ca401793961cb405782f302861f7403f81211442000400b8a3f0b0a22cc0408a4e8243135c458899510722f2427b411b831a) (ReplayFast.packedGroup 6 0x288404580710972035c4ca80ab035a2ed21a8c1bf10660d441e54237944a275c3968137046e22cc58d85ed137e2baa11bc6bf0e5a28944eb857d046e193209bc6bf144a17e429f8769026e1a4c560464d8c9a1eca073caeb10aa008c073457d8e5a28944eb85f90afa15fc34981bb0e4e304c1578145102e21ac21546a58d4a11543b146f5855e26843be8b1908c620ba27ac359037d0fde7198a2909ea23dc2b283cb037e0fdc37984f707fa3912378ce3909e91aee01286ba8dcf14e44ca46bb945228ac1d984568d67358c2c586d88d6328ac516847e8d5b0c540d146798e4a241208bcbd7153e045a132cdd104c9195e37d8e5c8b37195c37845738cae394227bca410de113d65208e5089df37046eb44e59b7e1b9a271cdbf1bad131e2cd86b28017002c359446d8b361ac2234c00b0d6110c674786f4884b3a3c35643599d1e0d62203ce910de90f3674886ac87973a441ac42d585aa288a1a5c03d0e750d0617c8424866f10541a5428f8d7e0cda015c0630055024642383408027004c04841fb80f60a3a02bc05703f50e361e58a2a802b004c00a437d880e288a116c287045901fe03f8a2a804301d4010405989c601621bbc5550ae50a2e0f3801e80cb0a2c032436385da0ecc1c6434994561034177892506262502139ca25079a0d2421842378a7e04dc56041579442112406b847d149d053e15280b8808b10ec372402d9a9e1392012c025005a0bcc1768a2d1456181c53c402d804a0114516860714f20be40ab802c821311b44074045804a0bfc49e8a2a804b0094510810906ee0112084c4691455035638288a4808b1cb44ae8045014f22c41a24085958203c45d1406f91621ec2012c02d0116082c4db814f06fa1c540378a2d0c0e1f7453c8a2b0766047446686ff0cf222e42348303070a2bcc53f898f114a1e7c13981ab1692009402280850fe60fec31740859166131c414823680df00b4045820b029e03541be84ef05fe0114185806f010a28ac05385e30901035601680d5029e13dc1be808b0e5a04244af829f149e16144c988a306ee1ea206ac4691455029e45988b109a6029c06a414f829e28b42a286bf125200b43038a790cda055e51587dd0a8a26dc27a8156829f1aec0a783628d7728ac23f43638a8a1afc494860312920d8a2eec8a30bb91a5e078812717ae068a33cca2d0fba181c4db89f3178918d6475863c87f71d2418d82af07f5151e51689cf11d913f63a382bc805b28945ca802d144a17e453c847e805b28ac1d98a250bf200b451689cf15e60be41c0402d945611fa015c07909f9009e516860700590066512802700560062230c4b9107104260c58108820304042c8434d945a0a241a643fb88c21dfa082c1ad020a151c16ac9a912f22af40ce406b872a0fec16a806a871b0e5c1c6453d872e0e6c29e41f383e62f6200cc0190929179672c89b511aa0aaa075c36501d61b721b1c55d15920d8a2e2c00b0d6231e411940078d76001a257c7d7095d0c3618686348b7f20c42dbcd4f1ac6162c5c745ad855e179229ec88b17cd13966ab8696895b27ac256443f97522eda0e3c1c70d01101e35f807300f62e621afcd63174e1d2a1a3cc990bb629b219acd591ad6281a07ec58b15b103ee07e80fa82eb329c21f8ca482e3018c03987c482df01e403d87c482af25240ab8a2a82b70a6c3194157868e0cd41af82ed1249011627b8a2d008a1fd43fb853c808b011435f85450aee16b4560404588f613dc3bb8a1f1442022c23e85c5041601b427b8737145a28ac08e83b302e205bc2df85b708f205d4272815705f228ac27a862f0ece01120abca1f1456083c04580450712101c1cf815b02ae19e23bbca2d118225c23b3c1ab14fd1cee5158a2d0a121cec20a80448e97162c5c647078e0a216a29ec5bf08f214f22e2c4f7145a28944e786070b8a16fc23c84730bbe1604188850d0752265438287070a791bfe1d982ed0dfd0d8e4db86bf0a8a0d8c093874a8d9f28942d78c8f14da32645698c790b8113de27b842d08fe1d9a27bc6bf0a8a252436744ad911e13da091c4ad0942048a3bac59d110a2002218c669086100165d48659143e1704002476f827e20ca0b7c3b302dd1d9e49e8a2a8e971d0c1e2433993ae12e419c4633894a1f7c4f2415f8c66057c5f4428384f612cc141464d98260aba2f8cc2d0be219321fac2ef07e91ce651689cb15e51cd651688c1075225c2399c1971b4d0f8662383e08e4f28944eb87688e3720d43274631928a165209bc1370c611c0651689a90c0e1f744e58a79052228a417c87408c3b324430e453785d210442874109821204120bbc1690cba09440bb8c2d0ae614da369c60713e62142367c5ad14190946536825087eb0a241fa89108c372dac30d46958fba2f7a293ca290e2a2e72128cc911932149c12845e98bb6158209fcd570bd1036e5d78a6107ea04fa05ec0db017a165230eca6d0d291236536848c8a0b2eec2828bb88bd317a430e46cd8a7e2b02360ca2d13c62a0a29bcc91193209442ed852798f21702223c2f9180910b61798934848b10b47338536838b01cc03b807b0a4d03a65dd81df18f2320c64c8a231442091456980dd81d20712036ca2100da037422346518e8a1942212c2f305fe109451445a58bae169235ec58b16a1125e3a58709092d1abe0d1870f1159))))) (q (q (q (ReplayFast.packedGroup 6 0xcb448a837d0a7a205c20a8272800300e43ec8019023200e40128a2905e6044c510808b00860064216888b0bc61afc05580391146009451482f302261d1c44585e30d7e00643968a21155e27ac4f88001001a069c0078011176a25741d3838308ce1ecc19082d70c0618fc29c853f033a127c29e4001807227cc0128a2905e61f640898043085a1d1c4458001022e00e44f889eb1146009451482f30fb2044c0218019085a1d1c2f186bf0e5a1054137841110be01c4425884700ce0bec04c80db0d361b3404740db8072009451482f300862ebc1c180db0a7902ae3ff8531002e02ac39688a30fb2105442f8605011d02ae09a800d001e00440238bb5074e02aa09ac2f30fb21d1c4458001022d046651689f31505045e1f2865305260a7c1c1831d06190266158895d0131036e337889c80032c3c35f82f30312062c0b98383053e000448a8baf01b6111425281158ec6045a089c025163a28a2021c039003228943ec872d1146275c049802514520bcc2f1804311161d1c1be80e6811f1d1c445872d1146039a021c025163a28a200cc025145228ac17683b3144200e43ec81130232047400c8a2b08fd00665168b33022a27cc4d484150612271c1a589250e5e0d7413f89a9023a2884105802514521bfc2f186bf01160bb401c88a30e8e1664047847d00861ec426887bd035e006429f831a811f1afc1d987d90aee11240fa8bcd011d046601c8a25022a28ac23f4115945a27cc2a341139456062430385f9145a289420683490ca504361528a64820b264440f40e19b7605c45b140bd9c720fda01cc0390d76178c3e040ab88ce0c843b1830480db22c4470844a8073178c510808b0d7601b4516860713962bcc476870113520be446889ef13d20e0c45c839b0d7e02ac01c85ed0d521aac047810d0c66265201cc6bb00da28b430389cb15e623b445c82f907060e6c3ee86bf0e5a27a44f788b30072023c35440ab80da28b430386bb13962bcc47688b90d7e0be41c18701073627a44f787dd0e5a2884045825d0072204c403880d011e0f4c2c38bf2811f268429f83f9158101b6510808b011e1aec0128a2905e62c7421686bf017a01b40308017153a0e0c1cd80e11166177415a85ed01560f7c082874902190386510808b13521f740128a2905e60e0c1ca838f0d76272c303808f0e5a082c41d803900e2213c07083d707be0f3c23f849d0a1e257422b81130232189c0ab83b904fe0a7c4c289ff064a069c5fd8a0881c328840458a9d056e225c2c282e317661aec39689cb107601c43ee80391352009451482f307060e5458e839b071e005c303808f085a1afc086874912be055c07089ff022a0984202892f0392125447f863a821b1f744d488f50c0e1afc575810d0a7e04d416e82d4821b1afc2bf80c1022e111206bc85f028a1e8c48a842a80db358c0128a29163a162c6a78bbb02d2023c2168c2d03be167423680bd0cba1b2c36c82f31442022c7338ddd1c660d346cf8db30b4e10ec36f86e907060e3c1ca80d708ae0ee403688b30bba0b14055818b04c607ca036c0251cce023c5108a29163a1aec21680bd177630b40ef81690cba0bcc1a685a71bba38cc0458db31ac6162c6a7859d08da1b2c36c8d9f08761b7c374838301ae11fc72284570fc21cb4105897704f201b45d4824302ee16dc4198a6f16521bcc20381bf0796159472f8e5706f60c4c0b1885e81af28a41ca838f011636cc179834d1b3e32446ee8e330b0a2ecc53082e30626070463c8e571906326426285b7106629bc27b8407037e0f2c2b28e5f165221141548e44817b00945148b1d05e6288404586bb0d7e02f4030801702362a741c1839b073211544ca813d033902f635d89d70bf200945148b1d05e61cb4510808b011e0d341c1839b017a22cc2ee8b1b056a17b414a829306fa04dc06b883d053611941e980ab1012202c086830c817b009451482f30706023c1a68a2101161aec4eb8b1d0e5a20ec52d864b0d7e17e41be863f0dce04da055c293052a2884045829f176a011c05580d2811f1aec5bc8a250d7600945148a21011602f42a382f3163a2a741c1839b07321afc047899b00c2005c08d8455132a04f4159408f804a02f451285471442022c54e8a29163a0bcc1c186bb175a04dc04788b30bba0ad414a829301ae2dda047c025145202f45128547163a178c35d8a2101162a74179838307322eb409b874515ae377471985a71b66367c6b1858b1a9e323c2d78bbb02d2131c61681df0b3a050c36586d908761b7c37486bf07361cb47338a5b182626543b185570a722a2c5d4859301e2023c3a9829b089a068c2db8629106623e40b5413d8ec604f409b416b94de391427b8240826f0e6c3968915026e22cc2ee8b1b0bda15c44df8794826f1cb460989d714be14b43f08897056d02f635d8a2513ae17e40128a290e5a115c1da83b3017a1f744d489ef13d22f6c3a08383180e0e6409b89790d4a1afc08d89a10fba2e4c37a8b190972265205ec0251452115c35d8a21011602f4459816a817b28940128a29145a10b458e8af10d7628840458457076a0ecc1798c07046e1d143528ddd1c66169c6d98a9d1b3e358c2c58d4f191e16bc5dd8169098e30b40ef859d02861b2c36c843b0dbe1ba435f8e450e5a399c1a28c13017a11345d486ef011e101c2db835081af) (q (ReplayFast.packedGroup 6 0x3c5168703148a0ecc4e78a25030a0e0417c82ed14fe28a40d3855d0a7618ba298caf305f20e0227bcbab09ed14be516860f0fee1822230c41908c114b649186a0884b358c2f488e70849148e34c874c8a170bcc53840118b360042281c2ff07620e021e5c407079606fa27bc259022f2ca427b8116893b358c5d3849c89eb1fac3f481d089cb29bc5b18502880b1bbc202444b9b7620cc374890b17560b8e37882e2880b101453784e5037d10962c58b62822f1064212811685c70d6427a8e4507fa0b8a1c5cc910716112a284cb6106b1140e6dd890b047a0d6227ac59b09e90d663e586f3080a06fc1ac8419085606b446344e589ca0d6227ac405083213d2277ce5b035a195a272cb29083106b60d68e3288d3035c23444d18b7611a206bc0d70b750f861f085ba898f12342b044c38b4e20ca25ec5db17f112be63c82c0886f28844588436815f02bc34644a190be305a24fc8a3113112762c583d688b3358c5b38458817b0bc405e41c796c609046bc816f038d05663758be900320562248c1971b75076e0ed87328793169c1e4447f970609ea120cd63048111b633a892d036911064db844104f511861ff88c7037e396c12244598b16186a225c58b06ed11263eb81a30a9a198a218ca6f079b08f43778407086206fa008c419079a00421e5c3cb118e10aa21dcdb307ed10c659482fb88320f2a11dc5110136356411d401380c60bea006c00d0025035e2a580d702e10f86311816907c107e60fc8e3b0ad110ae7308b68884b397c21243cd9cbe0f3220cce5f16d1104671d8e4a880f399c20344059cce10c21ffce670a5d0fe65df84e487ef17d427243e5887613921ebcbbf0dbd0f262fa86e4828f29b40a34197832e36a21bbcb6b1b5109f617c838281fb09f407e43218642288a17ec2fd14550c162fc830485430a845154329865228aa137c26f14590c364eb830c85ab0b5451641298252288a020c0411441016e1e48a21177625dc1bb405780b6015a1e9c25b0d650f3e3e4883487871f6458d439187222e7c15143918b52288c01088050fae11644348644871b0bb43a04291945a1fd446482908717358c2b586bc86f7182c2a4435d945a17fc6054351945a26a42ff815481ef1d3c07b434d92b21a840d1434b945a273c2ff83248693289464785af15b10ca603e8328867b28b44d3870505850cee4e7872d12ba23042ac81730c810cde51688c114e50c9651683250b7903760ab8251098a037432d4335825a154c2e8409f813e10f2196c4170e690c96572850885430acc15043218a8624e4291431d8b4e242a17dc0790bfe0bea186c5f90cce154428542ef85de103411f82ca86171b241104309944a12cc33483a483330fbc2018198860b275c2ac86d50a190bf64ae872d0c4a153c17c891b158d0bee2ac86e1095d0b8e2618a2885bb0eb41c7838a835b06b471842c7892213ba15fc8b305be0512136c26d058e0afa16dc8b10fea19e20dcca25139e0ea40dc86ac85b322ec51242d585e62982158c2db05610b3e3f789cf107d06560ca8a248583023423642a18542067215ac09f05be10f2158c2c1057d0a86394838c819f0a64067429587fe18c451c41958c2e0652130cc3f04c109fe4ac881684e725640d1426f934a1c1a130cc2d0bb61622120c3351b4d08de4ae8559074508ce4ae85c88417272432a41f59c7615ca07ecd6301f907ce2818a20837301e40318a25139e0ea4259812f15a20f0a0d7c2db09cd06b61fe8a528323168443d418b8ab2257423d86e1074505de199854d074505ce239825d090105c62a58872825319a4094863a82ab28b44e7815482d728b44e78af282af16ec33d41558fba142209ec233028504264588108826f0cec19e413585a603c208cc4a912f9045e1ac81be822b16dc419411383ca1bb2082c18315fd04064e78460804b1f640124041914e0102012c9d7004903ce250863a81cf1b1416983910371036e10f81a281af04142aa40bd8c162142055c7ed02a902663978336812720d41d2408f8a721a5a045c2d9059d003e000808f001e2de4045408f830e2432045c47f1455010e4a580ed0b2100e6392896a801f00e400783bb07020bcc49e4039801e28ac242402d90921062012c72d1146024a007c0430002288404482050e5a0ab441681d9077a06240c886c9144a022c4eb808f127a0bcc00787d911461d1c06b400f8b4e36cc5dd8001144212f461681df011220b40878cbd02d216741028c79117a2dbc6b18ba700860ab40c883bd144a076436481890116023c0168039106624f417981110d66009436f81e90f1a377454e8a6f1b3e257c11e8da71b76242c733847f07020e0c72283b9026e1f2c3a487450de60264719800f1c720f7c47b8e4b1766163c1b98e5a8133157417e8b38811f275c39682a109e61f64185895f0e8e12c2045c66716ad010e23f8a2a8073162c2f540258b162efa00cc0f3020100461e581be801f38cc05e4001800200e400788531459003e0128a290072000445387470bc6003c42986b10c321cb426f87ff161e2184445868b0fb22d2c357842d13e227ac35f87d9002214fc35f884b108e019c17d866f172e2b02008ca330e12180c08a400f8bc60bcc4538a250bf21b5c3a38b1d1116003c396873f0e4e039a007c7d9144a2c7417987470dae17e44538a2b0766) (ReplayFast.packedGroup 6 0x6f63b081bc811327f4044420580ee01cc4a48205145a0bcc0c384f905f90816276888b0e2a0f14104874283fb079c10a803f0fc5037e512854d0ebe1b8425d878701bd048e5248123006d07b62328be083bf222c2b641838936239a0b4c6c302d105b64db888b0e2a2f420b4c115086104f665e8b6f18f204f20b2c6e1126502263028089102905665378dbb1652242c230415591c6105448d82ca823b1efc4ed4113977230fc30e8a19139e12ec0998bcf15be147c41b40fb88fe1112012c8a30e8e222c012872d12ba2dfc42a40f5896a1b8445387d913ae238c05587d303a502663008a32811b1b44200404f8fc6075a023c66710c6283a017c5ef060900a62c58b62803b079c3c983d108a20bd4267401996f22884512866909660c240f684cc801f188c61f8c2d0bb62e445ae40018002003c51689a9012e1c0c0ac8047144a000404b890d030a07f40ec86c9001e28b43818113003a26a404682cd044603d43ee826712fa148430486eb09521054027800f145a011c5128001012e0234111870313522a3c07a87dd0c1210540fe81d912fa12a436482670dd61484166815510ea21fc0778a2b03060ecc08e820513560e14108802f14d626e4280847d0052006404c87b0809f2cac0bd8a791456060c1d9811d040a1f0c180838509e600bc535816d0a022884014851f009e03ec14e41598fba2f1207ac00f145a000404b808d04461c0c514838d0e7228aa046c001012e003c5168703011a29e451583b30f86115c17c8ada811b003c516808d0fca011c5128001012e28a422b83b314560ed40aa800f145a1c0c0fe81d9135221d443f89cb0e5a051420e80f4811b003c5168155003a011c5128001012e28a422b83b3145625e472283b9076a38cc6b18a8f185a08342578cbd1a9e09242c586d918f202340fe81d903d21c0c0898d9f1bba36cc2d387390d8623440ac8a211776077c33d8b6f0b6e20cc53780a106e60b140d741598e5a029c23b806c82ab011c5128001012e07f40ec86c9151e003c516870313520eec578878b070a28a417c8751181e099c2ae870d0fa61a5a0a0c833015329bc050c6e9022d011e023800f145a17fc050800f145a17fc0b582f90f85028653c8a2a8103138c27b4047801e28b42ff8a29008e0e5c1b18a2b04ea1ce2025c3390081011e7198a2918f2003c51685ff003a26a46cf8001197a353c5788d630b16011c6ee8db31726169c025800f145a273c2ff8a2913521f745ed87c2809728ac722858d14422eec341835702d2218c616808d0582077c12488bd0db22dbc36185b70dd220cc0258a6f0bee0d644858dbb16c6239c12184c680973914515844d09821012023c00f145a17fc4d4804702aa05ac441845500821f0c515404785f20bb4138404180fa0aca00ec00f145a00040408a2b0766025c3818041134e00745128a8f08a21b2422b838105f2057a00ec041003a025c0408a2b0766003c4018381051a0b5a020ca29010228ac1d98456803b020451580471442003c5168001012e1c0c00e8a8f0dfe28145128a2904061fbc45389cf097604144418386803b003c5168001012e1c0c0408a2b0766011c510804106c60e042bd8223070a28a41808165181e0cfc4d38545003a02045158041001e28b41b182230002025c3818a29134e273c161401d944a114405086c90422012c375814114a200742dc81588083003c5168255134e000404b87030fde2f1412a89490a8a003c51689a70002025c381808114560ecc437887f015221bc441800f145a1fbc0238a21139e17bc02040a9944a114436485250dd6115c1c082f90eaa02a2020c74704aa15140078a2d134e000404b8703008e28844e784bb058e080c53e80410fad0b1e04b870303b21b2429288630dd602a212aca29010228ac1d98456840b0ecc1c0830107b9060e51583b3063d02765dc8c2d1722060c5828c79013a1a040ed8dbb058e29bc11e831d06b1060e6168204820b28b43f7834a813b2ee46168b91030502060238a21001e28b40008337013a025c082870310062a5c4c7828d1166069c4e583d50e5a12dc1598609134e28a422b83b50766020412a813b069e11c4245433f90f221fc33e4005977228842ed8004813b00040078a2d067e025c381809c867f0cdc0078a2d1642011c510800f145a01f451689cb15e613641594337808e2de451042d785f214c2102cbb903be0d1a0c1c5db0b8103be19b8a2c8153252419f8465124d027651687e51501011e0448205001e28b400082d706ae0b242e184e90d061b241e981831006263c1468047013a119c054863d1452115c1d98a2b0e5a272c3e080ee87a7000416b835718f21a0c36482c91b6613a40078a2d01121c0c6ee8cbd144a273c184853f185a0834046814316de358c51285af191e2de45dd81df0fa22c145d3855912ba0b041e98a2d02e6162c19d844d145238cc19187411a9e239c30d843b09861ba453781170f86391229fca2b0a7e0ecc22b453f945215144d3863d02be118c3364337934e0cda298ca2d139e0d72202c8330809057e51485450c7a2524232815e85af0224000800f145a14c43f289a90e0600f44f689e70e720be4467878b0e8e10a44d4849f0e5a228c4ae819d0f66129416b863a8a7702a45214531800202240078a2d0e0628ac1d9853100021a0c3648089040a))) (q (ReplayFast.packedGroup 6 0x18f455e846508c61f4c00e86950c1607ac55082af0eae168c0c84041812e001454e82c90b16391c5158cbd144a025c0c68c2d041a000461f85db103e06040ab8b6f0d66358c22881e9000a37741828a97068626ac02089a90d921514328863d157a118c3e983290c1607ac550869708ae168438f848a808328a4719845707fa0e5c1c780531a9e02a45828337038206bc5dc401d837a05e2002c005144a025c3f7801d009207fc40a8a8701de28a422b80cf0852260c0204049800a288421489830083125c187401d800a272c3f78001144a025c0c68429197a30fc616820d0bb6207c0ab8b6f030232446b186b3093e2574396804914422eec4bb829917220cdc63c8ba70b8200745128005012e01744ae807f08520124510872d093e272c3f789a9102a0c9c161887f008212c4252841d0c7500766a78a150e8e162c47387d50c360afc6d98175102a0fdc12f868110661f9c0cb8dbb175608f400e8e3305c609945d48562803b071400e80bc80bb1fbc214804914420a644e5805d144a07fc4d388c117fe04dc0d8838080bb28a41768a708093127c4e8874f00d900160028a2b144a023c07b8a2b0092222c1d889490e2a082402e40f79452107a024c2df07620c0c04b818d05c201241368a29060207b2047ca2b000a0ec45128a211306017620f8230800b28ac02e8a2907fa38cc65e8001187e289404b818d185a08342ed881f02ae2dbc6b180f71a9e2c442c581810d66391c2d384510d9200144bb8815011e2eec19b88e70c360f240a98d4f17520e2a0a9cb0b04b2045c5d58db31b75001604b8a2508a231e436485a71456017451483fd1c6632f40008c3f031a30b410685db103e055c5b78d6301ee353c588858b0386222c0c086b31c8e32445108bb913060f445c883370b82239c30d83c91b66054c04b8001144a063451580f700ba28a46d98cbd185a083461f85db103e06040ab8b6f0d66358c6a78b1117720cdc473858b0c360f242d383fd1c66391c1fa80811b760ddc00287e682a7367c0e38dbb0102017c18785750a72088418c8694811f260c23d88a305da1d1c4d4834308ae0fcc38c891705d6054c187860b0aea023a02eccbd144a025c0c68c2d041a000461f85db103e06040ab8b6f0d66358c07b8d4f16220c145d486590ac2239c2c5861b0792222c3a389490f2e10cc3db8a1b1c8e32442d3805d14422eec40a897718f20e2c58586f7175608f41ac82651b66158a07bca2b0822289404b818d0a8a0bd44d48a2b01ee114420286c9157a1f4a208ca2905da29c2202c545114626a42288a8713561b24292839707362af437580f10a021a5c17c87050e3e0fcc56542f59456289404b818d14420174514839705da0e0a02ec9830e8e222c23d88ab01ee05b418782f500ba232c0bc44018af215d44de42319452269c04b818d08a20e0436482f90462057c385860a800b00045128097031a30b465e8c91187e31e400243dd8ff60bac3e943d3906629bc1b040db8a2a036a1dfcc79013502a658888e71b66186c261843b015106660eb85e70332295c1bf83ab0952119c05843298d9228a42a2866d0ea228a44d388671032182c4be407f94561cb424f89cb00fe228c3f7860f0c160ca41df8b27090e153c25043d1938e258c21343bb939e228c3f7871f06ea040459343b985f2151430985970a6a234c1a643b3895225521c6c9430bb2165a1c3cb8b14410dee259812916310dd638f896086c30d84515432788520c9c01e430187620c0c2a289a90aea0dec1c0860f094a0c044be83748277184c0d1813b04510c3e4d8819c80f701d403d802d0f46143c4bf830e870b12ec4e78836828313044da814086f715e430641ed8fca13b40f68adb037b23240de437992161a3c37c836280fb10a4030807d033907b62a2894911161c540f6882286c707d420886f308560ffc0df84ef04890d86723827486af1f4c165412380ae048a0fdc577145617e436a852d03f50d3e38882e48093012410841fb945615640fd434b972a28921a3c8a316290cfe3ec888b05e603ea19bcc91187e30b40078b910bd1092e63c824b09190c7e101891e860b3244182431d94422eec4bb8670860b31e43e842fd9c8a2e54719843085eb252418d82af08ca1e12178c77b104503866cf813f11ce367c41984e301c21302102c93d0fb20bc427689b70a8a252459a82050fa607b414d42d791160bc405f84ed0e2a25241048360859711942eb87fd03d90b1e04d80fd16a205bc50d427182e230fc32d8270858328b417f8688853b2eec3118c3f15de09c213aca291c660ff405042718bb62d7209ec001187e04f20a5ca250f36218c0a54267945a061c3d2404f807e013a12ac7e70921090e512854d0f36011c3708ab6844728945d68afd03f907ee42b872283df323c5128c3f185a10fa0daca2509660c245448b40814b25244db888b0e2a0292079c1a30fae03ca03bc5d703de11ac5a1407380f601dc03986e1089105e64a481b502f106f64a48705036b1f4c231854082f30dec0ce401d934e2b842e9807700e625242a288c10a9e272c178873d036a07ec2e9854500ee01cc39e854f036a19bc4d38949118223c423682f1085227b44f38ae113e626240448a21114e30044b5801d096e0de421084430c5605e431e81bd147107ee304852f0c16187c3e9846303f5) (q (ReplayFast.packedGroup 6 0xffc0df82451cb6231c4858dbb16c6239c5d482568167184c56040a78a7a1a1a047c0270a15021604280048117009c51088b1000211ec00285770db61d9402e87dd144a28ac206818708821afc345808b00be18142cc88f510c2067429c8ac106321754177889306e21e8a045c06b145102160328a2880bb2894515802704ce00141fa828905922a1402a4027800a28b4303805d004e02b439c402780ba009c0028a2d0c0e289404b80010aee022c16f87dd060e2a0c15a84e90d321aac44b86050e72021434a85d7050a11f4235877116620aca045c05d145a001404b800114421f74042ca2d135215dc36d81d313f2181c34589cb0e720acc23a82850ba60a6c4718b3d1166129c5a3405d94560174013898d145228b41d8838105f22b6a02ec0271456107c00286bf145a28a42a28adb00ae19b201ec8970e2a26a45c4889b094a0172013ca2d004e26a4002860700021f7404289cb14f21ce401e852314520be435586a9126a25744d4860515720dac0ad82b2810b28ac0428a2905da022c1cc8382811700142bb80851452009c51686050116000461f8c2d041a21cc0ab80050bb628ac0428a2907fa38cc2c58db31c8e009c2d38d9f1ac617146a786cb0db21b0c0478977014e367c2d38d630b16055c2e28d4f0d961b643618a2d0bb6391c51589f91bba09d453788330b6e196412840a797762e4412885b7010236ec5b188e71752095a047c1570bb6391c5158a2d14422ee44fc8b911bba09442df827481171f744d488f5012e0e5c4b2867702f622cc5d2875b0eb20b2c34a4085804e28b40358a2a80ff1c5432889a914421b6c23d88b10d160d9c03f84db0e920fec0f9879f01070be41f9407f8e0a22940ce406b8e2a1f744d488f5000a181c04b86bf0a8a25244d5806503ce05841cc80b905ca2124147846517d101964a486bf0aee1c543ee89a911ea025c1b48533003a119c42480b8804f00145128097004e1cb43e08a2100ca01ac514808303ce0e642298bb10336097403f84568107009c002809702e61814516842904ba160c1d4829b01a101fe13c895080db1cb44e5895d0b060ea40a2406b945a1b4c19681a70516015a02ec74901aa265202aca2912920172013c005145a28ac6d980551a9e00042bb858b1c8e0b246b18c3f0b8a324451289ab068601b4035845707fa0e641c783b5075e30b430282cb041a21cc0ab86cb0db2009c63c87d100fe18141da86bf0aee0b245128097134e157c2a28049016e302424a81cb075619dc0e48a97018606da03fce3300fe37740d781c1098a02a41308ad2804f358c2c58005145a28ac02a8d4f000230fc2e289ab068601b41cc8c2d041a21cc0ab86cb0db215dc165860508ae0ed41fe809704ba176c7238a21177227dc36d847b10c22e446ee8803068a09443fc871f0a32068c21b8ba909561aac12b80271c6602a203fcc91000208344398c790fa225dc6b1858b1a9e30fc2e281570d961b6412785db145a001451289f90cee2ea45dd831d01d201e406e8ba711ce127450d861b0ace0954040406d812e09741648a290abe01740f38161016501765148545134e1afc2bb860700ae0124290897d0dd6057c04287050e3e0d3c0b3810306a5015635f85770c0e025c4d6825d13560d0c1cb894d059628a43b9875d0eda269c2a28acf07b21c7c5f440498592025c2af8634800b289404b8001000a28b459783bd0406288422881e9030e01242818a2b010e1e2449e845705e6098c02983ad07061f8451b8b07169611ec119853c80a728b40438187012e0b54179851707e20b740458a368093025c0028a2d144a2cbc51088b1000211ec1de8203030e06342f383a70f8228ac16089ab05fe103415483f304f60f9c3f083a3068a23d408f872f0e4a1c7c06586130626020c51487d30e2a18f4319876b17a5010600886f3035a0f2a002ccbd144a025c0c68c2d041a000461f85db103e06040ab8b6f060a010402a8049127a115c1db845103d2001458383ad03822c1421c81e506e6107c72287dd1352367c63c86c91bba32442d388f500a638cc02e8b2f155636cc5dc8a710d862e446a786e90b8204fc37786811066076c0ac405d80ba353c13b817a80bb32f4512818d185a083440f818102ae2dbc21c8ddd027e01140508a6f1b6620ca029c8c100a618f202ac097000a0104024843d127a09dc22b4049808228ac20f861114520be456d40418092367c0208cbd144a025c0c68c2d041a000461f85db103e06040ab8b6f0d6600146ee83050f82169c5108bbb102a2a1c5c8833714f21ce41af8e330e6201143748d4f084a2c2c53782e3121636cc6dd405388ca0f12024c041144a0014006c09708a2200c54b800d0ff20a1c459848107aa1f0423e80711442036426a853a808301046cf8cbd144a025c0c68c2d041a000461f85db103e06040ab8b6f0d66169c0248b2f17720cdc1af80451922114463c8b91144211ec1de82031456103417f858b1c8e358c0f281e9000a3774182834313560fcc00e83a3014e28a4719811f0e5e1c7c1cb86e900aa032c6a780f906b610946d981a1161636ec537890b175212f41b140498082169c6cf8a2b197a289404b818d185a08340008c3f0bb6207c0c0815716de1acc22880051bba0d0c4d5801d14520e5c2db80451b660f4a00ec7dd135223d436485450ca2) (ReplayFast.packedGroup 6 0x146409681a503de28642248c8f08b2073c1fc84990139000e5168a29134e15147188e47197a00142ff8001187e30b410685db103e16ec2d780971b66273c016897702220d440b587dd0b4e0be446485cd07e62dbc3598003000a28b42ff816b05f2301c00083f3145223245c987dd1c8e00b400789cf134e025c164825d006e2b7412181a30086256404f88030af20a9c19487a703b1000e6cf86c30006114436485210cda192432384790745000e647824300061f4c22a84a51106295c5d48ddd03b219643748b5d160a0d7c4198a6f01420d6472c890b11aa36ec580824105a22edc27380cd1775014e0d1871f02a225a2021ca2d0bfe273c18486b7020a0eec4f389ed10fe068c23989590f5a1f4c3e387c90972024a01dca2d0c120b0c3fc8802806f28ac4d5839b012e09741648005145a273c51489a70a8a000435b85ff041e06940cf84510d9207a452b852106fe12a4324864b0c8e119c05880e3006e0be41f980cb07461cbc23c841a806f28b451489a702bd00b60028a2d139e36cc51489a700021adc7188cbd0bfe30fc616820d0bb6207c26885bb1ac6025c5108bb90f4212ec16d86e111622e445d4896b00e6051c6ee8b6f04b61acc0b587dd1726169c016881702261f1424e851901da2e9c37483b90fa6041c52b8451191e2edc22c8b6718f220cc1a48a6f06ee1422007c005145a273c6d98a29134e15147238cbd0bfe000461f8c2d041a176c40f8d63012e00ec088816b1726169c0078005145a17fc0b582f914521f744d38545012e097456e81d70bce301c55e84011829003e6cf8b3f02961f1436c86c3006e000e0008c3f185a08342ed881f0b76050c5b78c8f1b3e001451685ff02d60be42d38b9314521f746d989a70a8a38c42d7809700862eec0078b0506be20cc0298ddd028229bc03a80030bae256405083b912c6255c29a8e5911ae119c0f588d50d8e1b140a7405386a228b44e785ff068e21fc44180c108aa0cf2021c9cf0bfe12ec370847b065e0b6458c8ab90eca19ac42389630a6a04d201dc005145a273c2a285ff012e000451084bb0dc222c4039816b0fba2e4c197802d01da0ee401bc5790bce19b2013c005145a17fc51089cf097601cc16d86b70f4225ac45886e10266151404b8803051a0d7458c831505f204b40d185e7180e010a002c02700ba0014586893c800b01745128027030e001404b857700be00dc043803b00ce181449e82f304c60b7403682df03fe0f0c2f6805309d60e9c1988859059627fc58384451046081445087170e1e1c241958b4b13be084c04a807108fa0a7c10c805911f5014e01b806d004e289402e893d00be014c0f28b8080db00dc0028a2500ba24f401382f305ba017c0c382630c0a021c04b8a2100fe0a5c1c083b5070602141ca88a7160e01b2042c0010aee1b6c0e9829b127a061c04b815505d2238c4458895112610544e089d302c62c1c1f683f10402143a03fc005144a017449e80010c0a15dc51086db03a60a6c013818704d2122443080ae80db21644ec4067804e019c1798a7080cf24f402e403b806e017c00080050aee01740138a25012e0b245878289122604e4514896f1442105c2a288b30db6074c45a84df0c0a12b44a481230346091c10e8447069d00de002802700ba017c01b8a2500da24f42d38db31b3e000461f8c2d041a176c40f81570f822eec5c882510b6e20cc51081ff0b8a353c3658d630b161b64361818705e6098c30286bf0aee025c03f8ddd00ce22cc1e182b9058a0e04275838300d60144450803b10b1019e49e87c1144207fc17986bf030e160c240847300ce0a5c3ed823f03762ebc3018e45082e14e47198127149a10c2033c605090211cc14d872d12ba1afc2bb80fb0a6e210c44a8893081e27044e982950eae019a03fc8a3014e018c19f406d804e142c49e805c806f28945878a290a8a15dc35f831900ae181420b828912ba025c54e896f0e8e22cc390812309c200da02fc001000a15dc02e8027012e017c302806d13521f7455589cb11ea01fc51082df0bda1a541658c0680ff15dc36d845e80db025c16489130c8604e202fc05d0852009c00280170c0e0184302836b033a017c30282890852025c54e896f0e8e22cc036405f93521f7425287cd13ca2574396815b105611cc1a2405d944a009c0c38005012e000451582ff081a01740f3848513fa0784101805f0ca6228403dca21116211ec1f98c07085a0d1451487250e3e1c541b384370cc204c454a405f804e289402e89fd144228ac2428005135a017c3ee840d030e1104000847b012e079c0f0820305fe301c21688b1145213fc03f405f800a181c0138a2b00ba12140008a2513fa288423d8187012e079c0f0820305920fd4144801b057628a426489a7144211ec17f8a9d07e61d1c19984230d0a0c8202ec02714560bfc02e83b1070101760138a25145610340c3805d0882001435f857705fe017c15487e10c0a01ae47a809707e6301c165844502b617b44598ba5132a1d5c38e405f9ac6000461f8c2d041a176c40f81570b8a28ac02e808b010a023c6a786cb0b161b64002860507fa009c02f8a2503fe25dc3ee840d030e11046cf8e471b66169c03588f50d8638cc0538ddd0dd21bbc05b87dd0d7e15dc45888610d1a14e403d80b2816f2eec5c882510b6e20cc5378b290832)))) (q (q (ReplayFast.packedGroup 6 0x1be434787e704c21a02029cd4f0b4e36cc616820d0bb6207c6b18a21177204cc1978b911752147c2638bcf11ce026c5b187e71b760de201bca2b009237740008c3f185a176c021820d103e134465e8b6f04b61acc0198d9f1b66169c36180051726000c3ee8c79139e0bfc7238d630b5e025c3e280531a9e16dc01b8067106625dc40a881700961a545378c8f175222bc5dd8895047a0034130823b058e086c2b181c70d220172032c005012e2cac5388c0707be28a42f385451536100202fc005012e218c027405d84ca0d8a029c17b07e622cc13f404980061f744d48005139e17fc17f80970002228c01388150486205c239804900ba29c41c087fb07ba28a425c855d08aa2c641d286c71106220442385f3079e245a024c9cf11461f7440b82ff00cd00ce0018097153a000c14482c9150a00144e785ff05fe025c0008027102a012402f800100060bfc02480050bfe273c04b8027102a0c243f7828905922a140e68a71070225bc4d58c0714520e744d382430332014c23983dd02021cbc11681f7042200cc06280b5023202c202fc1c30e8e01742ef82430dc61b442da85b3133e167a02ec747038617fc4e783090cee00644b189570b6a16c4444871a809300142ff8001139e000c04b8027102a0c243f7828905922a143a3806706ea068c185804e806f2e4c4e78a21026600dc370847b097622c40b2820b065e146c11787650219000e000800500061b54024823708f228b408d84f513521b0431086ab08aa0aca02bcc790919012e4d487dd11ea22c41c24049809637747238a2b000628b40008c3f185a08342ed881f09a216ec6b180050b5e36cc02f8d4f0b16173436586d900ba28b43ee80031456012c02f8d4f1ac6000461f8c2d041a176c40f85bb000a28b42e685af00da2eec03884c50b16134436586d91bba391c03283fd00ea28b44e7800103ba1afc2bb85ff0b0215144d3894905220c94103804900ae06740788aed13d2176429284b901e620d444f831480eb38cc0548ba90019019651689cf0d7e15dc2ff8a2900aa252419282070092227c45789e90bb220d4292405d9b3e01941a885a7145238cc35586c307fa028422a836b14de01744198bbb0b6e01c4262406780ce2562038cc3f185a2e4410685db103e31e4246406d800a273c2ff809700020b6c458805505da01b43fc880280db22c425d81dd0aee1b5418a8b1900da15dc36a812d0892019c064406d8a262a542a985a50a19019e01182ca80bf001451689cf0002077435f8577012e2cac0bd89ab0ff222cc1cd8397145215144d380f11812014a02ec7dd172607742bb82db11620e141e085a4809700140018a2d13e60d4200cc5ff139e0c24157867707b2008c295400d944225dc5dd8c790a21000e0028001187e30b410685db103e134465e804316de096c359800303162eec02c804b1bba358c5d380051b66017c6a7858b11ce186c1fb805d1ac6017c2c58d4f0e5a37740028559145a27342ff809702e6003400c833b089a38cc0548e45135205ac02388f9055e068c14d8b5880bf00142ac8a2d0e622cac11587f9135614c4395405d9b3e0fac2d38b631c66112a025c003000a28b42ff804b02d5016661f8c2d172232f410685db103e31e4263402d88f61b840bb401d8d6e05fc3c8400f91161d1c0b288ab1589000e515800305da391c0008c3f185a176c021820d103e134465e8b6f04b61acc0028a2d0bfe358c2d780971b66003c6cf816b0b4e00b46ee86c314e2353c2db858b106629bc1b0823d06b22374485801d1b7619642288b63191e060a021c20d103e16ec63c88bc806f288409986e108f612ec45881650eca2c6441b8315108e212c2eb80ed12b2258c06d814902fa1652016c00506a228b42ff816b0fba26a44e78a2b00060bb404b886f10fe220c22a80370fa629c40a6802d023900de6d9800f0b4e367c0008c3f185a08342ed881f000a28b40138111197a17fc0b58ba90d661b0c1a8888308aa25dc5c98a2b00060ff4723803712ca30fc616820d0bb6207c2dd8659028e2dbc5168d63072e14f46a785b7037a05942c58e331776020450c8b64806f36cc00785a71b3e000461f8c2d041a176c40f8005145a009c0888cbd0b7617fc0b58ba90cb2051c5b786b30d8625dc0108b931456000c1fe8e4712b20d340d188d90276128c719850514320d7c0408dbb077e0902013ca210f42009c16d857512d5003e0008c3f185a08342ed881f09a232f40018a2b05da29c46a782491ac6162c36c800f1c660ff472385bb0b9a2dbc01b8a2b00060bb41f98a2d0fde00144e785ff1352001404b837b005a19da01bcddd015231e465e820d103e1964263402d8a9a011a013c7ef139e288409987a105b61b8416781650bde0cd44b5400f800628ac1768a71001e28b44d382c9000a273c2ff809707e6097401d88d911be1a840138a2d134e00144e785ff0fde0dec33b4027857a0a344a48a2d134e1adc4e785ff06f62e94157899509722c6418a81a308ca201c3bc400f800628ac7238cbd000230fc616820d0bb6207c2dd8bb91722051c5b78d6305da29c46a78b1109a2096c3598a21145a001416d86b70f4225ac6ee85ff139e12ec0398ba908f61b8409989490b16269c6d985af012e115c1f9802710062a5c01d89ab09160e8c14688df062e1cbc38f8b191406) (q (ReplayFast.packedGroup 6 0x1f8a007c005000200340c58a21187e30b410685db103e04442dd8bbb1722051c65e8b6f0b5e016421c8db312ee000c6b18097001e377400c8d9f0b4e0d7c24e883314de08f401080050bfe025c166806900ca001404b8001165605ec2858297116628a41c08add136e0ed402f88f304e500866a7858b127a239c5b18dbb1216205463c8c8f0b821a043f3868f0df20d8c0fa8e4507fa166c20c83ff037e091472d8ba903f1006600180970512200a007c33900f9003600c8ddd001e000c51582ff1c8e000461f8c2d041a176c40f84d10b76358c6d980211b3e169c0168d4f0b1600cc00681870eea221412d86b30b6e1b0c4198a6f047a01044858dbb0cb22d8c36788e6801b0004002800f0aee000c51582ff0032008401680670066162c6a785a71b3e36cc6ee81dd0daa17e47238c3f185a08342ed881f09a216ec6b185af006e0a5c5d48659028e1b2c36c86c3006a068c56e88b1001900de01080050002003c0ee8577000628ac17f8019005a019c019858b1a9e169c6cf8db31bba17e47238c3f185a08342ed881f09a216ec6b185af180608d40a183090d96068c36c871f0d86171c5d4800c806b19a414188f4801b016c00684c511ce03845b18a6f1b7608f448580408067000c51582ff001e0084002800103ba1afc2bb89a90fba01aa016c6bf000215dc0028097165605ec2858297116628a456e8545136e0fcc603802b14a20d32010c0190006025c144880280330014000800f03ba1afc2bb85f9000628ac17f80971146006452387d91116019c1a3829b0072077c411818f154e0e4200cc74711460014000800f03ba15dc2fc800314560bfc00c868900ce01b414483090546017200cc0210e8e228c0028001001e077436a85f9000628ac17f89f300aa1ae41fa8871003100860028001001e077435f8577000628ac17f802114e20fcc51489590a8a26dc01581a2801f00cc0008c3f185a176c021820d103e134465e8b6f04b61acc7238a2b000600142d780971b6600dc6cf85a70d8600d40008c3f185a176c021820d103e134465e8b6f04b61acc6d980370b4e367c36180330006358c00285af012e01246a785b70b161d1c419800f0aea31e402980370fb2228c0028001001e15e45a6872508b621340018c790aea36cc2d38c3f185a176c0218cbd16de367c02485b71066162c6a7820d103e134412d86b30d8628ac17f8e471ac616bc04b83f300de00b44bb881517762ea46478059176e0142029c053136e017c052405380a62eac6dd8b6311ce043c58284c703aa1f445c88239191d00d66ee8063059a2cac2858297145238c44d5824b160a0d7c5a4826b106610c447286dd07b619cc01a4063997a391c106881f1ac6353c2db858b106629bc11e8041121636ec5b188e704962c12020c7cb0081014607e821b0ac60904028400f9b6600dc2d38001187e30b42ed8043197a2dbc6cf80490b6e20cc2c58d4f041a207c268825b0d661b0c019800314560bfc6b18005012e019c01c8189021e239c5b18dbb1756014c4db800e80a7391c5158a291c660ff41e6403980720d1c20581de801f01240018a2b05fe0004451803711161d1c3e78db30b4e30fc61685db008632f45b78d9f0b6e20cc2c58d4f0fb2083440f84d104b61acc3618e471ac600142d7809711ea077c007886300722ea45108bbb091e043c4bb8c8f18f2239c07e821b0ade2d8c028c69104ca2eac11e8362809300dc3ec88a3000230fc61685db0086083440f84d1197a2dbc12d86b31b66169c6cf86c30066000c51582ff1c8e00142d78097009215d43fd8a7100de31e45148e31102a092c6478b0504c20d7c3408833048209646dd8bab16521bcc3a38b49080e2e940df88e505f50126002802100060bfc5388c07145226dc028818900be0122028c005012e075c2f381eb09f6184a024c2cd0fb2001404b800111e6068c3098959076a258c4ab8535161228a42a281eb11de03c42cb86c707660a9431d8887104100de0018097153a000c14482c9150a00cc51582ff0d12001404b8049006e15e42ba8a490e8e014c0288003000a017c03f85750af229240318079025203cc03a8bf480ff1fec33b405394420e1c370847b01be1c9402985ac80eb1c943e9406f94421e841c3847b11020d5201bc04900060a241648a85006628ac17f8689000a025c00080370e8e019c028874700060a241648a8500be0174036405191420a8c1f48309080610244d582b107e60e040288859009e2e92036c8650ced01761648a85000a0c2420a89d51386113c02e8a28809300140198a2b00060bfc14482c9150a025c0c485fd0bf60f8c02481d7085e15e43e98a2914921c9452b881308b501762a28669012e04a402e863b0a420ecc093838d0d8e039a02ec669024a18ea024c001000a000c51582ff00660a2404b8189130210bc514894905960d1c01cc221063e24ca01bc289144204cc3d086e108f612ec06f84dd110221f401b804900a6184c0d1822901fe154c01c83d880a704bc151812a80931c7c49f806e806f2d344c08506806700142ff8001187e30b42ed8043041a207c2688cbd16de096c359800314560bfc7238d630b5e025c6d989cf18f200cc6cf89a90fba2e4c2d386c30092377402f87c5006e01946a785b7106629bc11e8053102a323c3e88b0511ce2d8c6dd890b06c6) (ReplayFast.packedGroup 6 0x156404b81e7007e24ec3e08921144214340b98473149e0052003c003001a10b4006800b0006001c00489fd17590026000800b000a28a40018a2b136e003417f809703ce00fc03d4007803228a44db8e311b3e28ac00682ff000626b42c58d4f1c8e079c6b180050b5e025c0008c3f0b4e05c406b8469003627f42e68c8f0d961b6400380110e8e0e0c1c08ddd073e0ebc6d986c3001e0b4416283a108ce005c4db87150012395c72c80eb06da0dbc05d82811119005e21888330b6e06cc262400f935a1d1c6d982ff07020ebc1c1839f1bba2ea40f3809709fa139c0d78293001e00c44a880c50169003e2c58d631a9e30fc23480d702e2173436586d90d8627f464781f71736078c0668365053a003c2184011800e000c51589ad0b16358c6a78001187e28a400c8ba908d2035c0b889b70036173436586d9001a27f464785a71c62367c0058e47000a16bc008800d14560bfc1f94011802e28a44db8010802f0abc33b810910f6377414e84731b6613144da81688013129c426881a800f000c0068019145226dc00d89fd14561c5417f8005001617e4000809703ce00fc4e787dd0b020c2415780070032005c5154007803a001c4ca801507e612e43198455094a22cc00486390d4e207433285cb112a0242003c00710f500764db847308f2056c382862e800f00644db801b000628ac4d68715001a0bfc0058005012e079c01f896312ae008c3be82f108ce225444980b501720a9441a80e5097e001a00dca2b001a0bfc0058003000a000404b81e7007e01ea00cc00d000610b45148019001a0a241648003145626b404b80050016006c3d084fd05fe2a1454e871502da222c1578ba500461e0a00cc0030016006c00680050f4227f45d6400d8002003400581dd000900565148015012e005c15c40118a8a1afc015400d945a00344d480050016000c0f3885b05f200641a886ab08aa1aa451687dd1352025c2c0871504de265423c879d0022117200cca2907320e0a007c4c502290036006800314560e644d5400d80060004002800d145a002c51485f9139e0c244d38581012e079c01f825d001e00ec3a4899505f2185425c83f30d5225640dc400d800a000c005801b0f4228ac0f3809713560e6451489c5003e042c54b400b8006001404b800d03fa00040028003012e28ac4d6818d042a003417f8c070cfe28a400c801d0042377409e8d9f0b6e38c42c58d63197a353c61f85af191e002c12486d91c8e169c02281710dd2043c4738b63161629bc020890b1b6636ea010c9b70e8e10cc3de81de803b006400180970cfe28a417f8c07135a079c58180150fba00f415b4019800626ac17f8381075e025c10a8189031a00140f3803f153a0a241f986770cd20c2432789670aa60fbc03786a305620e4a00bca29000626b44d587dd073600f200ac003135a1c543a384cb11161f942538099073626aa007c25d0076020c5d2400d945a025c0018215031224dc0c68cbd145626b472380050002079c01f85df001a05ac3ee82f9001e00543a48745070624d40b08a29003a02ec06385ec802b00340018a2b135a001404b818d042a06240b582f9145a1f744d481e7007e177c4e78309055e00543c98a28801f169c6cf8db3145a162c6b18d4f187e16bc647800b04921b645108bb9004e04cc025851f07c237745d48bcf028609c45b7800e802b1c544a4877d05560046233829b0171003e58288e7002100365168097000608540c48937031a28ac0f38005059200340078747057226ac06381610df9003e0018097000200140f38a2b135a063410a8189145a00fc2ef89cf06120abc2c58d63197a353c61f85af191e002c12486d91c8e003c2d583fd0cee21ec0848ddd08e62eec31183e118f2050c3e88b6f160a02a4719816b11b22d6a007c001012e001400181e7145626b40c68215031228b400682c9139e0c2401f85df0b16358c65e8d4f187e16bc647800b04921b647238a291c62252400788a31162134c6ee8bbb0ff2188c1f0853118f2050c3e88b6f160a179405440118b161b0c2db883309c9003e16482af174a0f641da8aa50e3e0c6c30984650926039400a86fd0062058453f8388801b273c184803f0bbe288409988b1042e065425d82d90cd600343a489ab0372058428f86fc801b22c423d81090d3e0c6c4b185ab0b62168c232851d05a6087c514894f09e1000e0008c3f185a08342ed881f0b760014006818b17762e440a38a2112ba156400184d11ac616bc6d989d70e5a003c2fc86d50aee077420782370b9e215c286824f08f2176403c816f068211340088a2900e229c42628d4f04b61acc58887b70cee0f5c6ee80191b3e0a6c38785b70c5220cc495802100c2005c214845503a1008617e88f90e2606ec22d8823115e14a200cc2c9051213f454287b2802307744ae85770daa215c4eb85f90ab2143403c81fb017e2df2007cdb3000230fc616820d0bb6207c2dd8005001a062c5dd8b91028e28840018d630b5e025c65e811100b22dbc21c800f0032367c2d3835f07ca20cc49e82f3102a29c463c8c8f1a9e1704473868100521f9c6dd80a30d1e08f413280411c8a0ff400886f103ea38cc37c82d71bb90066007800d000a00040c58a210006025c1648289150a13f4240817313ae25742ac8815036a1c84296804f14521b2421782210b66))) (q (ReplayFast.packedGroup 5 0x994020400d800a17fc004800713ae156404b89a906fa011a005c009000a001c2968a290ba6199c2ac8003012e1b845bc830d001612ec0908a2d032617f4179808705ba098c1c08227009e1f4c42c80ab160d00260048a2d001a2c3449e8006801b000c00682df001228b404b84350786001400389d70002003c24185ed0022004c2fc86d50aee0c2442b8b548027000c0048a2d001a10d42d38d9f1b66003c2858d4f000230b41068873187e16ec2e684d10d9600142d7800700222de45dd8071098a104c3618b91191e121472285db197a016463c813f0b8220cc34081db1b762eac11e8041121600946ee4011801228b4006800f00060bcc1c1839508ae0edc000800709060b7416f8097078600144eb8559030e2e0459782630daa15dc4ff885910ae0134583802f01a5003e49e8006801b002451680030002001c5108b79010e06a40028097001a0bcc16e826301ea2c1c42c838303c207c4487400d927a001a004c007000a17fc0068009015a003c586816a801f00140018007015a1f745148531090a27f41a540098006003416f80970fba001400385590852003c004848300260bcc21a89a90bda00442bb8579102a0a841e38311035612e422a84a5040600fc40e82ad148a025438b829f0cbe07dc11288770499004e001800d001e115c1db8001185a08344398c3f0b7617340048e4509a2176c16f80970fba00142ff800713ae36cc2ac89a90b4e1ce448c835117b6233c13e87311c66301c1ca8d4f0d96004c4eb88751106297c22a83568027377458382b51b3e00442bb87d3197a12e45b78a89082607643618c7903ca1ba41b981170cb229bc263876e802326a40008007085200142ac80970bda1a54165894f128a14d4046807710ae0a8437182a50c65003e49e8006801b00340028001000e288400986e10fba275c2ac8483074611bc59e400d94420034002800700261f744eb8a29118218b40d1800108de00140038b790dc215640e983a30aee15e41da8230801b001c00280030fba0ec422b8a29017e14c4242400b939e17fc25d80728013000c1d88456800f000c51583b108ae28ac0018005145212143088a2d05f217fc3ee89cf1815000e0018009000a001c4ae8559064624d2004c00b144200240038003038a28b44fe8222801700140048667000e000c00086b500160482004c005000e000c004839912ba156419183828013001451480091729002e0c4869d16e500265148005000e000c04b81e7007e02fc0048a2d05fe1f0451089fd145225742ac89d70e5a24ec31b8921096612e40d184d70e921d1460385268013001400389cd0bfe000c51480bf12ba) (q (ReplayFast.packedGroup 2 0xc34510815d13fa0b9c516818505ee0712000c001001217846d98007000600142d78c3f185a14b41068a291c6621cc2dd84d1001628845dd89771722051c0068a2d086a367c2d384850a16015c7228d4f098a181404486cb082632f402c8c8f0d8604fc63c88330be209645d4868104a6076c348868f1756) (ReplayFast.packedGroup 0 0x5118a1f000a001c2ac8003012e275c00486670002079c5e085f90ab6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000a0a0000000a0001000000004000800084004000810040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000a0a0000000a0001000000004000800084004000810040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000a0a0000000a0001000000004000800084004000810040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 59, 74, 86, 91, 107, 122, 156, 173, 175, 205, 207, 213, 215, 234] 0x40000a0a0000000a0001000000004000800084004000810040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
