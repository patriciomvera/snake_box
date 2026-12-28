import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3946686d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12581a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc70881)) (.fork (leaf 0x1762744d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1141df)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea5cd252)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb824c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc3d802fe)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x13a2544681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e8ac)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0xe61ac31823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c7250)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x20238440861)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1101ef)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d895) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce19c23827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d88b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc758730c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c69893)) (.fork (leaf 0xe619c31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe65c5250)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c31827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5563234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12a8a4)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722a453889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e43a859) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11f88e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa3144a855)) (.fork (leaf 0xd219c31847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb155b2b4)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x129822)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11218f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12689c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e88c)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6604c)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf85e925a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd85a9248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b8a6)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x114621440))) (.fork (.fork (leaf 0x10213d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120890)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfedf625e)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69853)) (.fork (leaf 0xd619c31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x109159) (leaf 0x1288a0)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x16629451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10f18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdb5af24a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x20238460881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4561234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xeb5cf252)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1111a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e638c59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4d82302)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfb5ef25c)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462855)) (.fork (leaf 0x10a163) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe7dc8250)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x10f1a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x10d18f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdd5b3364)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc157b2f4)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124898)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeedd63aa)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f8ae)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea35469855)) (.fork (leaf 0x1c61cc33863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xba1540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239c728e3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe6dc6250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4780f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6565234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xed5d3254)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12781e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfc5f13e0)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe95cb252)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc357f23c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x73066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf95eb25a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227448821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd95ab248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf0dda256)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x102a03) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xca58d240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xff5f725e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69893)) (.fork (leaf 0xd619c31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x128820)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x15629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3945686d)) (.fork (leaf 0x10e18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f470881)) (.fork (leaf 0x17627c4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf25dd256)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d638c5586b)) (.fork (leaf 0x13623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11a804)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeadce252)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x10d1a7) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e638c69873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb836e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfadee25c)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3b4758ab)) (.fork (leaf 0x18628c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c738c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x10a169) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x10e1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdd5b324a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d53a8)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625c49883) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc7d8830e)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa34c62855)) (.fork (leaf 0xe619c31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe65c5388)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19626c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb5d64234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22a452889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c63867)) (.fork (leaf 0x1021e434839) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc658523e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xd219c31827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1298a2)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc2d7e23c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf8dea25a)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc9d8c240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x19222424809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfedf63ea)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c698c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe5dc4250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2444788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5)) (.fork (leaf 0x17627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c31847) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb4d62234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12a824)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x15229c52889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11f80e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1d439863) (leaf 0x1378be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x11018f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12681c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11e80c)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5d03a)) (.fork (leaf 0x17a2844e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf7de825a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639471863)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b826)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf24e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x120810)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe61ac31843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1101e9)) (.fork (leaf 0x14624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xced96242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe6dc638a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2b452825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d893) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeddd4254)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12789e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1a433827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0xea1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb2d5e2ba)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe9dcc252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b736c)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f2fc)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x79072)) (.fork (leaf 0x17a2744a88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e82c)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1822844e821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd9dac248)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcad8e240)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f73ec)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x22f44b44359916622d408c435792fe13444ef43558c36047a0ebc1d503ae04121a8c5ed139d0d0e5088202868308ec0a48204867f134c11f8200867b075c03d43398822103c082433588ca11a44f443138fae1f8408f4311843e0bf2187c23b046901e6116823300f20c3611e811a8617023407243098c7218ec4f5430791fe23ec47c88fd023e18cc31a89ea85f337f44808dfe85ef275415e848305260c540d780ad00ee046a17ac79902310bce2da886a85e3275c3a486c90e490bb642c8853023d0bae33889d685d328a40da42b1851625a2017c02f0562275a172c8c1117e046216bc79b0f8d0b466068c228483315c1208c58859b38c409b8e32858b284c08542c38766292c1d742c19a8e356a09acdbb026a36f215dce5305750afe52684c0857b120c18c42918522397215dc2911cb50ae647d88f913d50ade4cb899113d50ad647989dc8567133c4ed42b18cf6274a153c48306350a6e26781d9097d0a5626784be85272754241826e8523395c09c8e58851f1b4436781188517200c145428d8b76179a145c801023106e60dc89d485131e0c4ee4283863a290c18c427d8cf6274a13cc4bd13bd09de16682c7020909d60ad843284e71dfc41b426f83662752133c99b13bd09962f589ce84c3100412bc4e109710946449889713d5093e1a88353020909362f789ce8497045408b811a848f0d241a28104848b020c072422f869e0d34082421f86460ca408d421d9cf23a220c2c1851979086e0c28cba8433061465c4217830a32da10ac1851969050e0a18bd083f3050c5e741f782862f320fac143179507ce0a18bc882bb05745e141f182ba2f020f7c15d177d07b60ae8bbc83d705745dd415f82be2e920f4c15f1745079e0af8ba083cb057c5cf41e182be2e720e5c00b1729071e0b68b3c835b05b459d41ab82da2ce20d2c16d166d06660798b1a82cf059c585419782ce2c220b4c16915f905be0b48afa829b2bb40b7814d15bd06560b78ada832318a431589ea80eb01d40824189999e1e0c6684185996200046594173835e27520b5c94900aa27520b2c08300f5058e5898b15012302444ed415f973204b45cd415d976e2ee40a8c1510cbe057c4ee415182ba27520a2cba7144e2ea20a1cbc502662f1a09fc5c113ad04f65c28b8316ae28845ac40f781ea2dba005c00b16fe2dbc07f800b02c205b45bf80f7165a2cf45a7800b02da03cc5bf80f717022d945b38b5716b22d2c59d8173165503fe5a08a1f168503de5b78b23142a2c92005c18501ee05b459f8161166205ac5908167162203fc09f8143028a054409e800b1d0e3a14550400b80162aba09ec13d157905460b18ac6828b054456a4143828a2b9209fc13f15e903fe0b28b0281ef05b40b080f302ce05a45a98b5516822d0c59e8b2d165e2c8c58e8b0b15fa03fc0a6814315ba2b7c56c8acd01ee2b2a07fcaed15ce03fa0c2c16d02c203cc5b48b6b16ae2d640b88b4f167a2cbc0b9cb1b1626283c58a417196b22d5c5a08a1b168505be0b78ac902522b2a0b7c143159905b6599812f16690586079816b163d03ce0b6816f02c205340a18aef15e22ba456e8adf15b22b340798aca82df05a457f416d82ce2c320b5c16b02d20594580416b82ce2c3a0b4caf700062be20b3cb0502562c1a0b2c13f02c22bca09fc145027e2b8a0a2c151028a2b4a0a8c16302a22b120b1c16302ca3a147418a9e82cb002c5564163827a2aea0b0c13f029a2b8209fc145027e2b420a2c151028a2b0a0a8c15102c23a0c7408a9c82c3002c5554151827a2ae20a6c13f02862b3a09fc145027e2b020a2c145029a3a0473f8a9a829b002c5544145827a2ada0a1c13f157e050c0a28e7d1cf62a5a0a2c00b1549050e09e8ab2827f04fc0a18e7f1cfa2a620a1c00b154d04fe55a813d93962ac2005c9c7154500260048a5d001504ee0048a5b001504e60048a59001504de0048a57001504d60048a510015001e0048a3f0015001600289fb000d04ce00289f9000d04be00289f7000d000e00289f5000d000600089f3000504b600089f1000504ae00089ef000504a600089ed0005047e4e689c913cd046e4e589c713c904664e489cd13c504164e389cb13c1040e00589c50011040600589c3001103f64dd800a81f719ac00340f98a52000a07bc523000503ce290800281cf001c28f800481c3001c28e800481bf001c28d800481bb000c289800081b7000c287800081b3000c286800081af000c285800081ab13b400440d385860012068c2c10009032e15f800481930af400240b385760012058c2b9000902be15a8004815b0acc00240ab85620012054c2950001029e1498000814b0a4400040a385160022050c16f0009027e0b58004813b05a4002408f82ce001203cc165000901de0b1800480eb04fc0004073827a0002038c139000101be059800480db02c40024069815e0012033c0ad00090196055800480c702a40024061814a001202fc0a300090176050800480b701a4002405980ce0012023c065000900ae031800480530184002402780ba0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x612210cc810309107e62a8c68883b314c634441b98aa31aa20ccc2b187d002e0058c1a882f002c60c440796e607aa0a6c407029a2d22203cb4516bd071e73081c683f3397c0e341f19cc239920f4ce5f1cc902f605e8c0282df02f4600400b817a002c602416782de2fa205ec40703d207e40f880bd02ce2eca203c16f17d90ffe0b78bea838f398c0e342919caa0a4219dce4506750ff6721833a8657390419543fb9c7e0caa10dce1b04350dd670c821a8433385410c42179c22085a0fbcdab03ed07d66d481f4826b369c09a83751b6904d609a8dc286fb34441bcc00519f907be66681ee83db332c0f641e5999207920c4ccc5034900160d68379000a330c0c48cd2800b0014670437986f233ba0c2cc910309065e6478196832b32340ca4215991206320d6c3f9042a0df464381ad19310df61be8ca687f331c41f2cc5b06e731141b2cc3106c730841a1cc0b067b2fdc0f9c1e117c507ae5c4816283c30b3419e81f303d62eac5c381e0867b0d8c5ea42cd96e20a1e5a28b5a80af2b6402b421d95ae015a0e3c21d038e0d9473741c7838e39da10ec21d050e0d947364287838e39d210dc21b1c5e0dcc712421b859a38e210cc2191c5a0dcc7114219859a38da10bc2171c560dcc7104217859a38d20fbc1f706ea36e20fbc1351b8d07d60fa83751b6d07d609a8dc483df07bc0fa818919b507d60028ce883df0de467b41ed83da07bc0c48cd883df001467341ed86f233d20f2c1e503da062466b41ed800a33920f2c37919e506960d281e5031233520f2c00519c506961bc8cf0830b06140d281ad194106961be8cae832f086c0cb81ad193d065e1be8cac832b08640ca81ad193906561be8caa831b085c0c681ad193506361be8ca882df05bc0fb80bd175e07ba0b7c36317b1058e0b181f503da07945d6416386c62f5a02bc1a5050e058c0cb816f032a015a0c5c539007e273a050c18b13b206340508310861f04ac04c833c827704ec4db407b8256020403d40b7825602dc04c807a861308ec0a4834306810c1e0a7830e858b23e447d8309060d09864cd89dd134209d20d1c26113bd0026240800907ca13e428441a193a6068451281a2825f277c2608a4f0979043e162810e816b04bc05a43f78972277a1fac4c313bd0fc621989dc86cf0d9c4ed43ed80021d8a1f5c8ef13b90fa647b89dc87c723c44ee4139827226ba1efc8ed13b90f6e47a89dc87ab04ec28040e981d2273a1e9c5e7139d0f462f489ce852f1c944eb414180020a5a096c12d02810da61b489da86d70dac4ed436f86de276a1b6c36d13b50f3e095807a81c7038c4e740ed81da273a072c0e5139d03ae07589ce85f70bec4ec43cd825200b20dac1b513a90f0621a89dc877f10f44ee43ad887227720bac13302e904de09b8492836306c44ea41a7834e274a1d1c1a113a501ae001806a833b06744e9430386062762180c30113b10bf617e89d8874304ec4db439f92e2277a1ccc009137d0e564b489de85ff25cc4ef41e792de277a0d5c96b13bd05a625d89de81ff04ac2ba40418012142201fc041007e276429e89d2817b079c05e8b8d170a2e0c07f80bd171a04f45c18b85171e18845b78b7316ba05a45a0813f168503fe4e7811c817b0bfc0d58b6f01fe0e5417f80bd02d22d7c5a281a5050e058c0cb816f00ae065456b8a0115b10e5617f89cf16b22d7405e816881ff2d5c5ae80ff02d102f65a080bd16850e466b982ed1ae90e364eb8a790e49067e0cf89d285b70b6c17181048717031c0628104830727540c1815502e50dc64ea814f037a06e21b0cc070d46302202bc05715d506ae0d58b7686770dc4726432b86e2392a17fc1ab16f1058e0b18b16850f0d8459342839c4e38a4141848913b90a0e713894b1c51095e691832b1a4906be0958349035d072e62b870d18b106de4ec82fb01620bf20d6cc97028a32520cccc6518ce315c62c8c4b147a310a0b8c2ff13b105b60db89d482c30b241f3828282bf095c4ef415d877a0f841dc414b890605ec231414593ae0a1c3a789d482870dec4ed40f78d1a1a3c08c40f38296193c4e940f19a460cec692400b828a0e2c0a1815d02ce2ed40af81ad0332002c079816102da2e545c18b97168205c40788b4316822e145c18b13162a03342e789ce81e32c6c59780f716822e0c59180f081ef2cf45958b3b16a22d9407b8b7a833306645a581cb027a2d820d6c1cb027a06b45b28b7d00162e5a1c5c36317b905165f88bef07162f7c0a28be08717059c5d881f103f207a61b18bda82cf07a41c581ab16fa059c0d68b6687172e4c0d58b7716de2e445c28a23170506ae0b38b6316c205c40b4c14d168d059e0a68199169905360d5838b071a059c0b4805702990e360b18b1887170d84594405795ce015c574437d9946001c652400599ba001466f437999d60b8467643759b5a0fb46d7437386e6387c4a08e1c86e727641b98e1d1286387a1b9c9d31c3a11cc70f43719c920d5c72343659cd204ec73541c79ce2002473941ad83322d440e3836102c22cb20ccc1ad06ca058c0cc436586c22caa1b1cbd30d22275a0c4ccd1199e062415789dc86c32c8c04d8b2483672e0c5c2863d0c6e047a0d7c08500f501de4ea81af00ee06ca116c15101361c04116435f94f6249a1aec4bf13bd0a0e10f811b00960a0a1adc9df1336) (ReplayFast.packedGroup 6 0x14864cd82fe8a3f267c0f3451d88061014082451b8d7e06aa1ddc9df067205a21c0cd9503e9078645e89de827f0f9c1dd40c3818604fc4e741cd839a10f2088c1e103e60b440e28bf2821b0e044ed4061821a281c088405d80ba018410044d19afa04d62688d9102691466033806f040101a603180690401145e36386c502310e066b983811ae914565c28b830241144e4f48479038609ba288cd2504ae1ebc4ec450f8f4a03da17ac79f05e90e364eb8297071a05143a489d500aa0422286c9d70e861cac14b411d823a18dc4e7450b8b7615f435b82c681d303a44e740cb8196046a23dc9cf16b211ea186c23b0619038e4e7803d04d2038a22fc347099e1312060c9cf078e273c060845e8a13277c27081d9025d0d363fd87ff02310b1e3ff859f01fd05061a6829d058e0502157c45307b50a26157828882e327640b88a4105f9011e023805901c5141e2648de28a0b1cc449d83a08a0702344ed4501812207fa27fca4106d51136226890113b913f62e685cb023113e60838a1702110a8e151877513b113d64ed836f141a0da2277c05505790bde4ea82f713aa0134241831900b60a4a276c04b021d0c464ec82cb062113ae3bf83ec89d325f44ba4231846a284c11844dd828e09a40fe42f780aa0bda22ac79908a9135e13f817288cf22a44cd897486ab22a41aa43a3871a0a5c0a281b880bf042c02f810686ab266c145897483a7171423341d1980e30240e881d30235067e30c8354813b067c04e83a2813f07f404f820089032764150830288f707ac24f443f848e120221dc4cf06cd059e441888f13d5015e02b8bf513aa274c5f081c502ce2ff46084283850611ea0e6c1cd0875085e1418216826b073409a43ff80ae0ffa0c4c4490311079622481e483db11240f644238892108a0b7c05702dd04a602b8166807f00fc02b8128817b015c05e436380ae00fc1b142cd80ae00fc1664005807e015c22480051a7d069601f805703490cee01f8057067631ca0f9c057007e07ca0f0c057007e07820f5c057007e07aa09ec057007e04f213bc057007e09dc6264419801610621bac28306e9086e141821a87fb0a0c1fe42198506086210ec21d087d10f610e843c83eb07340fa41f7839a366c0fb44d1843a374a264c21d1ba9130e2dc85bd0231130644783a0825b056409644bf8d0a275a075c24118c903a607589fd01d112f6059811a8067273c1e5803301c90b3e16782d5020912ee4ef86c9133e0e5225ccb850c422e0a25bc03f00ae078416881f306c22fd2193c325064e27a225ac21f05520c7a259c087047a0812185c9cf007a0f5c18544ab84ae345c254ccf91a05113e480844f13b9128e241848d0f3a105e49789268017015c20b84a917e6123c251800a895305bc005448f838a2f7a10ecdc9081a372a02bcba701e62ea201fc03f00ae062c10e403f93a6123c02b803f139e14ec10e448f93b2087402180568893112424789d8839b367c6ce81cd07b2273a251c1670179128623e83f0893f2e1408e8b8286a3014401883cc808b273c30d8533008a298c1e8404586a2273a017c02f008a0f3209dc933027505061558140853f0a7c14e88d5125e27621ecc9db11220f644ec449b8662046a03ec09500f9073e6f88e0282c7301c0e78c08829b0d845fa818c827b053409e8162807f087401f80568933340c68b402b81d200ac07241c5980e0714604449783d207e2249cc2f186d124616f82d90209123e65f877519810f764cd84e713b907366ce83dd1b3d04de0e68136890b35ac6c0407d80fa0f3a224ccbf05463302029c05308910ab6156814089030f1c1d8447f9bea381a0a1c143023511ee1ba821905220fec0f482bb03f10ed61da8a49076111de61b8c4a88eb15f407f40fb91aa03ec46e43518a66186c1a8446d899e05a2233c59d01fd047e229811e88cb02fc060810485470a8c4ed4461846228a4119445f80620c2a22dc10503ae1162206c8cd13be103446189dc82af051c0ab812c888f273c05f844688b3051c0bb812c823f237446d876f0c96047a22bc86f10f20ae222ac76907d9114e47e88ff023d11464e981c100760682174c9d505d209ba225c4cf06ae06aa185c9cf04d20c2a224c031018205e41e6429b8536277a223c9cf04d2020407244458e8a1c9c14b44078816102408243f9837a070408d42f184da0bc21eec3dd13b50fce33889d687cb353c6b443859a9e358a1becd291a7d0de667f8d12842b33fc68c4189842a06221b9cc5d18e50d9662e8c7886c709dc62343439866311a19ecc33189907ce0f98c22825304a45ff41ad97ca2ffa0d2c12917f106365f28bf8800b00141be8d2a800b00141bc8d14800b00140c681a5035a331a002c0051a01063619e818d07f2322a19ec33b07ca31d219dc2cd06e6317a166c27706ca312213bc27706c630d213bc1f3068630920f9c1e1067a303a0f0c12903e62fea0b2c12b002608bc0b2412983d607845f3402d801e0034094805104ee00b2143c3f3070905360a6840682c705345b98163059a2e2a0f5c14d03d60a1c5ba421b84360cea1fec21b07f90dd61ba83fc888737ec70544419bf2382a21fcdd71bd110f66eb8de6887736640fb44399ae2361a21bcd6f1b0d10ce6b88d84885f35bc6c2442b9a8e3572214cd1f1a69109e6908d36884707bc685418598fe))) (q (q (ReplayFast.packedGroup 6 0x5a22b0c13d0319157e69885248abb357c1c2454d87860ee20afc24f02bd0a561a382948857133c0468200884333e41bc433d985e30dc19e857886f308542b18d0f06f10aee70182ba84ab30bc16682410315094e12a8253064d01e604b807883db10840f64185830a07b2211c42108450a460c2842283e30a440f841e9852207a21efc3df0855152e1ef8d588a4b0f7c6ab416f82de158205ec0bd0ac1065e63e819689db304c2af447f88fe275a209c47f13ad0f262a589d884bf16fc12f43b5881a104a1b1c59113ad093623883c8822f09344e74049806e045c0e0804900d506261b181888767045c276430f899e07ea16ac347078e0ed20d7c38b035e1492027c2d5009d024e042830e80ff0314049807e86770cec0c4417985920f2c2a68a4f0765013e0bc804e824304842ae453d868e163a295c5870a7906be04c81ae8a03357c6b3426d8a5609b4512850107a514ae18484cf0a5512de6f589dd1bb20be4141437385a20cf21b1c36304820dca20fc347083d0bce3ce889905e5085e10c8217096d015e02b855e8a4f149c2af45639a5e158a1acc92f0d1a1a3c2a083588b2316cc3a4847e8b0f161c630430587960c122c7c3c3076d125e6ef82191be2086c7018291092d163610f830286572e140918b828577086c10b8291065607c415d81c68b171d1414b4127838201aa092c125024d1626099849a8b0f072c621457f8afe06222c1c27f020d16060f78df48aff0d0c1b9456f97c2274c4ea8bf5038a15ba2bdcd170ae115e61208c6086b30d6449341a7806e069a2bacc7b032d11366fe844d1bfd11fe35a872f052d0f2627883c908fd1426203850880b7016c06545739822157a240c323090115c6696856283230644229456f831a0b422b6c1dd03be04120ffc1ff144a08022b5c2d118710d0e1688342843b348c692821d0fb627aa24bc4970ad3085c19582ba8acf341468b45659a5a158c6a943319a460cc469244cd8d0a275a0cacc7703290f3e1688c39189501fe03f83ce824f049c4f443038606276220bc8a7082d11fe13584cc86070c0c501830085071104283847f0505155612b8cf886970de41a5454f8cb20f6a2a2c99513d512de10d832b096d0f76036811a8733226c1cc412d828e04b217fc3dd09c20bfa12dcc5704b63162236c9df068e11b2172c9dd05ca046225bc2910576125a1fdc3fb057504462a7854502210df62a78545096d0a0e2aa828286970d2c1be442b869610aa160c34b058100fe2a2803e86c715142a78362859b15142a782cc834b15140d2433b8a8a153c19d41f38a8a153c0f9413d8a8a04f2168c54f05a109de2a7854504ed10662a784188017153c0058c2b18810a462aa82908577155415d45638696350a2b0c54f1851157e2a78c2687bf0d2c6a242e585ca196c1ef43f593be0fd451d816887730ec450e83b8805b04141c580350059157604b8108809f00d402743af87160eba002c54f069615146878004800f001c4f4455b811a276a2acc54f0a8a0694168848f03e50d961b281948a37277c4be851a8aaf22c420b45558aaa277472789a71ca1155672784e71ca10d2e69c89db069634ea0cccc510331154e4ef88bd073d09361328a5f0499097e06183e70585096e12f825b02351546345817d13a9153e60e81db183d03ae6218c4f01d515361e585468a9700ec1948170862300ec18845498a0e37d20c5c3730311010e0c5804313a512ce13484b287670f9c05d83b28a8f0f9c05d83b687db04641a683ec88f721ec1ec83b883d715140f5847a8a8b2d040618b428a7b30e4625853c8a870d4468d45418f361e8408c44b98d761af408c4255843e095419341eb83d604f425c8b6e8a7f03cc46a4449832a318463b406786ce019c1b74195889206520c4c4490311065e224819688431124210418588920612002c4490009132e2da887b10d511ce4a0847313b10f361eb89da809f031c02783cc898f131c26581be8927277c3fe8394889f31940cc81cb09251136226844f023514f61208c60899b13341ea453993ba0f7c54683ea8937348c69280f10935128625089dc846308fc11c89e880c3025c03041538476054c118431b863e281c18d43139a460c4c6924535890e015418a418193ba121c0c0453193be20141ca447388e624c44e94449990a09b464140bd889202f42978bfc817b02f460a452f980e30245fa8a3517e510161ab836a825b0754202812c8a5b1a144eb41fb811a09a40fe8a3703f509d6458844a81a702ac057836c8193034c064836c848b273c0828465048906064ee84e104e902e60c080b8838701541f38314837f070c0df89e88a57046c186808b0a5301a428c805d0169149e5f081ad13a6304460981c517e60632292c3e709220b0a20fc2c9083d13264ee865d12920f7a246c16b02e510f604681fc883f0f0c1dc4139930a04e220dc41f0836315c62c8c4f147a310a10ecd231a4a095c3ef89d883ef07dc10e41e583ee10f20cac19503c905be0b78c14889302f460b421d899208720f7c4c91bc907b60f6844903de3432244c1ed1a110d460f68d0683eb365c0fa4271891227744a4848d13a909b613689d304e21d044e740b981720d42222c44513ad055e0bb815682cb00340b24141881205020e9c7ff03a510d64ee80ad01a210d20d6c3ff0359148e3d387a50231) (ReplayFast.packedGroup 6 0x7ac0c6460d868e0faa2ffc15b0bfd13e602a83e709f1135e4ea815b09ad18265fe8572892722a424943eb8922151a1f1c9dd07c62a4c1f5460793ae1d2414b458d989e31921afc79d06bd0dde16e858c833f067c1bb460586ae156c1b342b7856e27ac4bb89748b0b1e7420b41bd829e06f40b641bb809a07040dd451b8a36277a1bbc72f0b09001e6b98d7506ee001c2754601855614d22ffc9d5090e05ca2f4c68f069917064ef84e1057d057e0af89de89cb055422c42f582320bd42e044b5843e121c27284b48b1b0b8416485e88083122c02042db93b205242c640b593b6146404582db01691146239893108a10c06191830085f711cc29382fa8bfb276c04684cf0ba117e62a080748bef277c36784928beb277c36885308be7237453788d880b7131c02d45f185420c0a1ccc9a30ea2251c1cc45b18b62277a246c271091917be2758d748bbf0b242ef45858b0a045a1e9c57d07a517b62be81d28bd7277c45e82b08bd3105c4ec45e78d0a27540a5867b13a515be33d89d6827b04f42b7430185420c02067cd5303c615c2066c0cf019a0d9a0b6c9d502da28240dc45e5917e1e9449342b5856a27722d8c8b10b610e461c88003028517061a683f68b6325f40d545638822093a2aecdeb11ca37b2290c55104e229ec1b244b5896a046a28dc99b056229f41ca4135826a139e2ae8d7e86fb277c2b1835c8087010c4ec427793be0a2c1ad411186fa04444e9416f89ce269c4ee412982de301c05e812917c22f7c5198c088107020c4e74095802a0252091c621024500ce01989ce83e707cc13b40d781ae03da1b2c36513a913a62d889d487ef22ac274413b911e04ea0a5c2cb02950d8e2358362852b0a544ef439f8d0a275a15fc9df057e0fda0d5c9df073e2a2c0d542e392e6277a05bc34f016d014e16f805281730b8c05c4143828635ca08ac5c102290ac629089de81bb036406e89df13360ac200ec01d0032058a054c35712fa156c26e407591620d7a012c0a9004a01d20b0c31f00520c520a9c8b10a3501e60a985ab00f205822e8c5d113b5178e45485208b5b16b44ef45e182660e422eec5dd13b5177e10f831d863a282418f45dd899e07641dfc9db011a0d9c1b5809f0166021a1d6c9dd077e28b41d645db85ba151a2ecc3c5077a06fa11dc2a306cd05d611d81bd02e9050e6ba810d0285175e14e838a8ba30a741b341c385ba120c0e144f387ce015402f43d589e60f52074c06d06d5020e4ed83c701061744074836b00da12f22e8c9db078e020c1b345978b2e275a140c3e7050114ce51781b087a31cbc1e882650a66161422943b7818616fc1db4547878e151a25dc4bb13bd173e0ed86bf0681149e498892f13a600f44ec436f818616fc1854317890e015418b8534806711940198104822b0454293405b80ce016c1b745cd93be1ff425dc51f152212ea05bc083016d07e610f81f90b8f022c0ff45c58a02360a2e1c35712fa0fd21afc92f06bd17062b983610a4d16f634389d68b7719ec4e944eb90a2215c4f544e98ed213aa18dc47d05560c5213bc27703290a966bf813480a31afc274404b86360c64025805102360a94082406184fe0182168c08b05a207fa188c9d908d6006400d8310865b1a144eb4231865a08c221ec26908790b6e03282d08113273c0de83f904960224074425985b609622dbc14f066116c60de814f02d916be4be84678ffa119a295c9d70e4e1d0c14b426393aa05ec24183648407098c101418393aa120c02a8182862f291418b44ff93b613fc1b442d193b601bc27f82d0822b0ffc4ea8bf517fa0452227cc3701d6314422742d180de01941b4427783d60ffc5fe8573187209dc29582d08b070f1c2c4433b8d7a03fa04ac1d7061a02520e8cc430675026604c85828393026c0844163980e30240e889d306c227540b181c882b304140eb8159046916b636483948a63277c3fe835a85e721ec3fe82f28927277c4cd849286cb070402682e882771cec4bc813a867b0d1c298425f85ba097a168c1eb07fe2ff42b9818d05a20cf461782cd04820d922d5c019003600740b045a985ea132a2d3c319015a0c52230c213040109760a2825c87630b0421741f986460ca40fc432185520c8c1904095812a1182199c30d066608c2198c17b07f206ea12cc0b90209094e23283b083f3096412940f18ae207e419880f104b6062a0c1c27f030516960a885388b470a240e14087861a021c08d41238242048a28fc9df0d92147a2cdc30d026208c20e4c1c902351396026831885030e2c1db400989ca0a04004424384860c9a12ec1510d3205ca12cc25d04b2046a0abc1dd02ad045608a848f0ae501ee0ef807a8a53148c4354087810e14a22ccc0b306190646098806a829b23e447d8190829711ac0a54115835a15cc0a684ec80c3045403043af87ce0eba0cbcc61032d0d8e23988a7124d04f609e81eb16de0d8c5ac42b587d229cc15a41238246046a2cbc5b30825154e4ef86c9133a154a2cacd3107bd072e0c581cb04a915ee3e189268a9b343c12b857a83e3091c2a641c783e2071a2c9c1d908bd0c1601e83048b2335f40fa4589817604fa2c3c4891a3515e66bf81f483c7162418940b783c602da271c99b09c60a520bfc38b027d04b60bf812c83f3343c68283791a2e33e412b857083d307a40fc456394a6)) (q (ReplayFast.packedGroup 6 0x4440cc8575084e0b04085805504fe02ec1e388a7044e06c420b8377124e276417d817d054202240dc410b98860624682852f1ad610e408589d919f2187468783a903e9042e342827f017601541f3810b078e00f4164861d055e092c0be81bc8c3b09fc014841682ef09fc1a380b70a8e05dc0aa848106ed186e4538929128a249a30cc05905920bf230bc2c10865184e4ee86010d0a13522b0c5ed01ed06064ee840903010fbe2b083ef0319180633d89d289d713ac27d84d689d7276c26b834709d517c64ee8407030204122f1c097049616c211dc23b11b5163e164858e85bf27641e185f085b30b6416f809889db1a3c48e8184848713dc020c4df008105360a688de833f090c10f40df939e16cc06f819e891313b424445b7970a18f45c14049865201222d8c21f08aa046a122c9cf07960a7412240e78046008424d40e181c2039c18945838032006c24d44d793be1afc2d8421599f2108410a848883bb276c0ee822f09ad0b5e43c82d685070e0471e82828137026c27c44e5868e139222bc45705ae0ae2111c223045205ca15fc40d11620afa275c2dd0b0512560bd849487d7013c1274113812e044a05bc0b707d504e62758138833f03840cf457f988615fa2d7c6bf0b5d152e2db811a8a8b15ac2a5415f93be100427d815e81fb03f42a240998716026408241f18d1a09da00ac017002a0b3c0f845a78ae2122211dc5f306ae08ea16ac46505a914d643d879d030910b62168534805309c40d885a70632053c014428587ce0a120a0c1410501172e4ee89a505721dfc1f483e302a206c22e3c3c3059205fa2e2c58709550dfe6b9837f1ae916f6681852e8aff15ac2de43258ad60dca177c26f058b0bbc02dc32500b5059e162816705ad15ee0ad848702e5156628a849a87a3059c1e8452f8ab214ba2a6cc6d0a9910c63dc857a885b10b421881728a1314244ef43f1814a0fc2014c05f0051149662182410afd12ae2af84ab0a4916f6625854d84821122299cc2f066d12de2a684208877023421d44558382013403542f785ba0bda115cd030a65041e111822b020d0c0608c834d0efe11520cfc19f139d0abe18089d883eb352c6ec83791aa617146b381e5096e07d46be82af1ae635d40868597869621640f14321890e01541f38320830f061c2de89d4892b11ac24a44bb93be0a2c25d43138626095c4ec458b89da0f7a29dc5b30e56162a21fc0bf087d0d860d6836117c108f611e85c68a5f1494276cd0f1a2d0ece1f383b28943072c1a5447d802e00542488600808714ec02141ad835a15cc276852f03190f0634289d683230fe40c8811a82e705cc4ea42218192034c1e041b98442089c0dc440382de13841f443ad89b2137c193433786e6090422442ab88060aac250433393ba11f41d6423184620cdc186423184620cca075c1eb01d516260c683428a97310c1208c4b032d0fbe5b783ef16b1106620c8612856f22a415b45259a661492244cd330a950f7e69983de884f12242134559891234721a8c351084d14ce1a88d1c832b318c0ca4129825230ea05ec0bd187507ae05e8c3c801702f40054111822230e20d6c1eb03590ffe0f583fe87a30f444e74095803202520d8c949036114163ce853285270a4c4ea44e585921622249c5e313bd123624989de85f724bc17d4481929212321f9c48113b10b5e4c4850482a7054c4ef4093818a024a13cc2d713b1075613c89de81b3075427240d781b2035a0c2c899069a21aa08acc6d03d60ffc05e8b6f007e127c08a8597030a15d42e5855902220fcc5f0460d8f321fec1fb455997ea27545b7849f0ab104f65fa812900ae165c63681850aea183409e85ca8c27106c30981848c1b30f407545cb987a30e40cc458d988609042c64597801630f420d403f96de127c01f453d849603ba27ec9d707df1d242cb436f825230bc0058c3b083500a6014811a859b05dc0aa81b883970b340e540938692024a04cc3e7013106c60b5827113aa06c4517848c80a301444e785bf0b72030c07b880107ce276c142861113b10a16164853c81f3023426781d080830a141f7804080a322f44cd87230d1a03e4145897506ae19ec4e9861700a2156c4ed81d10c1a172c28784fd06de0fdc4ec41d183ba13720e5c1cb03a1185e05b89da8133015404c453385c2151a041c083078e00aa273c08d09b913564ea848702b6135413f80550a650abe6a583e509cd043e15789dc805300a402c810e8bfb20144ef45e9899e13ec20084c48b130f2c2c445558bfa276a26bc9db0bfa15b21e6c3cd0ba113564ea8055090e135a0c0c9dd05560602265c67b13ad0f561a489da84d7135413583c507a9125616984fb08c50a4e02a8292862b09a41a041738a6605ca119c411081e0e2a0cecd0f084e10a42aa8350815b09c44a4816b05d20c544ea8319015a0fe2037c8990f3a132c34685e880cf019c032849504650196037806506d90286050819c8bfb0f5c2fe432f865e08c2300c3e70c01070e0e182dd07ce015405682bc836f276401e846b07960b4c0db46158d0a275a1b0c9d517e60d843044613889e15d216bc92f0ed20b5a308c79b07ed09e61ae8a5504f1154e1ab84cf0aa506f60de89d48c1f10340b784a705c50fb63bf83ec8bc317840a145ef8bde35ca0abc40b02ad094e1e38252884f109c6878d1a831b) (ReplayFast.packedGroup 6 0x149407889dd1336133c020803f1c1e343c0498c6d05f237ac67c89d91a960b041ba82ab1aa6359c166810d05e6015413f83e7114e128c02f8584821b36241c08dd903ee07bc2208d731aea0434180819480bf017c0b98551015a0554248403f80aa09fc1f389dd05ba05ec241803f057a070c2d1811303fe022c05685a50661058e4eb868513a904ee2d9887b0d1a1a3c0c2412593b604ec14a816300aa27744eb83610d0a04941bb82710445049667c89dd13ae276409d81a5043a343c1b0816318da2d5c1ff8c2f017a1a145fa82a1089e15d42a1813305220d4461b81251c1e36241a381c507ce0be46f589cf08f637646af823317c20634299836d019e352a119c9cf0b66276429b873504f2181c06b8516843b0f9c16e8216834b275c4ec89dd0f3a273c43d81250b662264306886b0ffe03da0b1c9d70d0a2752092c9db06c2275c09d816313ba1a1402a8295024a0ddc1388222824b357c09d8295068e0d844eb8163043a08cc6c48cf913ba343c6368b5707fe30bc05e868517ea0a8422785750a8604cc14883511c1e0be46f583b9078a37641418c2f16ae0ffc5fa82a1186e01540e28b6f066e06945c28b830082088c26c812485070db4141412588f20492119c9d913ba229c34280550946276c1118294843b0d840b1813b13ba229c4d282dd0906168c26489db00aa120c1118294842f11b411982c282c7275c34289d48277357c67c8b5707fe30bc09980bd13ba27644eb82170d0a27545fa82a1089e108c61b8361038a343c70789db099e352c364899d00a2273c09d88a705f237ac636856f0a1a15d45f083510a86063416083730a660dd46818d17056e36240b182f107321684346868f06aa0a2c4bb8611043a03dc2b880911aa6027c6b38dd9059a0e0415d85ef072223e44a2854e82c7273c4ec89d713ba0144364821706c21a144ea850d056e36246a58cf916ae0ffc6178133017a2fd4150844f084631b42ba83510582357c6878543038a30dc2b78be1031a0dcc1ba82ab0a66383c4ed82f91bd62dbc6ec81cd088203846a98d67032a0b341c2838102c60aea070ccf91a06345c6178b5701c2273a15bc13b10f61e742c287fd0c36251c4358893056d085e16e89d713ba276c1a386c900a2273c4ec813b06c20f9c024847b13aa120c02a85a30a1a085c16180c5018e0ce4111845e842f277445387fd08ce1e744358977112e224c12882b9128a0ad20f7c9dd05f237ac2a48e07086613440e681ef042d06d60da89d48507352c067ccf913b216f40678282836b070402681b4842f085c6ef81ce86c309f44eb41cf93ba37ac17c81ce82c70d840b141959ace0b342bc819480ff01fc082435b82ae0faa189c6d110060e52101c23904050a9634781f082c733e44ec8d0f1ae635d4086837b10b2058a0cac5491c0e0a9424b40f19a1e065424c80f081d3076c0ec835a80bf276c02f809701160e941c980e902110956090811683670f9c2c74133817a09aa08ecb6f185e33e46818d17042a122412a81b30ae22e145c18133023a0c4a070c3790ae206cc0708254836733e46818d170365096e2cf809083970f9c1c582c2836710842b885590395038609980e103650016617834b01ce160c24d825b00090dd62af84ab01ce160c12d8448800b145400241e3970a2e0c28a863703c5058e0b181e309410db62ca858b04ae12a2195c32b03950d8619585b70bc10cbe1ff83608643277c3fe88bd0a3508ee11d81c6857715247038219086613440e68ddf03de37c415d42a1854206b2124ce0f0431067e124819e819f35cc08680ce8603165c1c242fb81760eca150c48f0c1107a607f81c6819f16f468182ab1a2e0734220823103d203fc10c8e070a920e0424282a11aea359c42c80ce850710bc24281cd050507be0f7844285af141c22142cd9ada360a155cd6b086d0a866b58d828017002c20e426b8016106a125ce3b06e908ee71d83fa846338f41ba42279c7a0ff207fce3d07f5024604880fe83eb22cc2e541d38a26275205ac5b50a6901a61f681188027004c21f405d80ba01a405a41b987de275a0bcc2cd13a905de2ff89d4827310ec4ed41158af62752089c32f046104461648320812b003404a410b8d1a275a04dc2ab13b9022629d89d680931a144eb403f88d209aa014c03f0c02276c1e3802905c201243ce87a50f4e276425c803d02fa0abc342827f0ac213e40de85e2809300a417084d713b60d1c2a34029807e184c453802913b21a3434780490112183404d85b30d1a14d204dc301069a12e423a827f01350226309860109ae276c0bb40498ba6175413c84c2805302ec1648601007a13ac309868513b60f1c01f808900520abc085839b00aa012413f8551037a092c089811a8217135c4ed84e4805316fc20b887b0d1a13b4014408989ae05e201fc0bb0c02276c01f830b13b100fe26b803f13b60d1c282402984fe0f9c02a8028807f02ec27586010c2602244ed83c7007e042c18589d8821717241cc84d713b60d1c30d88a7125e105c30682d70d1a13b434780f7097221bc0e9844508ae27ac04889950be608ec15186e702720db2044c6010c26135c4ed8176807f352c4ed84eb09ae18046368b5907fe184c0e28e0f16de00fc24f80bb04fe15cc0f583e700aa13e46af81770b5e1a1471e867b022a2fd426a8be103e6)))) (q (q (q (ReplayFast.packedGroup 6 0x1842002c9d70d0a002c002803f13ad002e00589db068e13ec00289d90346277402289d713aa09fc4e78187052613ec12f82dd068e0f9c23d8055030609f406b80410d1a273c4ea872f030e09fc17a82f70afa04841324041808205741d784c7081e0fd2022c9d9139e275c06b8045021602d2022c00b13b613ec1a382dd008a273c1ec83b8808b00144ec89d701be273c00584fb13b6097c1a381a313ba24bc45382dd008a047c2e18411081e0eba036c9cf0afa0a32005c00b13ad018e20385c080170014005803f8cf6274c347868d0d0a1afc4be835513ba1352012c9cf07ce24bc453868f0e5e1e7417a80ad0afa0952005c27d00161a144ea400b93b20014012803f16de09045ab83ff1886002c67c8c6d052209fc4ed809300aa07142678e0f1a96154433d868502ee2f8402b8bf513ba37ac0c680eb05f2017c2a2857f1a1e36241a88d030b7a345c16080f100c6354c084838103ee110411881c701fe08647038dd90a91018e5ab89cf0ae212dc0f18188807f27641e084d513ba0e6406b892f114e00fc34688a7125e273c2d9872f01120a5c2fd81170de61bc42be85410232186c3b488df11f60f4201fc0df139e16cc39786df0dc61b9425c811709821da40a6402580aa09fc1cf811513ba26944e7839f00aa09fc08a89dd09fa24bc34688a700c615444e7839f00aa09fc08a89dd0d1a276c04984cf09fa017c1f386b5068e1cbc23f852b0e961bec0378025139e11fc37d874b0d6a14ac34684fd07ce1cbc4ed838f074e00fc045809706d601b41c64025820e13cc0978025007d01be13f824300aa0d1c1fa835d004a136411483b90bb20e8a031c0c30b7213cc2a080ac807f2774453892f139e1cbc05680ab0a820f6c2be88fb11f2059c08b400593b6001445389dd099e103445884e1025d00164ec8361007e24bc27d89d700c62774267823d00de02b43ce8d890d0a275413f8b6f19f2343c6368b5707fe30bc05e8bf50542113c2ba854302660a441a88c37038a0be46f58e0f0aa219ec0de8be1093606342ca8337023a0384078800506c2133c11e803f13b224bc27d89d700c6277434289d500de09fc2a881bd0936273c056879b0d1a130c33d8be101ee1e746c487a105c201541f38bf51a1e0be46f584f109ee293c28b859f1a9602bc145809103fe08fc11c81130422074c18e816d077a034c1fc40af96ae07146368cf907fe30bc05e82a1089e15d42a18c37031a0cdc08e8b6f01c2354c084813305220d442ca80f1070207dc22084fb1c1e08c40e380ff0432381c6ec8548800b310c29280051aaa04241c081f70882352c09285811c0e086410d81c70ad2073c6ec8dde815b1a144ea827f124e06c42a8815505b202ae1f380ac80df2d5c1ff8c2f026633e401f8c6d052202f44ec84fb13ae018c4ee868513aa2fd4150844f0aea0d446878543048230dc0868c43189611241b68d03139e01bc6c485b306c2071417c8deb1c1e13c427b867b17c206342928421042a03c405580e706963554084838103ee11040578cf918da30bc5ab83ff054230dc6218c4b0892340c1b081c5031a1494210834b1aaa04946a540af8b02381c10c821b038e15a40e78dd91bbd02ae67c803f09f6275c4ec806313ba343c6368b5707fe30bc05e892f0d0a27545fa82a1089e15d42a18241186e04346218c4b0892340c1b081c50cf62f840c68525042a1084347868d139e01bc6c485b31bd613c427b8a4f099e249c2908135095a0a2c06c8611051e03dc095859d012212440ff807302260c341c3831d015602bc1b4413596ae0ffc617813318da0a4405e89d517ea0a84227857506a2343c2a18241186e312c224836d01e20be427d8e0f1a96354c084838103ee110411881c701fe08647038dd90a9104961f28134821b273c01f89d70b66276403189dd0d0a275427b8a4f099e0d842d0810d0d920bc40be868d0d1e0a2c30880f7012207fc19f8211041605b40e085d900e5043601f84fb13ae276403189dd1a1e33e4617868513aa2d5c1ff8bf5054230dc6368361038a273c2d9867b17c2063419b8d031a2e04cc14880bd089e15d41a8854306da01bc6c482f91bd6383c27884f7021a039c2b884891a9603c46a98109070207dc2208231038e03fc10c8e071bb21522086c03f13b224bc27d89d700c627743428361099e249c2a8827113aa0f9c049827f00aa05cc0aa8211092207fc04580ac8213140416640e7899e348c69280e70b06144408987ab04d903c66af82aa819f05240ba406386c2012426a403f93b60d844ec803f09c20afc1a385e90b261024205806280e707fc1b5859906cd018e0d7835f09a900fe4ed8cf916ae0ffc6178133017a04942c6842306c20434636857506a203c42368295099e310c4ee89d713b2273c13f809300c60a5426f89dd09c6133c01f406380c61a144eb406397ea0a8461b8c4b004a033c3ce813b00aa09fc1f388a7094616140b9855102aa08941078491021207fc03180ac804b0ddc248802500e6120202fc05504fe0f9c45384a300be1612086c9d70d0a2752067cd891abe09044ee82f91bd633e41f382171c1e31b468784490a8637641b680cf1a9503c64ed836102c6049467c8b5707fe30bc09980bd0b1a108c636857506a207146af89d71886273c68785430d0a2fd41508c37189619ec5f0818d0686) (ReplayFast.packedGroup 6 0x249a016c9d713a6001c06980430ffa03a44ed84cf047a004c00289cf0786024c164824d04860d1c01684d9094e129406c817f053a1a1402282f300bd00b600282c907ce004c02a80d300861ff4074827f13b6229c183812f0632128c01680e0808b0c0c16d8203064d010e021867b13ad010e4eb805b01a6229c02189df1336002c08b80f6808700140698013000e274c4eb805b04ae2d5c1ff8c2f017a1634099824118862f840d68477032e07b40ce8d0f13b6362417c8c6d0892161c021810b050a37ac34280450316159c0328013000e275c069868f13b600141e189cf068e0b241f383b70486010c049827f03b2133c11e824d1336002c25684a5051e0364183812f0716012c14e85d1055a09c429c8359045a200c04840659bb2057202dc00504ae001c1208b5707fe30bc05e858d18862f840d68477032e33ec68785430026274c02d80d31a96157c09981ed06a2357c09089db012609fc06f8deb1b1231b422484990aca04241c081f702b100b60098055000a0b244eb827f13b60f0c0e0832906061a142a8829d02f200b202dccfb000e09045ab83ff185e02f42c68c4317c206b423b819713a6004c6368449045600144ed84cf009e024c09981ed06a2362406982f900b614246f58d0f04ae12646ec815c80b7001c4ed84cf13a6076411e801304fe0014085805b094a0c1a02dc347078606cc164810b043e12b418180d90bad00960ec8024808709fc0ec84e1022201e2012c30700822404201401393aa1a144eb4007811227544eb8077000e01544e786b501a6229c285868d0a4619ec4e9817d0c36269439780f10b7e001416483e708fe14ac34780f7028a1d2c034834d0efe0094138825d085a0f8c0fa88fb002500963bf88a70cf6274c4ea892711a210b41f44007827601dc4eb80070d761af4291808913aa09fc02a89db01a6229c19089cf0b7e001416483c3068e013c1218043004a1a3c2a880f700d206f402d404393b6034c03b8321068e00141e182c913ae001c35d86bd0a46076c04489d504fe229c4e780b50d1e154407b8069037a00041518303043e025c0328067046e05540bf400780ee275c346868f069a02244ea827f139e05f40de805513b6034c45383210b7e1cbc00282c907860d1c1f3804f04860a5c06180250086343c5ab808917ea05341ff80eb13aa07144eb867b17c206342a28c43079e01dc00289db01a60c842a6858704ae09fc3468055139e16fc26a872f052e030c0128cfb0932169c12181eb04d607b4214817d037a37ac6ec80f10b5e21846a5861b0206159408481e501fe01b41b1847108de251c00380aa80db001416483c9028602aa021c099139e16fc397857d067607244e7857d00da099402182af0245026629180f700d2016e00082a301320c0c02d8178815702ac2c840c380ee275c346868f069a273c39780f101a616fc44c85ed0e8a14a429180f710e2186c07e81348157357c6b340898d0a275a03bc9d709ae00144ed807701860a1203bc0ab13ae273c0698127082602242a8874713aa05144ed8347000a0f0c0b1827102d60b2408583e700ee09bc18c84f7058902ae08c89d2811333ec09389cf082604645f080d313ae273c04488a705f237645ab83ff024e1d1c5fa814d03d609ac636829113aa07140dc811d0aea0d442a8800509fa2dbc4d28d890df6095c16484d51bd6343c2a18d4b019e12640f98b85170614542db86370156043a09ac6030c1609ca093c9db000a049c0618284824f275c0938c6d16ae0ffc4eb86850cf6015c075857502ce04f409a81c517ea2f840c6857f084e13546f5827f0aa206f41f389db000a0154164825701a6022417c8dd909ee0d1c1e18d891a1e161c0b9800502c609c4177831882e733ec24c815c824f19ec4e9403b865200ec09340898d1e02220b3c00513b6042a0b1c0d3114e273c4eb872f000a105c3db843107a60d62044c6bf011104d64eb868513a904962428124825f087c0a7819f046904960e68381024903fe6ec82f905ae1524097813501fe071a0aec0cf1a9505666ec82f9024b152416b8125026a08ea067c5a70aca040c08480ce81e32624078413b93ae19ec4e9411f8cf6275a031c1d909c20a6c1a780628207357c08f4101890a033e0e68381019d02d6347868d0169033e2a482d7027604d40f440138202040c067400d801a004a0a6c3ff05420cba09dce07044d04d67038248825f383c11841259c1e092a090c5950555047e1ef82aa823b15ac0cc400786fe001a031c06313bd046633d89d6822f0c4c4ef410d8d0a275a00ac01100290256010809482170f9c20f4107895e1274364825b0ba103c643e892d0741039e0ad84870375034e4eb868501a5038616f811a81bf0f9c0ad804f08fa0c5c06f842508b5037e2d5804f022211f4186815881a7275c4ee84d50cf6274a016c0930059033e128887110d502be4ef880111720b8a056c48704c101164ea8bf5008902264be868d06a901be144831c808b07142c44005800a0764022868513ad01164eb89d500aa09fc4ef89d91162011408a89dd1336002c18980f6808b19ec4e9403f93be00fc1ca400593ae1a1400289d7008a1a3c2b789d309aa07c44ee4045800a275c4ef89d90d1e1b3c147828b0c2219ec4ee89d309a901060a780ce807f2a440f3401d96de0074195400b9002)) (q (ReplayFast.packedGroup 6 0x275c014868513a9009601289da8073276404684cf04d2027c0e88033079a0b4401e811b08ca1864077402583b2010c267801f000e275c01c867b13a60d1c0468025078e01ca012c9d70cf6274c027861513aa275c33d89d311621484012404f93b214842ab4025804a249a01cc9d7009e0d1c021801f000e023426782e10f3a18544ec89d507ae13fc028806f006614640fe82010236087c01c804d05fa015433d89d680ab274c22a8191031e11c4051804b09160d92027c9d70086007c003808d099e0764028809e806701b41b5401f809e00ec01989dd115213ec02a89d300b200ec4ed8347078e01544e9803313ba22a44eb835712ba25f42ad807703f6007c51281d9010e1a141314059803a00ec4ed834701f20c3c02282d501e60a7a02ac67b13ad003e007801105ce094a027c00913a619ec4eb402b813e00aa021c01d005900ce270840109f6164c4ed4023851e277a010c00900fe274a004c9d700120cb44ea401f84d205242e7844b03f5006e4ed83c70bb9002600481d913be1ff40ed8089091a00fc4ee816f02b6014c04d81d680130224014826900a6010c01989dd025a057c3fe80090032007c010808706ae016c4ee815b025a02240298105013622c417f40098112010c01989dd025a014c0af800902b60b740bd801b0112010c01989dd025a014c0af87fd02b6120c16e850300aa103428e802313ba0e5c1c4807705fe0882011c9dd0552008c18f804f016210d4307835707aa13d200dc3f900c200dc02680e704f6006c04081050cf6026c18d81a109b60f8419a401b811200dc134801b073a0e2418882f301c9006e0268089006e006c24182dd04d20c6425a831b00b2276423282f301d90186014808902360c54281405b817e01f412788b10a3e0bfc04a405593ba0aa424182dd0666034418f839707120322021c48305f602ec0e1805504fe01842a5403380ce022401482690116022402980430ffa120c014826902f6016c241808900a600a4134807b011200f4235802902f600cc044803d08d609a404182f3036d020e0bd83f9035206840a482eb04c6046a019c08301120f2c01e844708d60b7413483230a060c1426e82990065020e1fc867b034101ee4ef84950ac60ce40ea8081017e118403d405b93b222a428183410402137402d80bf0106093c03d820d040e06ec4ed83c7077d020e05f812b113217dc4ed85a907aa020a02dc0890052014c021850309ba09a40fe820111521ff44cd889909060b740bd810500b60b7427d824f067213142318209041e1a140c9816c80b717dc02d89db0b520f1c12383bf06ce013402380a5054d019e1ab82b300ce277a045c019003e00840434043805209a44ef84fb01160eec19c80428117277c0408353017e01ec100821303a9022600280d3005a00ec4ef88a913361ff4044848d05c6276c0ed8357047a120c16983e7038613bc02a827f0652152a01dc4fb0075022608689d480ff19ec4eb406593be22c4032407993b608bc2aa4077880a02cc302406f93b6134c10080d506d501b6059813880d31ff44ef40678ffa124a015c36b0056146425e406593be267c2d6405f93be02a4249405b93be20243688394805300a4016405184d216ea024c473125e24c42938048809f0c740b080ca8097274c4f481bf08de0682024c9d913a60bf410f8149013a0284102404593b60f1c09c40298052275a021c0d9049d00ee003800505a6275c4ed83c3068e04fc06380c50672179a016c9d713b61a14016800709f6001c01689d5008600140a58411081e00ea021c11f13a500ee1a385c6805b275c4ef86bf054a034a00ec9d700521a144ea401387620492003c00705920012003c00713ae1a1426589d313aa015413f817d06e1001e265801d0026275c2e6803b00aa276c06980070026275c2a9801d13a6229c002804f07ce0f0c1a38043043e0c6425183e700760154002800713b6274c069801313ae154c02783c3068e010c10f831904e2229c01685df05120ad44e7801d0b7e0b7c08d80030792114c23983630bca1a3c28785170aee0b1a021c08b05a217442b6403b93ae1a144ea402d809e11f41ad856d0085007600e867b13ad007601689df1b12034c00382f916ae0ffc61780bd000a274c5f081ad089e276c63684190aea095c1428045038a01246f58d0f033a13345fa818d064a15342c38d4b0b8a37640678567003a050c30b8d5f0201007602a800516ae00ec07a801c80930d1c1e18157028101164eb868513a9010e027815708fa01fc25a402d805a19ec4eb402d81a6004c4eb86c9054a00144ed83c313ae034c00388a700262674364833d077201244ea855313a6093427b84b1095a0144168805507ce07e425a8319063a09c4144853902a2196c22c8281005a1a3c145402d80021a3c08382e4804b15442284013802619ec4eb401393b6001c01689df099e07644e9801304fe034c4538005049a0f9c1648043029e052418381b1040600941d6806e8087001416483e70026274c02789db000e024c1e180550086275c01689df03b2133c11e827f01a6229c10f831909460c0c16f829d07f204143428178805b274c009827f0086276c0698007114e00143fe899b01d201544eb802d056217d42fb868506ae148c26a823d07ce01140be81bc808b087c16485df06320a2413883e9119e) (ReplayFast.packedGroup 5 0x3dc011800300ea2754014807d04e2275c02c8019000e004400e802580b2001c15281ab022e2774302816f02b60092015c9d70d1a1a3c25d401d84d2075c1df83570355006600c8053000d006629689d48023276c2fe80110032076c0018dd9000e09a46178d4b04820c244eb80650d1e013c0308c4300460024044854106b219ec0008d8913aa018c2a8827100ae0d242c6847718da357c2ba844908320fdc21389dd1bda343c0ad8053036a171422d82470286004c03880928033276c00e85fd0022001c0298018803b14b44ea4019868a17f4003824703ae0254273401182a6275a001c9db000e276401e8269000602344ec83d7059202ec157853c8007000c003801d04d2276c046814913ae01640fd808106ae06aa001c007003a09a44ec802b13aa000c00c8053000d000e4ed8347003a000c00389d903ba077c01589d513b603e400884cf0aa209a404683d7007a0dac0198465059e03bc01783dc800700744ed84cf000e10f4079802b13aa03e44ec80110aa209a404683d7007a00ec09c836b006601bc02e82a30236000c228803900aa021c20683b513ba236420a88ff050e0bb42d88131070500e600389db003a023413489d9002203e401e83d7099e00ec019805d023600ac4ea806f087a10ac2a8824d08ca13dc07781310146012c0cd803880770d1c4ed402b8d0a275a00cc9db011a133c0ee809e802f276c04684cf068e0f1c019400981a600244e781e100d2010c29885eb03b60d5c00c82690d0a2754029855b0106276c12383c700e600ac00b8047009a27641ce83ab09460c6200cc67b13a500264ed8069008614c42f581db00f217d402885230a62076c02181e1003200ec1e1867b0592274c00480070ab609a4024807680f301e4004807f078e001a03fc35700d2002400386850ab6017c4ea807300a6091a03cc67b13a501de290892680772764002807f05f500ae01e89db061603040718245074a0332007c2690382069a006c4fb0076003427d803b068e133c0078076802f00ac1b340118022005c03c401b803600ea04ac4cf04ea277a022c0450075014602885f680db01b406e403b8076001a049c4b3089902465fa89d500520dba031cbf513aa00a46178128803b0074016401f803e018a045c0ad13bd002e00589de811317e44ef4087803e0df2041c0a913bd02062e789de80eb01d44ef407f85e6277a03ec55713bd01ee00f83f480ef007c1dd406d918a277a033c80313bd018636889de80b722a44ef40599162277a02ac01f02d1014646389de809f1b3c4ef4025814e0fc200fc025009e007c02889d3000e276c1a380f9016d014633d89d6809f))) (q (q (ReplayFast.packedGroup 4 0x444ea802904d2006c001800713b6003c1a3800109ee13c400880450546005c49788a70032004a00dc01b13aa277400380530052133c04680f9009a07640c085f1022a07fc232820702c900664ea804d038200dc01484cf011a0c3c0ec80f303fe2364089890100d6166c23c8137031e0ba2009c01113aa001c4ed800f068e00a4134801a8003003c4ed8347002227540148045099e001c07c89d70006014c00989dd000203dc0958105014e01ea000c0010c1a0b52009c01113aa001c029800f003e276a008c68513ad003e4eb8009001e001c4ed8011017606ca007c00713b6000c008800f13ae0164347879b00460f1c00c84d703560d5c30281fb028e03dc4eb802301b604ac08b84bf04ee04144ea89dd014e0294045400f93b6000c4eb8007078e09a4046807d00ea154433d827113aa004c01b800f0382051c00e800108ca03bc01382e8803b275c33d800300ea27542a880070026003c0a3807d04e2276c1e3868f0032004407b802302560094082401393ae276c00383c70d1e00746368cf9000601d4048829100c6275c02c867b00ae27540148c2f089e15d41a8807d13b600246c48007078e24bc00c82690022352c00087690056310c12081d7077e11dc6ec830906ae112429f80fb11ba16f46af84b3072215742268012803b) (ReplayFast.packedGroup 3 0xc069800f004e275c00e800b01ed000e002800313b600b411e80130786001c296826305a611ac4ea830307e605c414e830d023600340ff8041011e021422e845a8027276c016823d000e14b44ea817b000a120c10f84e904fd0026069800f004e008c00980188007276c00280070596275c001852d000e00140c180150395000e0018008804f000c13340258006017a011c003015d002e001800a803f000c01f401d8006045a00dc00300d9006600181aa802f000c2fe40138006008a008c00300cd003e001805a801b00c401a8004800700044ed82dd03b2008400640018002274c33d89d68003003c00389db068e)) (q (ReplayFast.packedGroup 1 0x75c0018259000604b401289dc800b0084000400393ae000c33d89d28007034c013800303b6006c00f89d7002203da001c9d700060d5c06b80088007) (ReplayFast.packedGroup 0 0x113a619ec4eb400193b6000400180050172176c1a48345002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820009040000000080000000000000000100840800004a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820009040000000080000000000000000100840800004a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820009040000000080000000000000000100840800004a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 58, 79, 86, 91, 100, 171, 206, 212, 215, 229, 235, 250] 0x4000820009040000000080000000000000000100840800004a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
