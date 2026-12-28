import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2bf)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1021842f85d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x18e31461883)) (.fork (leaf 0xf21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0x1021e42c839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x17a2e45a835)) (.fork (leaf 0xba1542681d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c698b3)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x13225c4a889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822e45b839)) (.fork (leaf 0xe61ac33863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422744d81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1762dc598a3)) (.fork (leaf 0xba16c2a81d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x19626c45883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x106151) (leaf 0x87)) (.fork (leaf 0x1111a7) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe619c32863) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1c23746689d)) (.fork (leaf 0x10d18f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3646a855)) (.fork (leaf 0x102a03) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18c7112ae)) (leaf 0x1ea2d452835)) (.fork (leaf 0xbe16c2781f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4781f) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be35c6785f)) (.fork (leaf 0x13625449883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d81d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43582d) (leaf 0x124818))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1161ef)) (.fork (leaf 0x17a2744a81d) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1021842c821) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3446788f)) (.fork (leaf 0x1021c436869) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c631c61883)) (.fork (leaf 0xe21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x17a2d452895)) (.fork (leaf 0x10c15d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744680d) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da344668c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd219c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea39452865)) (.fork (leaf 0x1422644a889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e635469893)) (.fork (leaf 0x1ea1d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc4c839)) (.fork (leaf 0xe619c31823) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x122814))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x15587a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xfa1742d81d) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21b43282d) (leaf 0x12589a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10e1d1)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5d03a)) (.fork (leaf 0x1d22a453889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619431843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12223c46889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e821) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a432849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x116a2b)) (.fork (leaf 0x13a2644a893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c456831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x16e2d459893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e470881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842e851) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c6384f)) (.fork (leaf 0x108a0f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32829) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1722d44a835)) (.fork (leaf 0xfa1742681d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x104131) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc35867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xee1a433847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1722dc54839)) (.fork (leaf 0xd619c31823) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2744d895) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d63346584b)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da39471865)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x1622a453889) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xce19431823) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x11218f) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021f43685d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b3)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x17e2dc5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xea1b434865) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a625449883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744a88d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c63897)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xba16c2a84d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744681d) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ca19422825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x85)) (.fork (leaf 0x16e2bc53827) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746d89d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1021c428831) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b235462855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44680d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0x12681c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1bc33827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2ec5989b)) (.fork (leaf 0xe61ac31843) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107145) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c31847) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619431843) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224447889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61d439853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16629451883) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0x121892))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422744d88d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bb)) (leaf 0x16e2cc53897)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e23c4580f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3a43c86d0d41a630849052)) (.fork (leaf 0x1021e43b859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1a432825) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846f8d1)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x107147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16a2744c895) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f470881)) (.fork (leaf 0x10f1a5) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1021842f859) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x10316d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xde1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1da39452865)) (.fork (leaf 0x1422644b889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224446889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e31c4784f)) (.fork (leaf 0xee1cc29833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043f841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x1762dc59893)) (.fork (leaf 0xfa1742d84d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c6a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d638c61863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x107151) (leaf 0x4f01e)) (.fork (leaf 0x15229c52889) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e45b8b5)) (.fork (leaf 0xce19431843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11018f) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1d439853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x104a07) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 97, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18ff1862e)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110a1f)) (.fork (leaf 0x15a29451825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744d81d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21742d81d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x10218428821) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3446784f)) (.fork (leaf 0x1021c434851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f899) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x17a2d44a835)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744680d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc3384f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13e26c4781f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xce18c23827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ca31452865)) (.fork (leaf 0x1722644a889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1f22e45b839)) (.fork (leaf 0x1c61cc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61b435863) (leaf 0x122894))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c698c7)) (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1558fa)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x6704e)) (.fork (leaf 0x1622a452889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619431823) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746689d)) (.fork (leaf 0x14224447889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc29833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432829) (leaf 0x121812))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b9)) (leaf 0x1722dc53897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c69893)) (.fork (leaf 0x106a0b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ae34c63897)) (.fork (leaf 0x110a1f) (leaf 0x106605262))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc21742d855) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023c470881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1021842e821) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021c43786d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22644b889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1942a835) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f22e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ba2744d895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438861) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ba1742d84d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2444688b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1ea1d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1722a453889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x11518f) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6588f)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea35462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2b5)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3646b897)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622b448831) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 2 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x1e62d459893)) (.fork (leaf 0xfa1742d855) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619c32863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c23746a8cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3446784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x18bf102ae)) (leaf 0x16a2944a835)) (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee19c23827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61b43584b) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xee1bc34867) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6b056)) (.fork (leaf 0x1722c454889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822e45b899)) (.fork (leaf 0xe619431823) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224447889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc39833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bd)) (leaf 0x17e2dc53897)) (.fork (leaf 0x10815f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x10f1d3)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba15426845)) (.fork (leaf 0x1101b1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d8c423437384c220343b7876686c3062c258435f83e22e5a1aecb4907710d6e4bf897904b10d66312897f126d0d5e1d083a304810d560998135048d0d4e4b88b9a86a30e641ca824086970c7c1734349873e0e74120434786e20ddc1234345a066410a16cc2d91d190d0e16c8e8a86830b64744433f85b23a1a19ec2d91d090a9e1538da486730a9c6d14337854e368219ac2a71b3d0cbe1538d9c85730ae46cb43278572365218ec2b91b250c6615c8d90862f0ae46c742bd857a35e2189c2bd1aed0c4615e8d74861f0af46b9430d857a35c2185c00b1ad10c261658d12860f0b2c68843058596343a181c2cb1a190c060aa8cf0858b0b1467042ff858a337a163c2c719a50b461638cd08577330c16882bb19690bee1688cb085f32e443c742ef9722193a176cb910c990bae5c8864a85d32e3c17c40c1971e0302059cb8b01650b9e20683fa85bb04ac5c942d99d02000474142d783da2e5a166ca8d151e0912164c7b318521ec2161cce919d602c60588b9c85831a745cf42bd9ada09846b742b99b1636340c6c78d031a2e5a154cd7b17ca35f2153cd9904ce366a151c6cb173104766ac8d5717ba34b2089cd410226350a005c00b1aa635046a1815700160afc1658d53023a340c6898d2500160b2c0aa8d53023a355469c8d3b1a5a348468882d71a01055e68b8bdb1a3104766a18d4119f22f4467d400b85b204741658d15057e341c1648cf7058a339c0ab82a705520ae415e82a30016410481f8c768017002c64242a38546324a15ec2c119390ae615e8caa85530ae465d42a7854e332a0abc2c319b1047616582bf02aa0b141638d291a56345c68c8d131a06341467c8cfb19e63384669811d05760aa46598cb5195e328c0ab8ca0823b330c65e8cbf023a0b3216cc2cb057e055469e8d3f1a5a0b546928d131a0a0b5e6788ce9179633aa16acd2d1a2e2f5c68c42d185a2327c12d8ca085a30aa465142cd8e4e2e4a165cd0904ca342a15fc155059233d20aac2cb059a0afc15d82a9198a331c65f8cb3196a32bc651815519410b361638cd485970b1467142c985920b1c1618cd685930b1467242c7999a000c66742c599b6097466e42c3854e0afc66442a785720a9c65c42b9857a0ae465442bd85820af464d42c185820b0c81f903d18e90b0e0058c8285830a8c64842bf854e0aec65b42a785720a9c65342b9857a0ae464c42bd857a0afc81e903b18e50afe0058c80857b0a8c64742bb854e0aa465242a785720a9c64b42b985720aec81d903918e10aee0058c7e85730a8c64642a9854e325415482b9206e40d463642b9801631ea154c2a319110a9e15382a9207240dc63742a9801631f2153cc8b05472e3c643400b971631e2004c009184e002a149c009184a002a141c0091846002a13bc0091842002a134c009182e002a003c00917fa002a002c005177a001a133c0051776001a132c0051772001a001c005176e001a000c001176a000a130c0011766000a12ec0011762000a12dc001175e000a12ccb91171a2ea2123cb8f17162e9a122cb8d17222e92120cb8b171e2e8a11ec00b1702002211dcb7d001508e65ba800a846f2dac005422f9626002a112cb0f0015088e585800a844329fc005421b94f6002a10ac8fb000d082e47c8006840b23dc00341eb91e6001a0f4c8f1000d079e477800683cb233c00141e39196000a0efc8c900050776462800283b7230c00141d99182000a0ebc8bb001507563d18006839b1e7c00341cb8f3a001a0e0c79b000d06f63cc8006836f1e5c00341b58f2a001a0d9c793000d06863af8002833f1d74001419d8eb6000a0cdc6b3000d06663588006832f1abc00341958d5a001a0c9c6ab000d06463548006831f1a8c003417f8d42001a0bec675000505ee339800282f319bc00141678cd6001a0b0c663000d057e32e800682bb196c003415b8cb2001a0acc60d0005055e305800282ab18240014153800e181c0024151800e1814002414f800e180c002414d800e1804002413d800e17fc002413b800e17f40024123800617dc0004115800617d4000410d800617cc000410b800617c40004107800617bc0004105800617b400041038bbe0022080c5c1001103fe2df800881fb153400440fb8896002207cc449001103de222800881eb110c00440f18882002206ec3110009036e186800481b30c2c00240d78612001206ac3070009034e181800481a30c0400240cf85fe0012066c2c10011032e15f8008818f0af400440c58576002205fc1a1000902de0cf8004815f0674002409b8336001204bc199000902560cb800481270654002409183260012047c191000902360c780048117057c000408782ba0002042c15b0001020e06e80048103036c002407f81b2001203ec0d7000901ee069800480f303440024077819e0012035c0cd0009017e065800480b3025400040578126000202ac0910001013e04380048077021400240398106001201bc081000900d603f8004806701f4002403180f20012017c077000900b60178000805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10c45cd4511884e085449844ff8d92240c38a893503220d6a27ccb9f0cf205f412c88e7140913ce5728acb120a0f6a26bc4311735120e482849d126a2b341ad81a103ba19e412244778b3215fa1d5cb93075610c45cd43ab80322e4c1ec8477090601140218029005a00fc5d080410b9e10a4572800304b611845cc8b9f14e222241d587130e221eb43d786c10382082c1da88e711d20664122819f07e22284428448395ca241457e8aca88ef2e4c09080350056009c5cb835f0a660fb21f8cba10b660fc21dacba1173e28144ff83a516ce15e45fb8582803300d4020802b0052009c0228b9307b2048400c8043005a096c1da847709ae127c24184f3173e29c438386e714a2296c2188b9910e621c444e881d090e112c474890113fa13e425144f395ca12745ce85a705ca0f5c1f183b88907000c572848309e62e6223bc43117350ed65c984ff17260f640908b9f173211dc5cc800d173e0ed401a802b004e096c2888ae5083d14465cb853306bd11de572890508ed13fe2188b9a89fb0ef460183be89f325f422144f3973e29c4572849d000622243d687af0382109c21288e704b219e420f4427832a109a241cb9f14e21c1c21a8483173113a612c835b1202234c49b44839492120c3d744e195fa2b2a26dcb970a6e0d7a26bcae5120a135457e8aca89ab2e5c0fb8be906bd12f613b84bc898f3ef42638fbe897b141c25f85250a9d12b63de87ae895340042d49002894725d4619897289071f8c3ef8b9f14a2297452d8b9d07f6110c1cd84831406287c5d688ab09432c045bf449f972e14cc1af449d9266316c498448d943e2eb2141d0110506404a160c4170836297460a8400803300645c982c109162e62240c481172511065cf844b16c61102245c8890d7622bc43941b3836606d43d542c185822e6223dc78b08950b0600c8b93006a00ac013848b00322e4c16080350056009c53b847b172e07dc5f4835e89172e6c1d68b970a7a0d7a244cae5120a2b2a23dcb930c8211ea243c81f103a0912225c9b5089512165c986ef0dfe1ce2241cb9f0fc61f7422181eb04b112063998c3d0e6911ee5c988a90d761cca23cc81b1032091223bc25b001a0ed41668ac88883211c4fe881b103223a4122426d831a09b41e1441b91121aec3894019803200dc016802706d600642188b9a875b2e6444488a90d7621ca1d4cae5159624345cc83ad159d0066020804300322b9401f80b1006a0114015802d004e00a412d890508820ea420d84748753110401f8045005a00a40588b99082e0ea45ce4475920a2b945cb83ed056e2e644448417076621cc56486c1059a06845d08245182a07742008a5d126511ce0cf8447833a2142220c019120a2b9401a802b004e04841f6841b95fa2b2a1f6c90515ca0d7c57f8aca875b22241d9871303421b041224019806e00b40138447075a173c5d08019031a00d401580330052009c1f683ad00320f640908b9f14e2009c0158035031a07dc0588041008a173c2188b9917422b9422043ed87da106c45a83ee87db0fb40fb4447973610c41b543ef973222241f7441b831a2e5c29981f287db2e64444841a875b00dc0168027075a0dac1d6843117350eb600c83d9007e02c40198045003600b40138029001a0eb4014803f008a02c40168447024211cc5cc43ad97422b941d68029005a00fc214818d0162010401a80450056009c12d8121173e07dc1d58b98875b0eb45e783ed082e2e621d5ca7111121c4c21887ad033a1b041d587ae8853292421443a987f20ea41fe4473882e0fe41fe8c11173911c60ce87ac888f00fc0588033008a00b40138029075a009c0158035003206340fb83d90162111c5cc43ad973222241d6444b93660912223cb9f14e20104022843115ca110612d800d11120ed43d687af033a0eae3dd87b9088209120fbc1f7172d06660cb81cb04b1030e4bd897d175903063898c3d0e21006600c8b98816b297452483fc8167066412c40198756111c450803f01620f6400d800d173e03040618019016a02cc5e683c317420e5c2e788a107862e8422b844987862e842c1857b16ce205c4234447816222241d580330052009c1ec825b001a2f3c5cf841b08622e6c22385cf17420ed457285cf1742107c5cd444795ca111c5cf80b104b600341da841e888f2e8423085b307e111160d08244841706641ad8259041624c2221cb5b16c22eb2220c90111d225b221cc4951806125a1f8cba104560fc2214ca5d173a0e5c1fd442784160962212cb9f140a319c4ff441f95fa24141668ad288370b7445486bb10e50eae5cb83d9007e02c4022801b005a00a4006841b179e0adc0908b9911120eac1f68ba1102a0dd45cf441b972e00d401580270a660d7a20bc8890755104e3d58935039a0d6a204c87717310fd63b882451202235c49943f18b2a16021f7c81510ed0fb605885cf07f20e5c05980c1016a174406143eb937209121f4cae507cf2bf41f2c90515950dae5cd836b180a0d9a1b5c36b17350f8640a8ba087b710c45cd43d98d3e2e7a1e1c81506e90ed64da86c1103e19da1d9c88907210ebe2be8ba0875b0eac16e83fd0d76297438943ab94921b24389439d973e1a7c06043918c4e2b943d6438f973609641ad88e712e50e2e24884990136130c1234377972e062c29982d683d727f40f58a0286eb) (ReplayFast.packedGroup 6 0x23a40ed8a04836706541058710818307340d980c1173e072c458869b0785072e0e588151731072e0d980c1039a1e245cf8b63005201140208033004e06845c98131116a2b943ee884f03961ec21e1c78907862e620e6c0c108822e7c34d81b311622d8c290825b08e2000c0f582590e8207345cd84310e721aec5cc447196c626cc22584790f16211a0e6c52111622e7c34d81cc88832e4c22080c1173e00cc01480270342096c00181b3172604c445a8a71039a1a4c12c835b11ce10c448284a2888310c45cd4193832e064c38841cd973e073423d844083672b940d9444989c62eaa0d9c1b31731110e5cb81f717d20d7a219c0c31269107e1ad8905126907365cf8b6303d6280c4fe825911d2066c23c884c8367030440a8041111200d402280030056009c12d8b9f16c6073429086bb11461a6c0d98847031a07dc09287390e8209640f584710895073640a8889172e0684019802700522e4c09882b7081106ce0d981cd109d0ace3b88766845f261c29a40c1973208bc5cd8029007e01042a482af004e01140218037000600b412d80c1083e1484218842f05662b940e042b395ca22a435d854704b22e7c2a487af0fbe1f8c25084f3032a079c3a382b30a86110a159ca0713661352060c22f173600a401f80410a920abc0138045006e000c016825b086610c42178b9f1726030422486bb14a2296c4db871b0e8a1d0457282b28a8f05fc0c887388a870a4c5bb8b1510f512862a487af0fbe294452d8483173a0e6c159441f88622e4a20dcfeb04ee3fb2159c8a9173e2e6c0e087af04b21f8c22182b30a7e0da417b8a0714362bec5d642b3973e110c5bf8bad1436281c47284d4845f00a40208549055e06840218033008a00b4013825b0836000c1598b9915ca07043d787df0fc6190429088a90d76150c12c8b9f11ce1284580822f14a2296c2418443175a26dc2a342b3972604c41598b9910e61b04572841e8837106c5cc454991122e622a3ca1b140d1286320852111521aec250854382fe064439f452d8ee20912250c25906b6239c482897688370abc020803f008a000c0168029111214b4290841b089222a435d8a5114b61c6c5ce8b9f0e8a1d041cd8ae503821ebc12c87e311ce110c5038a1b175a0024250452d855e00cc01480270342096c5c981310566222443986c115ca107a294c18f04b10abe014802b172e14b40138033034214a401a82ae8a77115c2c145358e8e2a02157cb97031607dc1578b990d7621ca296c889173114a65c982ad026111d60988b928343068423a44ff91122e620d0c1a1008200a401f80450032010c0168ae509fe2e62292c8b1116a0b72095cb93179e04aa27fc0b5111207045ce84ff09170ff460883f8834306845cc4475803200dc016802706d5105e78b8f2c87db3e1c1348f8887532bf456942c1a01a14920d0c029005a00fc0228019082e0fe41fe8c111739066600c8041008600dc01a8045005600b4013825b03320b045cc8ae5172e22241d983a911122b941f6890515920684453887710e605ec373824503ba12721d4cb9b06ce150c5658acf121a068412286c102f621c2160c5290082010c0cc848b1742006401f8037006a0114015802d004e00a412d8b99172e0b0420b8b9308ea30545cd840106ce150c52e83a88a53009c0168019006e0dac014802d007e010c00c804109162e8402280030a522e6457280b5120a24d44bc888909ae09645ce81910a5a1b2438a419989162e842e78027005a00dc00c8b970a4e122c5d08041008600fc01980450052000c572852903322e645d08ae5016a13cc0c88b9d0a5a240c49a835b15ca22240e04199816a2e845c9812b07b20adc5e78b9911122e7429686c912061c5449a819112f209640d9819910a2205c2cc83970827115c2bd4199926a25e40cc84128a5b0e5c1fc45299732105c1fc83971739135644486bb090e21ea245c52d0916096c0148027005600d4019801909aa14a2296c019006e00b4013836a85fb151417e448b8052009c0158035006600642458529972e2e4c09582b71732205444484088a4f2e6c29b836685070a0c80b45258506405227ec4fd1739148e4578b988a4329d45cf451f921e24ca1f8c45107e1145e4548b988a23164c2c144818b062fdc2bc444583ca1112176c48105da1ee43d744f391121aec38a41e783ce07a449844d79112070224fc957129a24d2176c6e50dee1ce2117c35b120a24d20e0c7af03821eb20cac195093d07360e681cb0f5505f65d08ae5173e222435d88af07661c5424087af03221d1417681c10ca2194c12c85f90bf614443fe89bf0ff608bc49a8931121e24340f38a05074a05f44de44d595ca241426a8b9911121aec4578ac910f6207c166449f8a220962220cb9f088220641ba448b893e2e6444486bb115e21ca00cc019075a2e5c00c80350056009c5cc848b03ee2fa41af448394ba29241fd4449882e106c52e83fa875710a420d8b98803301040218045005a00a4001825b17260f6400c83ab089206742798afd07b511265c98121006a00ac0138b9703ee2fa41af442788522e64572888907661ebc0e084d7076b2bf4241419d9742173c5d0842917322b9444487ad0f5e070428b8b9f14e22e8424e842709f2115c24e842717422e7c1da88e9048a06745ce859507e20e5c45084488a2f))) (q (ReplayFast.packedGroup 6 0x3bcc1bc8ef483e309741cc81f08aa338a442d8e2a8a9f18ac49c421f8fd2087c12c854d800a091a2a5ce67056e39922a4ce371c522fec71545479de6260477a454387f22f5420145358daa21ba294c0330c8a2e4a292cadf083d07d60fa8b9689030adc45088a3172e2e4c29e806f05ad0f360c388a1172d0ed659f8b3917590dd65a48b9d05c612421b4cb9b062a10c41da430b85c6169c248430785c6164c2484301880e10ac20142d58d360dd2165c5370352141215bcb9905960adc4568b96859722bc5c942bf8d361cca15ec48117410ae61e68b9c85530da45cd42a788ae1434248415584b6184a089c90515ba24ea088cef307123bd2005c2a90a4a0a9c15c82c51b120af418383010016055415f82cb1ad2355c6b58d1705aa044468c8d590db633aa088ccf11a0a044c68c8d171ab2355c67c8cfb02221c7c5c941139a2634046888d271a72044c6a7430186023484185811d1a690c1e185811d060e34e46a8800b1ad514966d38db0855337146e185251b660aa2292c2c51b0a0c9c19c83139b4e36ba162c3130a4a0c146a882c5060e34ea292cd67060a352c6a08d431aca35645ef8d56860b0b1469b8d3505aa0b1e15d8d1c858b0aec1808d2285770c142928529058a0b1c29182ba8a530b0c677452588f633fa291c5250a462e4c65e8645197d14965cd85250a462e4c65f8643197914965cb8cbf00ea32f2291ccbd006632fa28bce73000e39d2288cead000a3aba284cebb0a123aec1968ebc8a132e6c4848ebc89f313e45c98f7b086e3df227ccf7b0a423df2279cfd715ce3f6226ed02305264092184d02b001240b2183c3011a4e0c2423d82bf1a050c0618384dd05860c0226ec47b1a0113565cf84d51d420bdc74f44d597363a7c4768ea0899b113c1c544a9830207ec0fa44a1972e07fc030835e88f733e41ec8cfa88e7355c6ac87550ea20962238ceed1e023c0c7798ef51dce303c76e41f1814a02620f6cb9703da023c0f8444797422d0c4038b2e888318843da442790ae21541ad441f959e317c56443f59f7a13747df43f19f7a13347df4043972e1f4c021816704b1010e5cb8043036a1f4a1f5c05f00ee093a1f1c08300fa093a1e1c57f17410ed65cd8347048e018c1b543ab950a2a1c122419997261cdc0cc83678e860962114c22704520902176c229013101c60728b92806700cc0388b96855f143c22c84908503124c0f3c4c3098a091a0f1c46f08da09020efc5090a262eaa0edc5211725067e4c5899504b106665c98737031e1cca0bcc27d048d04c656e890d159101ce1278bc704a501160b8843880871f445cb4041898a05c424b403f89762fa425a403380e6191c5cd402d973a0f442cd82e5076d00ae5cb8b9b0a4e14dc26d836303da03440478246805326ec1f540279732207443840198056009c01a8019075a2e6444486bb10e6148c221401982f200fc0208037005a009c12d8b93008600645d085cf15ca2e6444488ad076621cc43b819f0d8209144868acb15fa078a00ccb930066009c01482dd003204c2021cb9302f22e8401f8041008600cc0228003004e00a412d8199018a04c45cc88a71112173c57284d710ee204c4088817048a24341f18431086e2b245cd8b9f03be079454984e90d2616540ed89fc83c72e6c218836a83b716d42be41938d7a28f20bcc179173222240c941d989522e720bcc029004e00cc0bc80c5033214941f741cd9732228c40a88748397222443841a19446287412c419d921a2a34564417982f222245cc417982f2064c5cc41958b4e0ee20c9c6bb1146205443a417b90ce2eb20bcc029004e00cc00c8179172e2e4c09888b507dd05e65c98131056e2e64444881510ed04be5008b9e824b2434499410386b624d2060c367173500fe01380c1005a00dc01f836a81e337846fb40b59c520a04715403f807e011401480270066068406080c5005a010c05a80410a922b945ce848b0382078a063cc310e7903160978b92818306840208043007e00cc01b8035008a000c01680270052096c0608ae509fe04940e081db018a2e8457284290756065428b852109fe1eb45cf869b03b205ec0638ba10756067421340c785da2144423819316ce09640f38a050b2a11441d28582818b076c5d084ff08522e4c0988ba115ca1eb40bc80c503962e6c21d81d8818b07345728195173e1eb453880c7173a12740588103048a0fd43b78773076a114425e859305ca124c24884c10a1603145d580f101ea0eda0e6c431173505e60bc8ae50e22073438988b5055e064c0c78473048a1b045cc42af95ca0d6c482893482f310c45cd4125805200ac01f8041018200b402181a1006600d40228003004e096c157812515ca135c5cc40c782f213e2062c0c5018e092a0e5c195173e127453888d3039605fc12c41cd839a10c45cd41cd973e12740d98a710399076e1f88ba083b32e7c0ca81db121a24cc46981d904b205fc502417b82f6067c12241cd91a614a40e5417d88a21442092cba108520f0c1d58521173e1a6c0928ae5088622dc0e68b98824b110c092817d17310f0e5cb8ba108522e4c09882b717322b940e684311735078e48186bd126a1c543a0835a83b7076c0f189328417281c61d8a04839b2e7c4448a71093a107c0d981930d26072c0e68811088e1eb20e6c2450d8219e438941cb973e) (q (ReplayFast.packedGroup 6 0x17622b1cadf15a5116622c85628cb705d428e82e3061630642474659808e03ac0d3803c82fb05f45d046579742166411883c28ca72e742cc80a5077119465d08595045a15ea327c2db059d19360c285bc8c9707ec0ff82468c8f02b41dc429d95ca107a0e6c29d0399012602481b1007919161988333048118f65448a8b048918ee061885d06b518e654488e90bb918ce5cc88830b2118c65cc86d9060917e67908f3c8bdf3be478742ff85fe3b8a2f6cecd1dc5145e7668ee88a13145c28445eb9c5e39122f4ce2f1c9510f621e8e188bcf381470c454b9c0a387a197c32f1bed09a61348dd28a8b36e46e9451184d2373226acdb91b990cf618c854b1df50c6617f85111dc90bfe26a82ff06320cf474b44d589aa3b3a17fc54505fe17bc72e45458a4617b472345238a4217ac7184521887a17a470d443d887a179c703443d865e148c6fc432f861a14846f1430d84d20cbc6e74269862e0c346dd422f94a209a4117421f87b610f210bc7e7042e087a159c26115162074159426d87b20adc13644f394f2195a26ecb690f21106e5b88998872715141c942bb857617e2168c2bb1a8e0b442798d5e862f0aec18b84dd1a91076620d81d88beb106c2fa45f18be217d2317cfb91f9118b67dd8fc68c533ee47e346219f3a3eb230dcf9d1f5518667b583408c2f3d147ad46159e863d6a309cf451eb118467a18f588c1f3c5c797460d9dde3c12305cef11e0918267788f068c0f0cdc76c42d99ca20b62302ce5305b1180e7138e3a8c03389471d45ff9c4e38f22fecdff1c21002e0058dee8bf7002c6f645f99a8e0c5a15dc5f90576347a2fccd1b1a650c2680d8308867340641844327a036407a189d019203d039e0738dd685f7039c6ea400b81ce002c6ec42c585f636f2073c5f906260ce419380e7058a361a2fcc2fb1b8117de17d8dbe861340741844283a01e0a0a0eccfff03b117d67fe81d88ab73fec2ad45f39ff2156a20dcfd5083517c67e9841a88f73f4423d44f99f9e11ea1a1cfcd06850d067bc8340867f3ddc19f43ed9eea0fb427c8f8087db0fb47c6454b9dc2144626a8eca866f3a7419b43359d360cd218ece990639142674a831889ab0cf428485111d26135475145118a223ac2284c5091d7d0b6673182d8861f398418743039cbe0c0a28bce5b05fd0cf62f7833d0a2e39642a58e688a2f145c73b45ef9c8617b671685eb9c2e17a670185e79bea148e6ef85219b960cbe1868db6862f3574168430d89e6148419783171afe356c18645219b4e36a2279cd4509bb346c69742c3995e0b0a1a2ccad05850c261a2830909ba40a2184c30920610d161a284f309ba409a279c309205d106e20d8fe909e63f7a20dc41b1fe511ee23d8fe709e63f7223dc41b1fe10d0e1a18fe509e63f6a1a1c41b1fdd0d061a084f91f090d061f68f90867f0cfc27c8f82867f0fb47c74337866e0cfc26a8eaa867f144475c43378a123b1a19ac335066e135475443378a223ada19ac5091d890c7618e833509aa3a9a19ac5111d690c762848ec286330c6418e84d51d490c762888eb28633142476042d985b20c642a58e708633145c73f430f86860c3c2a58e6e861f145c73e430386820c0c2a58e6c8607145c73d42ff867e0bfc2a58e6a85ff145c73c42fb85f60cdc0738d8306390bee6d38dac85a30b4419a8319061e3602168cda71b550b0e181847b05860bfc16882fb0a4510ee5458775101a16e21edc521172610ec5cd8a71173d0bb64878915120a0f6c1fc425d84ba02f4176416384c206bc0c2816285270a4c5bb43e595ca0f9221bcb99115214d20edc5e7086e076a2f3ca2d07fd026612e80e1017a02621bacb4306e914ee5d085930a75179613082b2808b131402245e394ca29c45378071080100260048b7e8b03173c56541a384ce13140c081fb02e2068a2becba10b0230542be412b825603120f5c1eb173d128e2518b9a8bc321cc5cc40df84ca037a2efc5811741160e2c18ba0800f001c45f43b987722e722eec00111a1176e4b68b9a8baf0a4c2eb45d990ea2e622eac8711731174e13286b48ba327fc5cf42f9831a0be2167c001059d17161348a808b8725d45cd45c192e62e6a2dfc96f173516f61308162876f0edc5ce43bb87762e721dec3bd17390f061e08b9c889b09a422643bf877e2e722ddc25d013100f612d803c83e707cc5cb41ef83de2e5a044c003011116e6130876686cb0d945cd45b585262dda1b6c36d17350d8e1b18b9a8b5f280c5cf459d93fa2e7a2cdcb2f1741165e5938ba08b2321dc5cc4587965a2e822bfcb29174104a60948b92824f049c5c9457b8af62e822bcc739172515de12e86768aab1cf45c944cf8e662e4a264c87917310c464398b98860b21bc5cc42c7801217820abc4c9099e2eaa073c31101ce358408e8d571ab2358c3a48d431a8e34c41638d1705463462073c555060a350c6a08157060a35042aa80e7058e34cc68d830308f60b0c17f82d10a460bec6568bc1195d055e6968d3102ae0b1a073cd1701ce34622bacf4703423d222b9c8711731009e5cc8889004d15b607780ed0481159e6ed87e51bb9158e22d8240825b04b45c9455d959e317456345238a463302182c3051a9507660ec90068ab707648024555860a3532161c2c319d911ee23d8cfc8aa73f8429f8fe28a5714e42958baa86f3) (ReplayFast.packedGroup 6 0x15443a2ce1d1c651cde313874484af169c05682568d4b13e43bc86a488e311c439b44a989522e5a3e8c04d03fe07820bcc27b02f11f061cb85990b091ef65d085b3045615f22bbc9ab135e0912240c9af0d3215da1e6c3cd090113362d382e10999055e09b813902ae0d522a4ce390a92385470e44d38b421b9412c444989a62eaa10ecfbd1f7e0fd42244219843208745d540e181c2038c12047bb8ef23e9a3dcc53705ad16d64438aeb0b6906260c484b4896314cc25847b38db21b5c12247b1973a0b843d347ab87b216723d4c81516c62cca3d3cb9d07822f241dd47a583962e623cfc79f17311e8e45188468f4301bc2934795972e1e54027cb9b172e019429b80c1009e136a031c063025518c63188b988f3f220c2ea479d96862cca3cdcb9703e62f0c0fa479982d21e5e14c824c8f2b01bc015479395ca2b4a150c2a104991e463198b968f1f2e6415b8815060918ce3198b988f1b12845c94785855a0b5a318c8a10c6118ce45086328f0702ac1de406b85ba01ac09347818b9e0d2a3a0cb9b0a8e3bf2395c41107361a321b3c74106cd1c7e171835c812f093404b82508e1304dc09c8baa8a53037412344139742164c209407580ea14a45cd46578a1a0c2a2efc07f00f6092a237cba10bbe11bc32b81e28bbf2e842cc85df0b0608b41a446578692195a17bc8ed05ee2e6a363c5950e111ad61a886aa8d2f16641dc408f896212ec047869689930a8c264469d94a2296c5d6462185ca1c7c2ee4345868a1b1a30cc3450d39181e395861886870d141a143ed8e560fb22fbc6b50bed14262608508863b130418e433589820cd217dc4c10c0d0b1635a82fa85871ad4162426985861ad413440e78d6a039a18cc6b509820b0c18c42ff85861ad426082fe887b1ad4161843c8a431ad41618520867b0b0c35a84c1067a3c3a288c2c30d6a1442291c2c30d6a148c722432f8d6a0b0c19743178d6a0b0c18b411d8d6a0b0c08e45fd801617f22f8c3450be107661a281d88beb0d142fa447b868a11ea27cc34509f1154e2a986208c37154c30d433f8e560cfa1a0c72b1eda0d023bfc5531f311de62a98f9a8b6f1b0436282448a5f296c2da42e585ca2e72158c5b70a5e10d415885cd058d1dce36086c505991dae0c485bc8ec322143b04767848e079c17084928ecb091c0f382df09251d8e2818fca8ec322a443d475f8a66061c16b475d83de2fbc0fb475b9c520a447154759902a10223abc31b064209023a8cba1102a2d8c2cb474d973a104427e474b9ab21d246ab4747973220545cc88a310dd1d1644887ac861b0b0c35a830d01e20cbc2b38dc88e7b299451e436d868e0bcc1b6473b814e09f412a4739831607d2375c5a70dd51cde76f8b9b1e023c0c39ac3791dce3b2476847339dfa3bfc1bc8ec90bd91ca614185f305821ca2393c8491892211a38fc901120e09122fdc3db14ca122a005c6b50bf61c7c6e3869f0e4e002a38fc2fb00151a7e37a8db28aa73e4c2358f94868b154c5cd8fe30d3e1c7a161c2c30c560d12260c4c117391cae7b88a5d1edd1ca681083088e4f0b1407345418a8214cc565472595062cca267cb6316ce160a0aec57902ba133a391cb930e821a3c2bc405d8032017401e45058a66141238fcafd172d1c763138ae503810a4e57082928e330b6c10a4205926a081449944b9848a1e1425c421585ea0b3a0f4c21503d204ba354c35b0d520962386c35b04b2237449d46b98d7224ea385c37f048d1c262d9858480132d840044707973e2d8c34d859c8e0b131c7e146eb815a1baa380cfb11f811bfe6ed82111bb9168671488651c550b462b38dc909a90aee2d085d6823b0aec08e82d08dfb3b4477346f79bb61fbc6ee46f59bb6080c6ee41eb973625fc0f546b59afa05dc6bd44b9859a1ad225ac4b5180a12e2378c31306711bbe7008e088dd705d412646e7826a2e4a372ce2910d238aa36dc175092d06de42681b7108d002657c80088da72b9456446cf8a822e5a2dfc32b064a09021a9cb9b0b7e31641a946cb8c6a16fa363cfaf098e18a47da8fc30d39130674782e51d2112fe26084be8d7f1da42dc46bd96c61a6c16a81b710991ace42986b28d7330b449c46b78b72091235ac2450ed616e2359c85917591ac679f8f548d5f3d547b346ad88622e4a32cc06d0cb1170e5cd835b04b2239c2e146ab88220fea354c8dd126d05863d681610f651a9e577835883d707ac5cd46a59f4e1a8e7da8fc28d4310c42a142b98572091a34fcfe10a823f8a34ec5f109f20a0c2f9831305820ce234bc157048d12fe25f8baa8d2b23a446b8a850bb91a4642b82588d1b0ffc60583fa8d13382470e41eb83d63164344468b95ca24d2344cb9b0c6e2bf41a941eb973618dc57e85be81672e7c5c9869b0b5e07ac059857882270d6c12c88dd02251a1e33e85768c4b189449a81670f5d1a163c48855109d1a060ea81bd109d19fe2cc857a8cf7143c16546798c4e2bbc49946778d2e15da33ac88910f503ae07480eb048119ce441887a8ce32bcc56b8ad08c770d6c431863a8cdf08c411686448cdb1a3c3a0873e82ab18740aa466b911a17622edc1ab0481010e2ed85bf03d2010a334c61f02a9199e22a8453048111ae548846b174119960b481870b79198e0b481a50b79198657e8ac68cbf220c43d45a98b52164c2c3465d856e)))) (q (q (ReplayFast.packedGroup 6 0x1bc676f8b9b1da63b9c39944659dba3b4c2388ee712461d0479486f082d305a4232455582a2053c1b3855518621c8a148ce29052238aa46acc390aa91bc679f892f1eaa3c94378467f97420e5c33f405b84ca096200cc01900b51bc679d882f1ea21eec1f68fb51f463f0c7d885f51f820a0c23d86f10be717cc160430d91da2354186434591e20d1230cc8f10c3117be47785ee8c1f23bc307441791de105a134c8d504d10bfe46a88ed05fd10f646a88ed0879148646a88ed0a41144646a85108a4723544768522823b235408e40f191da03c22fec8ed0bf9002e476800b1bfe384a141c8f105050b0647882c0925f23bc789492d91da37f2492c8ed1bf5248e4778f1487532b745418905075124860ba85950935031e063857880b7016c01e491d9742160c5fc857a92332e4c21883f8922f0fec201cbd908051a4642a8690922b05ac2de4911809622f2485c1750b2a1242484c56d07f10cf6364887a863323b447788d5063217bc479833c8e5323c42fa872891ff02d470a48fd9c6a38042f348fb95be2b2247cc0ad17390cbe47688d50a2203c434f832e8bd317a418148f7903a2a3c446483d97422d0c41e40dd95ba2a0c564403981ba02fc123402f805e00e422148f582ea22d2479cedd0fbe3b7a478d0090a7e402a477cf09173a0e6c78547a19726079c035842d086a12fa38dc7a117351c5e38b8c2b0e351ab615186bb0d5a122a148c291051a091a326c16b0c9923b66f888171be523ae5d08593072e15ea40bc8171731104e5d085cf072e104a24ac49917ce1252462cf511189239620a88d891c70adc18846a59eaa1a922edc7bb1f690a9e17182a6835b06b42ed45eb8bd61422470c2e30b261262247c2e3091d237e2ca82528e7705d414c873a91bb100460683fe91b710c407283fc91b310c407284008faf216c4d687d70801058e0b68162862f0c5c46acd1705463462469c6cf1dd523462c9845708262fe42c146a5905e1a9236dc50f0db5233e20880e507fd21c6486891304891d2e0ba8870862f0c5c08e874b1a85233612382e10715232e5cc88850ae523261818e331c91231e0578246918b0fb47d1455388a20c1a03ec3b900fa0f02181c553060514262a98508861f154c18746058aa6181216cc55305b10c662a9831885ff154c17f433d8aa60cf2461c5a702ea123c60c849091832d8c4038596917f09040b5866703ce10e245ec0ef00ce00f22c7c5890b1e1fe2238ceed08e122ee35d888510f522e65438812916f05cc26284968ddf38dc2a485510ddd22d62d3824c8fef376c3fb8ddc91673bcc77a81110e1522be04d8498915b2a2c2f248a984fe09e45d548a78176201244ec18d0b71225e43e889d0b21203e56b8af515a52036406880f0489224e779819f1de922465cd853d00de0d8a1b0c53d06c122365d0885b0b2d222e2d585930b35154e72b88991ca9039e2a980e7110e3742073c0e71bd1221e6ed8ddd1b922fcc6e3487f8d8a055235bc63d0d6d21e62e78877872e1aaa43ac8a11731032e12680cb049d21ce35d8b9288cb089c232876a90e302b414c824d10df2fd412543bf8d360572069c0cf01a60efa06cc0dd01b20efa368c0d707710bc617882ce86c316cc1b0434997420d2433f46cd8d9a1b4412247ff973601bc21883628ff308040fe8baa80f701ec3fc87ff01bd21b6017803903dd21ae7e18f3f1f6a3d5441787ba90c710c42df848a90370c5440d486191461aec43d485d9146123635d887a80eb285c246403380ea00cc5c942f785ee2e7a42dc9b7173d216659a8bac90371034201477991ae19e23b0c191103509561298bcd04a91c56714828d1c551c4e5ce83bf179a0f02301c8a3060917fe30185ff1c5238ac7108bfb1c29064638a81910e25186e36686d10599130615185d486830d04260431d8682186a181c30306390b161628de88aa7039c6f544c18ef2154a19bc7791f510cd619a84c1066e3b6a3afc3351dad1b3e19a8ed4867f3da419f453f96ce2e7a027c53f17362c0c367402b809e00aa3acc6bb0ec11c6619283950e31191e5ce85a70c8d1a563ac8b988ccb06bc3af4639921a1a52286c50d15ce107a224c9b30c710c8e0d2866480930c8c02443f19f7a3efc1f884488ebb1d745cb400994da00222a2c5f70a89214e4918921048908165728204908b2d8c2c3483d901615fa0f1cba103c615ea036c06d06c520ee31189388417082c5cf482f9ece0cfa414cae50c4e24ca412c64f0481206e102825890271dd42dc445d88ba117c12047f3886210123f1cb93025a2f0c06246078c0e186a20ec41d17550e0e1c187e31755190e3f98b9c80eb01d43218b96900b2e4c0968bc508e91ffe02f807704a11dfe7a883ed8efe3d8c1f647fd91121f9a3fdc7f506091d266ed82131bb905060a0874917251fe603e808304a101ee03d807f04a11fd6409881104891fce7a383d31e911fb66ac8d5702821d2c5c947d980f61f623f5c8a317251fa65cc888d0fcf0c4462785d48d5f3cfc357833e8fc73bcc3ee8ef487073bd477983830fc3151c5cd47df9de6303c77a438787060e1c5d547dd93020e1c5cd47db973222842c847d980fe093a3ebc40d17391f565cc8305187e1642361c84d188e212a0c1c4c5030612d234cc8050d321a1a240c6c30cfa2014240432d865a24245cd47d39c2a) (q (ReplayFast.packedGroup 6 0x284e0608a1181a20d8a219c9050865279e44489e68f8b0adc3e240b394d202ca246c8a3102a1232348c22b1c290dc620b861086df205c2ea4349930a0d22163c2b5058d0576179837106dd02ce0ae80b28d0305e41c088a883ab0754428868086ff03ac1fd4111930e1a441bf8111052217aa150c899054101ee0bc807b048d058e120822902c5283e4448a0a891b22242464a0d8ada01aa422cba1102a211212fc26b04be01ca505c5b70ba9281e1048246940b15b420042a190de0a82501c18b096d28064d8812693ff222435d85e093fb0ab41bb49f58e5211ec380cfaf098e1c0205bc1b113e9024e04980b70f351f160c687c505ad0a3e44182a085170a3c1458246864708b419142d185a21a7c4c549f791361642226c1390899264e4c98bac83f306040fc48499092313c42548a7841206040f7442f86521a82053c42f07f901ee053807a8e8b38243a2830285a315144c582d112490afe45182be8b7b06bc11681870b7903565c98133114d033e06780d506c927c60c084c5096909ee13d89f0921310c448449f5835e09024f9c62715ca21c449949f182e601ca4f7c80b110627b62ea8c410b2127a644289e78d9217524f2ce33061d100e08e87191a850d364f2833b069a100a4f2c33b069a0fea4e7c6cf139d1db63c3876d0d6d0ce609e877b0671278e35d899893c3226c42749df8d3621324eecf010c1d14262f585510a111b96284843d0aa217aa10bc6e50eb6085a4edc87105da09842b649a18b6e26624acc8b304ca224a1bccb9b1dbe0de44d145a386a2268210ac3250429126e28781750b4e126a184c5a312b10a0e14183088b5f16bc62c812e867b221419e49d987b21f8a342c8a110021a123e0c22b0f8118fe31f887e867f3d4419f45a18b4211ca4ebc0e50fe51e263af8eea813308d404c46858f122154342463797360d6c2e1863706a5214661d8850835715b43f94169835605a2348cedf17363b4c47f8ee71d920de44c3433990021a4441a431386260ce2342c85118761a123e9c7d3060527560bb85b888ef19fc60f847693a7307c2bd49d1823a13524e7ceeb139b3c0449649cb872e2686206891688ef0e5c23b4811950e20443b687870b7122ee40088ba8a973804704854b1341248e7a08f5491ff145c4c3892f0a8e3b7c2f642c19f820b023dec4510b2a1ef2465c80b0ee6232a284ce010a4217ac47f850890c320044b3458b8b5a162c2be4217842e376a392cb630e4908561d082148aab15545c946059112218219ac60506690b6616c833485f7181417d432785b20bea141c283064d0c4e14183128c1f248c30749c992463caa496c9231e510b16162892c81cf039c496430f9c9e0c3a492cde712491b363668b98935326a45cc499193222e62477c9951731203615188ee8973203425c45358a6a2e624ccc99917311ab636486ac91ef23dc5d048d191a22e82266c023003e1332310c115024618824dbc44f0352143c2824719936e2e62326c45f0c9910662e3841888a7114c38c46658cca2e5a174c2f705d119260198b910c910bae01982ea8073020c01c49c7809a04d40ff806101111a9679f86a4938b0e5c46749c390e22b2a031cb93026a018a4e0c39708221a323d1c69b0f4526fe2ca857a937b0d5416e49118642244212ec0a504b926ee076809d81720272291c1a7034a0902284c5230a11239618a841511ca305446d4911834e2442272c4e51f7917a671985e892730e5c44a49319e623cea173c39705cd235649c8c5d126111762ca845d0af506665c9836711aa0662078c0f10a95206e1cb881a8327243c53481929373164462085d4925f3bfc49749b78d76228c4cc49b1856e16424d5c8a10fa90d163dd834490a71b5c4294895881a10022adcae1112a14ba1a1c40f0575051e6ac81471aad0b060ec83430506156c19382c10611227e24c8be30925163644f85d88833146c2c68419054a175a4d4c8010d99269e44285b70ba91b36366860285ff11cc17f464d834a19324d2c2ad024d246e48d89888a6b228c29a47df866e3ed2177c03305dd1d0649787df0e81268e77389868fd7268c07287ea93470a8c18249a191fa02d4719499f92261fd24cec2cd0ab9266e726830e9333200444285d8932b1fd445187d4924311440f3892091bf05d446f499191421fd43ea498d87562b3a4c5cde5124926265658c69158d085e10b8ddc930f3bf44974985845a08c412049839e4a3cea4bcc2310b7d13962728fbe92ef20543ea4975849e2f84128497381e2382a4b8c0f10bcd1556347855492df3bf44978f2486ff3bcc1bf8ef48de31bc449744d38522001426948fd9c1623f24b6c81712d32e644b3c8a10fa9258600284728d471eec7fb86a291fb38543e98e1d11f90c0e7248302813b02742dd46a39f6a3f0c27c872889cf18a43dd86a30c31139627284e7048d038e31189348093019c07180488c9b08cc3264085810a12422f7c913090d0bfe17f83190bde25761bc8ec892b310642eb49578bda17ba4a9c17702c1252e5cc88150fb525265cc880b0ba925165c98a6f0d3615e22dec16d0b79119631484648f2724143c94861902a21824a1c78b0b7124fe3138ae5038124661ed8a690a851c8e6e38723172d23c640a8b988e47144439148ef8d761b2448c48ed88f61ca2399cadd120a2b4a391c0f10acd) (ReplayFast.packedGroup 6 0xc0c768846508e2181c496861288cb380446182db089e1b6c0ba84c71f3e2e4c4ba824b052a297c3d085cd056201bc0338e15130a179c7fa8faf1e6217ac23243d3973a3f2c2278b99102a222c46682650faa228c5c982b709fa2374040807907a60f6c21884751112174401987e7107e0e3c2db86be92230f541eb89b6900b2e4c218806f00d517067e5844f173220543ea8b97035200ac29982b70952228c5c984a1173a297427e8905123e219c44583b9119a0b6c132808100f20f4c2b6888911ba201423a87e707b600cc2db85d10b8220fc1ad86be90cf2e643ea82b709421dcc2ea8899110a05d42d384390072092a381cb9d05c6230a371cfcb135a2e6406c8815136a26cc3ea8b97035200ac53888a317261da444d88a518ce216c54186e314ba1c0c52e8a831f962e6440a87d5172e06a401582b70a66228c5c984a111362294196833106661ccc48f8af30ada090434e8b350b36219c05c89850b75219e3688a328e07245c2e7859b166a29b2371ca831f9603645cb8b99102a26d44d987d5056e228c5c98769113622944d68b9d18ce216c56e8293120a247c371840d063e24442d185cf0b3616ac59a83b901860b9449e86268dc72e6440a87d5120a2a0c3998af305262b7444d88a518ce127c50881130d2601d43718af300ea1a4c2128a61128e2eb449a88670df21c0c2e946e38fce174403a869314c2251c5d6893510ce1b7437185d280572e6c194802a893f1b140aa861d093d29c62878fca942326d44d9876d089500ae0158b9a8ed326d44d987631f9603644d68b9d18ce216c3b488bf0a1e012a3b4cb99102a1f544518b93056e3f2c3d28a0f05461dcc1308bcd014a02ac3228a6b14d2140450d834b07f601a45cd8a5d07b61e4c4828ae50ed1247e1308665048a16dc0198154838f2e5c0d482411452019c0e38442917f02ac5ce404b814a3f2c5cb853303522e6440a87d5056e228c5c984a11466012c1668a8304b622fa025cfcb172e14cc0d48b99102a1f5415b88a317261284519889b114a2f34503804b04c219941e682450b6e00cc5cd891f02a9012e56e8fcb0c8a06a40258a5d081a0a4c538840d14ba3f2c32285330b9e13ec1eb859b05a62cd41208a2900ce18ac2198a1094e3141423084630b3628a44848b350c5629c2025cfcb0c8a06a448b85cf09f6166c1698b3b166a09045148a05009618ac5cd8a6d086529c62198b9a94db1ccc579869c94d70a8c7e584ed15ce286c1a583fb00d22e6c52e83db0f2624143b44a69911229a43b8839094d32e5c7e584cd089e22dc123806108862b94313851a8ec726b45ce8c6710b602b45cc88150fd63f2c5ce841111ba1d8c3f389ed172610c45cd8a66917f22fc227833105a5299e5ce8411102a1dcc37986ed173a28f41dc82e505c62b9424e4a5f889e12fc21c4053973a10445cb859f03c2014c572849d05ca191a2cfcb9d1f961b4451e82470b3e1fe42ebc5c90bad1d8e5cc88888da32e747e584cd150628f436883bc8d573f2c28087630d5529667e584ef09da1aaa06ccb99102a26aa069c0d901a612da52bcb9d0822028c1dc411386b62414071811285e302ac12542d385a60bc24ebcc2b126d1e0e0fe820d0591167e5ce859f079e1e0a101c771031a275c101879a8ed32e6c1d988890c4e18943b4849f071e29560d98a538d26174228dc1ff0a3521fe489887e888f166c22385ab1199293e16d8492813b15b404e49e393c62e62502c431140900c60fa803105ad29363e28a4b97da07ba50cc2a30d921002506c41111b100ae5cb82b711460f345c9843100de00ac50c8a0c9487290c5d048fb950623ea522cba1135a290e4228c6b0ea10266051809892ab0bdc4aa836294833d0430b86070c5217c414185f309f228fe7e18fb50f7620bc4988f56947b16ac2cc859a94770adc5cc88150fa928de56e8ac8915322a412580af01221d720c4c5b30311168637285a10bd528d61e48baa93eb0d540ab89f494332e6c29882f506c50e2e50c824685bf091c16f838a8eb71d6c37f4251852e0a2412847ab8f5611d23cec80b0f39035615680d49153023404a875c86f70dec4544a33972e192c12381810f3528be5a1863d1665250e5cc887d1136176228fc8151355094e14a8252855f05d415743af875e2e82211cadd0a3d0aee21182ba9007200c4a142d18bee2e5c6e48dd105a128b67048e230ddd1f963f28209172d28ae196890f091501a615183f880b32e4c120856d00d201aa02ac05500b20fe2456c8ad141d275e3138aef0f6d269620889d690772b7c564457b97421654228857a8d7b228c35e470b92fe20ea05ecb93017a2692050c0a10e1528a612086451179281e22781e70db5058e22c816290bf217c31d46ff9bb637742b38b970dfe281a397c3d90e5e049a513c8150b2d064e52489ad0325289640a89b08a3708443d74293911e2cec14942bb8a360aea50fc397111928765c981e7097e0184155814305b9286e19486ac86d3006c00e801f06d10ebe2d983ae9433079c4fac2f30975264e0b984c50925263e16687928a17263c4c943098a16172414f83088f2f1eec1f68fb51f463f0c4fa470b82ea1e5a26fc6270f5d10be2e7842e87130e2438544d989b2137c38448af915e124250bca1704812846508871a942f2614070809c93632e4c03789b105b9))) (q (ReplayFast.packedGroup 6 0x1f9c3b9888b0b6e01fc17b8b9301fe143c2278045035214cc25088cd100a3b7442d87031d92098436289b706620ccc32281711a5a299a096c74f04b100e65cc81c3136a26cc5cc8fcb135a009c0698039150601fc17b8b9d18ce216c4d58287172e0adc0d480ff120a1ccc027895f1282247c25084a910fe04b445f80a5009628cc32281c709d60b4a096cfcb172e03fc4828add10b604b427784ed0a2a120c49a8626825b2e746338a8308963f2c4d68b9701fe1ccc027890515ba26d442d89b3025a297420689350c4d04b65ce8a83147a3f2c5cb81a911ba1b441de842d086a28cc2cf80830f360634409812d0d6d070e5c988a3050d04b60bb824a81a720545cc403981a600e46968fcb004e143c03f89eb1e923cc417b89ad1eba2e744da8c6710b626cc5cc89ab050e2e5c15b88a303522e4c07f8547120a247c2278533005605ac1a585051d920ca419883330c8a3b740b8887f00660d0c096417180fe3f2c4d689b5173226ac5cb828711462e4c2638faf1f3e3d744f58f491e623c7471f831705a217dc0738e0f1c2a3884377899b0d9e3bac780892d1e7e3d5441787bb1f6a3f0c00585ff066a182c20b86110c0e18a42278b9d0a1e01146a18dc918ce216c166888b119a1fb445f80b9065e16ec47e83031da23b9c4c38f251e763d441f68fa30e0211ec39489851fe905ae18b8b9913560b442fb80e71c1e385471086ef001617fc71f899b066a3f2c5cb8533089e2e742878045098e3ebc14388a31a862e4c0d48dc91f3e3c742e485cf1fea04b4019806f10fe3b74166860d1116105c46686110fda181c19787030c5223f476483030d9e3b442388ee7125a261c79f8f251eaa3cec4178f510f2d04b65cc828711460adc5cb835f03fa1e8421c81c481ff2e6c194812c80572e6414388a317263f2c5cb81a9056e0bdc5ce844f0a6600ac1bb818b120a019c2588a03123e09ac13a81e7117e16ec322882481a7009c7e580d303522e5c28f8b9881a7009c0698fcb11e203fc27b89b7172e26ac5cc40ff804e23c402940d980ca0d7a029cb9912ce014c3ea40d39f9613d42808b99102a1f544b38053856e228c3c640399f96009c287807f13f60bdc4d68b9d136a319c42d89b308221aac46e80391f960c7c19488f1173a2e6c7e5850f15ca230c1728627093a1bcc3d2403987f617342e484fb09ea193c01c80d31f96143c01c82f7173a193c20880531732205406c816b08fe11f452b8241003227bc5c940d98fa21e42029c0d9173a104407f80f503ce008404080a9173220545ce84111f96143c17b810f110a18ac38c89670fce2e4c5cb88670de6014c3ff40d989fa02a40f340d3887205dc0b580d3009a0364051824104b6017422582cd10062e5a06cc10f0e321b9a069cb9d1f96143c21c817102d605dc5cc88150d56104410c81c3173220545ce84111f96143c06b84990762222c06984bb01b206341398b930e4e228443341c3848e02a4040810f110a1c644b381c30fce2e4c3cd85b70ee6227210ccb9d09fa028c0548241048e096c3d882cd111503fe23f817108fa1e9c03e852880732e740ba80ad0b4e10e43a6824b01fe03d401c804d0432078206cc4b70976063413987a31731009e4d9802701b20e445cc40d98ee20ecc5cc402793662e744d6885b1f9603641e98b99004e0ecc1518177069613ec32b40d981b20adc14343d397320e4640a8a0e850f25dc5cc40d981b226cc4da807f05ee2e74633885b1f962e6440a860511121e944a58a0f17260a8c3628773172e098444580a5015619141438fcb04c219145cb86051726189c57282f7120a263c22789410c9e24d405b848309da29a2143cb9b025b14dc3ff40d993660a1c4d98391173a036416d82e50c4e2b944da807f05ee216c7e58819151e04b43028b98825b2e4c5cc8967172e04b460684f50ffe24143c98941126d04b67e58a1b02590e462db8b98850f009c5cc8815141d04b64ed8b9b126e250456940d9850e189c57289b300fe26b4633885b1f9604b41c881771732113c06c4287972618145cc41418ede1cda096c8891731036615182f7173a3f2c40a85b70ee6098444583b90922297427784ed0c9e24241768b9b15a6250449a407f973a319c4d6885b13663f2c5cc881501b21d8c3ea876900fe1e944448a0f05461dcc0968b99102a1e943b982a30ed226b45ce8c6710b63f2c20687810b3616ac17183b8825b0ecc38e862702ee1dc451e844f025a0b9424884ef14d504b657288a317263f2c0968a5d093a24cc015850105d904b65728fcb11ba13f41ed8431173624141ac89370342294c1ad407f9366216c63389ad136a2e6406c8b970ed229c437187030b823f2c40a87d5035200ac5ce890500fe2afc166861d12660b94461407f973220544da89b30ec61f544518d431a5a03645cb8dc9173a3f2c371844f035214cc15b84a9172612845388c67111623343f6832f135a00ac482891f10b61da42e0831705a23c7469683170bee039c7078e0b1c46152400585ff1c7e266c19a85471d921b3c3058417173a3f2c2278b99102a222c4668643004624143ea88a317260adc7ae8291118605d417282db0e1615b41e9840f080e05045c9807f050e01dc52f843502590506444846512222e4c0358067048202e42dd8231025a166c0a088330e22189a232cf9f0a96) (q (ReplayFast.packedGroup 6 0x2e7a0bdc17b13c2030a14dc5a50536103c2eb44db80de136a010c1a9004a008400e853314651ff65cc86c90ff9200e577861f0f590b5e52582d68fff3b7c5cd86090c1a2574367476382de1d8a1bec37d06f5013609a804d021d1fee17289328fef2d8c4ef40d18ffe034406047e79506107a3b5cb9b08621daa293cb9b01fe0ca4218806f01a2149a3dccb971b8e159c3e04723945a266a092cadd11ae0492348c6f31265182e0d487b888d31c8c2f343ed87da012a197c2f309860cba191c46906450dfe208837e8c13182430588f31dd519b62df87028c8338dc3488e2086c701bc29b836289ab0c5c26a404397362e5c32088b10cda010a3c6c3970f791cfe34d8a6f0e7d18ee40b8968847b171c2e58baa82f725f44bd823d02f618ea386c33106662612139c53f04e5038e1ad80e30e191e165cb818b0f09153e3c6854e8d430cb4482890f0d422e6a3e8c6450a851f066e8898a882b1d5c20a837e847338fc4cd42218472088411b8bac8d67229435947bd8b7e28323d8c023004a007c2c98720840b189c10247a79732228c2ec4683921e2b9434144df9c4238da1e3caaf15662eb209fcae509bd037e09f83c701bd134e0a384d28f2f0eac41d476197363b742a389a28d072924313893f0c4a1d8202dc7f700b50d9e1b386828f2b20542cd47918b5623e41dc4783809e14dc5674683910a1a0a3b5cb9b05ea2242139c18d04e61e8a059cb9311461a6c059466391461a6c0db4185830a198a1e4cf4707923d22164c8711591084e3c187f91756084c16447398efa1eda38bc73917411a0e34187168def1fb437b89610dfd19de54782cd089619da384c5ab0b260e7a06ccb9703fe0362268c6270f59132e0b6876a82af055c26584d10e11072e0e58b988f1b315449a4293972e06c40338292854b172415242bf972629bc15f446d91421fea15ec98508da0af23c0c451097e125a3b6c4b117251cae3958b9c8ed31e545cd4763845601ca02dc6f700b61bfa2b1c3ab0ac51ce654187388b5f16bc5cf47598aea000c025475394162e623a7c181048d125617084c3092918f631e8ba080330ccc00c463d8c7a1ce65a1839e8b77027c05c85ba88b30ccc19884590c89011602281708e6f16ac2c988448e672bcc57c86b288b3061c22c45a98a7e16a2365c42d080e237222cc24108b224522acc5ab0ab2166a30ccb9b12fe1b2a1b6cba10b2611441d741838b6611440c1424f86da091a0fac1f5049d185e7928f410c2e181c3148a3f0c311cbe349807514111ca62e783290e051c9640b880b0da10f0e5d089d307851c862288171848e079c0b8471d831a062c423470b859a1b4a381c39713491bae28780448dcf2e5c29987388dc7275c49d46d185321baa02ec05d048114160d485048d8f22dc60089928d7f26fc5d04155920e055235bc4bb172d0b161628ddb01ce0b0c6d98bf11bb900b617283b7005a28d2355c22b0d8d016602c8b9280ff118403f409d802a027233fc0b7145119664d58b988ca71f9c5cc411182222e6a30eca0f1731180e4d08b9888bb11745d0433982a60ce22f0c9ad0e491716405875880e32994038423d847a217a149c9fd172d035606a8b9283ab296c14941bd837a07522e0c9ef173116f64f38b98857f0afc5c9459f93fe2e622c5c9e9173115fe23485bc88ef11dc5d0455b91962e622a5c8a3117515264308b988a3f162c5d04515809e2c121cfcba10b36319c2bf4099873e026215dc32d12a90a9615282ba89eb214442744eb856e1cba26bc7e7173112ee1958658896327b45cc44ad967e156a24dc7bd17410856233821483b729740ed404b80963d1a247c5cf063e272a243c01f00361bfa23fc02500421bfa23ecb99101622144f643758b560dd45ce8c19091d0d167cf834488e3225c5cc4465950628da185c1750615118e541883c8617147418543fb944e2e821f6c2670ae907d60fa8031118d06565ce82e303290f4e5d089850cfd0ec65cc88890c4e2b9440e84870b6e21fc25685e0845f2854531822e855f169c16d82ae86970b9444f4059886201621a1cfc11fea23b2197c4bb17d612da178c64510f10b4e455800885730ca4506427d88ae19ea12dc0a507750866572862709ad071e57281408387103c20387f880e30f6c537807111b905c6170889e82d705d42d3886f11e904b613e82f081a7113c12381e705c2126a03fc5cf0b661f02025cf490c860ae201cc7210e2d00ae5ce82e30c8d009e03f8b9d136a216c4d9802705ee3f2c5cc802b102a0a8c5c9830501da0adc43a8b9701fe241448f856d0c8a118c16d82ce80572e6440a82a30c05009e5cc8039135a009c03f89eb13f226d4633885b136600ac56e8a8311323f2c069885d17260bdc5ce87e70b2226ac2db86c5056e229444d8b9704c21db40d480ff120a239c3998533128212840258a830e662bcc59d8b3514da2eb42e287530259012e2cd85cf0f02012c09d8623022624dc52e842905ca194c322404b972e14cc0d4825904ca28cc28782e1124100ae4d989b5007222647e589ad004e034c42d8c6700fe21745c989eb1e923cc417b8f5d00563f2c013850f136626d44d680d310b6319c5ce89ab117e012a015c7e70b2226ac15b8b97035203fc2a38533094200ac0b8816b1a5a299a0b8c9b31f96034c4d58b970b220adc42e8b9d18ce) (ReplayFast.packedGroup 6 0x2e7450d83970e060a9c34180688a2b2b2c11d88f284472e6c5cf88a3172610c45b188a504461f2c15b88850066130440282dd09d624a429e892d05ae21bc424818109ae1b143b986490ab22e742798b0912ee173c2ae851515ae067456489a7065a22e41b5803b0e4125de44b839f104616e2494c885038e189c572892902b61ebc0ce82eb0b6e13cc34c8b0911e6270a4aec95d0885088e4518b93114a2e6c3e5897705461b143b98649086213cc5ce8b091456286c2ae8ac9044614524bbc88509ad259e41c85b889fb020427e43778a020dda4afc9f107152576325856d100906e60e281b9088525561d7826e90bf10c442f45e1819a08f221acb430bc10b1e2d88435058d23ce112851488430b8c2c9807c81472e7421080a30e551a1e27586868def1e2434b43d19e8e0f447a445459da223ca0afc9730dee15120adc15f02b61eba49fc97301e11cc66a187311a8124ee0ce861c9273099c3f0492f9726079c0a28a1c925b062c29e82d692571df41d9492586522492034c0690ba9242e4db86650c8923ce39e88f2916f05041224847887614cc43746179e3a185a220c15f08811ea65798ad91595040e0e081028e6b15dc20143c1973a0b8c2c983c08e572e7417185930771112648084488d7f26b42014697939a1cd442340b5816a2322345c5b10b5a2eaa310c8b711991776056869687f31fb437f427583fe0194044426f913a380451642219da21caa0c8cba107f219444bc86be8247164c48e411584de09d4093409d9742261423b40298c8a26da000ca8d173600a44858001173e26cc3d48b9880032e7c4d988e9173a06445c98b99102a2d8c1cb89010b9e000458d85dd0c42245431388890fb602745cb857f0ada2e645cf88e91366045409186950f261a2c44d88a515e6076c110820a92172e645cd8901173e112447489b308c224ac58d862112160862495cb99125607745cf89b30f5124ae5cd8901173e23a44d98a8d0bb9245648a8b9c83232e7c537870680532e6c5ce8b990322042c09180290d92100c5cf4191891e2e4c451859e8207064408144039492100a493ced30a2d242e287890a813b249c04e44b38966307c25b43bf91460efa0aec53d00de10c40ae444991ae1122459c84d0d8621bc42547e191661f82440cba113661d4235ac9dd103e183a2c6c6bb11021632074c0e90d69016e02d897091e72734423881f91e63b9a154c2a918160d92031cb930862018a153c1770efa164c153410d821a045440f861c8ed72e6c00b80150b7e1daa492c32d0da5221e40b82b706090c5e18b898b124a221c26a42d785ae2e5a319c8010c6524a65cd8b990a02303440585c1110613043b4cb9308622e4c5cd8b97100a1da2490c0f111920c0c48fc0b511e1245620886469223262c34f811c920f25c434f830c8d0308240f74385809e14dc567437b86f60e140bc437b86f61a0247ec5b30456206247cc4d512e123c670a897091db189c524893491c3125c60084928a53238445785289197202c2e7863c823b04744c58925110e2742463c8bb0f711d062a289730ace1d046d947238bfa1c8a134c8bb04d1211e781892c8f3f3c0c4e4460f9e06183a3afcf01139118263af86088e7b1d7c77646cf8d9e1822395c6cf1dd90c3e71a830e860738d418142c5858a3832377c2c51c1d002e162800a81cf039c70645f781ce383a2f3c0e700150c3618685e68a8b0c347054317862e15122ebc3170bed047608e8544816702cc5cf433d90020cf222cc1a908b1093e1278b9a87b70f6c2eb42bd857a2e8216cc2d91731182e487884689b7182c5cb44cb89b62e5a113c227099516d65a985b48d5726b4395463f88a21aaa231c463174106ce0d98b98831f03b40c740c7818e2e4a010c021172d06161138184803303bc00c4521920e18fa201c9030e790b66362879e85a338fc6e482c51c2a148420182d905a21bba34cc9b50d311c8e2ff87228cc3241433047238e460b6245fcae5117d1bbe377899a917f243c56448bb823a17da458cb9d06a200aa455c4610a09227670a855109bd225e22587508ddf383c71086ee91170d54087487597321c4645189e28d5f0b14700800b1c1a17fa290ce15001618042ff85511c023832284cb9d072e00aa27bc2a30f490d16290850884bb3e7c30986070d5e0d120d9c8831291063e1cc825c82ff0ca446d40bd972610c405e409d925224ac49a897f06b606cc097818f02fe1c42049cb97035213dc199866f0c8a12840498357013a091a437cb97056e0634526486791420a1a430c64d0b7d217e18a893890bb08ac13d436386c62e6a3ccc0ad0b321e623d5c2dd07b61eaa3ccc22d0f310ff6200856f07f902f65c9806f0179214638a87588143005400689850141211e1968905141a2e6a41ec5c7081e0ffa41dc7ed028e153423940bf817e01ca419c7d907d61f8a3c2ca5d14620ffa226cb970a7a062c3c282ad00de292a053c3290b9a029a205c40b01ae11320c8c62703211d0637a8b9686f30de43a089868d1721c43454825972e1fe40d4879a903b216c5d043af97421654228822b075d20662cc87b38b9e11842c245ed930e24bc47985ec80572e74210802a8f0b2e5c037853d0f090d865cc86ad110a175217ac2f506c111b65d089b51485041608a8105021a2e643d9846c8baf1a6c2e845a58342))))) (q (q (q (ReplayFast.packedGroup 6 0x1d438c8b9280eb2e7c21c8b9f173a10440728075071e0c7c0b0832d072e2b745ce86ed0de6027c499438f922e21dc1cd8a4282c3221426b4075900201d43648885007221ea03ac075086a26da03ac801110616444418b9f15be1df40b088031736240c1df8a651002229444d85af0dae28e42bb8563102222e45798075071d16be44188010ba910d65ce8333173e0cc44008435013901d6420883f00ea16ba31cced10ec23c922f2c5e510de16422bbc5770c72091232ac7730ba919263b986990599002645280088c830c5444a46358c6a1d0c39f4159910a21fc01c81588c7b221426b46179736151c76e88d313ba3ebc2638f9f1fee3b443b0810b0c2d048e5d08397024517b636f86dd024916d63f681470e4116a631384291269168e46685a90715163e3648682892b1254123458386f23c922bdcec917363b742a389ce80b7016c2f545539da21d82175c2b7114a030c175420994ba10344808778829f1aec0a782088a772a14098410b8ebe207c3cf4107820e042c4d445299ab21d546ab451d9012162a00bc0170139111676e8b9b0f12111227ec87f0e1513ce4a786e280bb16fc02e43799da63b9c1bc44e990fa27da273ce2b10ca38a226ec02500461f8209ec13b027a224a0a9c15102a6224a25bc01b003a1f8223ac2b70d2911162a389cc88832e84405846d0c7910e65d0880b0e2d10964b98e3f0fa50efe52385b4847317dc3208238874320bc7fb84e686cf0efc5c9434f95be0d3a0acc15910f50d3e4418738869b00cc02787cf05ad0d1e019818d0f8e07ca13ec0f1016908ee2f68f24813302643de42119ba22442105c817101623aa104c15106cd027e17285dc80ab0ca42e7827c8073200401c8b9f0416172404f8ba10f960adc4428033098212c42ea86c50d82232c5ce80550352143c11d81fd03fe14cc22787a110de1dcc21c89d5112d015604f8ba1110a17543b9820b013e2e845cf8055007222142ea86c50d82232c22785330c4e2e74452889b096213042e487cb056e00cc1cf8709112e05041b9876f15ce2ba40c68787107e1ed422083b50eba0824106821114c223343d08265096e096417b834c847714cc1af420b813e2e8402a890504161b14360870a8417221426b409f8072173c02a8885120a027c56e85d51592080636286c10755027e02a803908a21f2c04f82b7173a164c1f289050066253457281b905de12440df81c90885027e5cf8c15120a22141d981c70c4e0a740e58ae505b21b042db85810f5e1ea422288e903ba08ec4b2894d03ae24f449b8a5d0d3a0f04510820a80a32e742c9851d05c610341e08421062a22bc1a3852900a20d3a01ccb9d00721f2c15b8033013e2e841d081a908c2110c4518b930b160804198833307a508062998ba1058e08040fe8461072e22ac48b8513080e1a2c2c7858285970ca416543d5824e24221d0c05507422b74482888515922a1c54285b70ba90e8604f8ba108a200e402a8905013e2e842c983970b062b943e582b700662b2c2a0894d05ae0bbc253889e824f2e4c21885bf01da049a05cc90501b9027e04f844f08d6015414e409f87421b043628039173e1f2c01983d516c602e428781a90d762e4c15182b70a6626dc48584a107321dcc384809f00890f561d086c10d8a0154482870a817328bc423844a813f01ac05c809f07aa13f423a43a1910a175200bc017002a1d5c2d1434d942a1092177c2e505c61b8a01ccb9d15ca2e7c01c82ef0d8a2e840a0844b16c61dcc2cb42f9930e1e7a177c885007225245d042a794a225ec49a412780ae049a0adc6c90d7d00e61cb834d0c4e01545cf87cb110a0ecc10c81c715ca0a9c0ad803911a214ec29f83a111461b142db82ef09d2195442b869309ba0be442543a1910a135a01cc34d038e00e4000861c869b2e7444281c715ca13cc4428055038e24ac1d9817707422b9448283970aa61aec2db8b9307ca0a740ee894d069a1b8a2a9c3971256164c02a8ae508a222145cf83b302ee0e847ae821902b615d47e580391dba151c79887cb1b92002c39888bb1ba2244437785ff1e3a06cc7fb891d113a228c11c8b93066a183420b825d139a234c1a68ec889e72e840ce8752869b0d342a943a18d92175201cc05512d6256c01c8ba1173a03cc50d81b281e72b94565403980aa256c4a883a106522e7450d8397007201541d08b9d12b625442794039973a189c44283b315ca0a9c49a86e30b26297421482e5122e0ee45c980b101e600e2279c3b315ca0a9c47643a192b625ac5728aca86cb03ac4e04223817a218202ac22317422e6c3e582b7110a00cc49480550baa173c4dc86c50d822e4c4028649086213cc50082dd16120e842bd832d11e614f416b8181030e16fc02b8365173915ee15b8885137224a45cd8b9308620b74402853d06d603442ac82d686cb2e8422887b10b26091c2be803b095e0d922acc03b0e9d0e860e3862715ca21c428a87ae85d72e6c194876880ab221425882eb17362e4c218822317421f2c15b8885006624b4151880514020154195853d05ae061c2df835700ae15ea02ac6c9173610c440680550742148c2ac492d910a1752494c2a30ba923ce56e83ab1591156629e844301a2192a175cb9b172610c41118ba10f9622141d9862715ca056c3d782eb09e62c242ac81c7121a18722acc5150652) (q (ReplayFast.packedGroup 6 0x1114773832105be181c7928629130e09dc25b813d05060fb41c6450b84ba0a0a1e2cddb1bba1d2437f820d07890b062ed8fc309f2184c3bf86071f460cdc7d882c083b3248c2fc882f03b10cfe7cf8613067e0c741c94435886a0c5a282cfcb09f112fe0208b9887f312fc259439d92e20fe4483438f9dba0c6c1c743139f863cec113877f06263e8c1ce438f9f5e3cc403a86b1105e0d047928f3b071d13a62c183be83b323140ec43cb8a8e27721c7c77f0fbe131c1c743c5878a0f2c5d5438f8c520e3a0eccf9f03b10e4e7cf8faf098e0e4a23dc2b70b21018e5c980e500c50e76380839c83f3192c0fc824688cf11ac228875086eb3cc416f43738c520dd21a4c27706e507661a4870509f2086c0ec8282886b1a7c3e0442f84360a0a210cf25077d105679883bf86423cec303833b077d09a608e869f04d10efe314882f0d450e863648734873b11ec10d40418ffa01021cdc6110d62181c1d0438f846e3f0c1c7831287270d2c351438f89f2086a1c6c6a504b907660ec84c706950df676e8b9b0a8e183213ecec9145a38244cd857b06420b7c3038f250c521d8413b8ed1050609f412e848708fe13e4025886a86f73b2431c42df86423cec30382df0c5220bc1bac2770bb60dce1418fc309f2097219bc3370c590d2e3dd862c86931eec7db433b9e823d5a190cf3f0c290b7e79f8f56858f179c30042a58bce17fa005c00b0bfd0a6e2fe85fe84ef3fd42f8425d9fea17ca11bcff70be1089e7fb85f484373fdc2f941c586922e820dfc897174103a600980e8837310545cc41b388422e720afc11d02bd06262e582c682ff17745ce415d86fa0dea086c10d173104e618a815c82472d0c1ba41158a3a2e62083c58d173103563198b9881a3219c5cc40c98a260a6a054c455044d01d637b844480832e7c03a80411742032403a804101522e7a064c61b1016041c3d3882b0ced02a65d0880b073e20b42584075815201045d0880b173e2d8c5ce80751726039403180bd01aa10c40378115013211ac22a888d0f7901d65cd80c9173e01045ce8ba116c6202c0d9863300ea1dcc50f4075972602a4156804117422e7420880e500ea034415881a90a1e2374373842d03fa07141528a5e81a324144058122819301045d081b30ee601045d080a911061a54421880b15ca2e7c1cf8373112e187c41887ac81532e7c02080a917422d8c405869b114621345d0880b104e20841cf861b0f4d02a65c980a900de10c429e807501ca01045ce84111742202c44186950c6611d45008a2509d222942758805026a04e406480d1089e0ae40bf850109da0e6c0f685a281a3202c09140c980ea079c03784310a7a2e7c5ce8ba116c6202c19689050c160aec1b580d107360e6450f812f0b3a091c4228737073a11ac11b821b03022cfc064850b076a07bc1c98277012a23841c640a981522e7c0208ba11106202c0dc8655073d02a60208ba1173e2e6c0048b93173a10445b1880b00ea220c57281b309d206fc0c480a90c4e12b432a86f3073e223459c871f086506fe5cd89051016048a0dcc8310765062628781a9173e2e7422786eb0a662e845b1880b110618cc23a84a10caa111a0acc00305be1d94573895282af228c35d8634826f1dcc28640178642005a04cc53d12bd0216425818d03dd018628786450a09010638c8061173a0e5c5c980e5086201bc4e0883d0b96010404c812b08be055c0c4404180ea2e741cb8061172610c409b80e51382172c4728ec9107a10bc305859308223d74228853d010a1ec42a4864b071e1e3452b863d05ca1bb437988d512662b9c02080450712271a09bcb9301ca2e7409980a90fc601e43a6408580ea131c2288faf1c7e15446a188bb0bce3854300832710023f2c5ce8b930c163c747cf8b9f1b66220c3698633023a26c46e485f7077e04dc09c89d1113a15842d6868b0706266c7fb86cf082e1d244b987d30a8a3b445208f25130e3b9c10c81c702b23b7a030c711010a15245cd880117262e7403a839708221f5415b8b9d0f621144482859315ca15040308b9d0b26108403e82e504b9018619d89c700c212844c081b9037e0bbc248433b946606fc022425d95ca189c34881ca8417043427e4085973624145ce839708222e7c04285cf0da608640e381598c4e2b9444189051002135c30e86e10d821bcc37481dd127a27cc213835b07821a4c51185d2810b2e6c482888308a22e741058085038e048c000875282472e7c36981590c9102165ce888300ea114410584c110ee36cc16185e715ca2e6c4828593072e3c745cf812307863cc470a80850aa23b2430083b30432189c2a581771a8604742fb823912aa0cd42bd86cf082e097452c849105ca1a4426b425d95ca189c3d78ff7173624147ae825d0e1a3d1c7a4857507ca1ea451086250fe22be434e40a38aea1d641ac84c5069502165ce859305c60cec04280a284d309a44c54415910612c21dfc1570a7a27d40c084b480eb01d4400858a80eb200403a8a87150a269a17ac46705e901d603a8711172501d61df8b9f00ea10e45ce8397141a0cb456e8ac8877f01d45cd8add120a2b221c7c1a5030e1e6a18dcec90aa5028e5ce83970636028c20a41618c32170a03acb9f00ea173c21c4075973e2e7403a81610e222e4a0b0c329082205fc3818a44813f0cb4481891680eb) (ReplayFast.packedGroup 6 0x1bc2d3844f065201dc194844f04f2281c33d83f7100901de03b856d01a2199203bc06b091613b4310405f97262e740888b9b0a7a11441278b9900ee2e74228811117362e4c1ee83230ed610c41cb856d00be064404e82b70182205c3ea40c182222e4c5ce83dd17360fd45cc807708a210c41cb805f06461dac2b68191013a0aac7ae883d1e3a34b42eb8e01052a3b2429e8e3f064e1ec46a1849b1c2a0c3c4cd87ff082e3b7c469818902ea3f2c2d38f9f0a3e20cc7988285008a273428c8321047a181c1e486b1105e0e4a04ec32317261dac2b68b9b08621ec4228806f0b4e14f440280fb008a07e406081bb0a46049c05288f480bf0c8c5c98b9b0ed615b4218853d031201bc3d8817508a2169c364890f00be171c1f9836b112203ec15b82ab0346205c182405f86462e4c2b6843100de14f423b809d102e25b40d3805f1465068e2d3851f0afa0e1c252889f15ca0bba07dcb9308621ec4228806f0b4e201416e8171008a03ec0d18519051617821eecec9173201dc1fa8fcb173a11445c985a71e3a04445cd853d098e3b7c7cf8d2d0bae380414a80e71b6609e41d9888915ca189c18b8f5d01de05dc3d78e09145a126c0c485c705f638540d68e3f061a387400287ff11a61b1415185d31da2105c773838107ae0aac23d88170a3e3cc41c189871f5e10821ebcb9300de14f440288a70ecd0e0657289910f8624342c04077973a11445c98111173614f41278111173a0fd45cc84510b4e2e6c03b8175070215c42b0856f013202ac1f183bd07ae0f744194381973614f45c9806f0f620c8c22885a707021b241518863072e08c44dd80d108b90e065cd853d172601bc3d8832302ea11442d384310ed615b440a80d100be117203bc45102222e6c5c9806f0b4e09e41d98177147610c41c085710ac201dc04c4381872e10741c0424f862a10342188397049d017e02f880488bb05c43258181147607ba20ec77306190fd65ce83f480ab15fc5cd8b9908a21dac02a8431072e15b42e7827903210fd65cd8b990b9e286c18642799112163a077c45117361dac218839707a603bc0c8420d973a376c6ee8749078a083420e83c084a709e4129438191122b9449286d3033a17bc034430f8bae38040738a2d09be15dc13442858fc20e0c1428252861b222426b41ad9c02350c08e8e091c2a387469685d701ce28b45c989e5061e134c18641439f7a3efc1fa84e509c6050c2e140059c02350c08e8e091c3a2e4c69681ad11920c0c0028291028e0c3217fcba101da03bc4c2845c83b33e7c69685d71c020a5419380e71a860474516899b0ffe105c5cd8e091c2a387476f88d30ba6184c3038b9309aa053417f89210de23c9c0ec4275870209d2203c7e503dd0fae70080f10b4506b608e8e091a5a3874464830309ce06b2094c4310c81017e15b866b0bbe017c062407787d61f64094405f80ee017c125433f902a0a8c0e5429581ce0a92088cb97075a0442028cfaf093638542638ba11f3e2e7478e80510f62105c76486ff1da215144b88321077e181c792839311fe20bc2f585630d61085e79d833e822311a42ce8b9712da126c7d78f311c7e2e4c6a182171c2a3f2c2638b9d1e3a101c2d78ec9052a34b42eb8e0101ce154c5168e3f13361c8c5c98d43042e182420b85451f5e38542348f9f02223c941df8f5d0ff9101e69685d71c02039c2a98a2d1c7e266c3918609082e3f2c6a18b9308d23e7c6e38b971b66159c1f487fd029a3b7c7ae84068b3b11a45d085cf0b390ec65cc83b08bbb205445087d488d303445cb424f973a169c363836905c601f412742ff9a860bfc5c944078de201d421042179c0234b42a98e091c2a387410b4405880e101218cc4310ada122a0a2c781092e05140f342ff829a380469689570632054c133871505fd085e181821708d104467688edf1dce04422cec59d173a2e5c4b68476863338044ab84dd096e1f8414883188ba7273434b84dd096e0a4446445c3828a2eaa2cec0d1172d11a66e3859d172d0ec6086888915ca04fc0ce83b103961f5436287bf133904467008d2d130e04440a9846908e61fb449c43198fda0c622d7c5a70cb505367008d2d09aa25c40a642179c0234b42a98e091c2a38746e38217172d168e4f2891f061d168636f8d588b3b36cc2b388f88a53260c1604217842e144446484d38a52134a0a6c5a1029a0d121b9c44f0b4e13542888db30fda051c2878620802f2e8400b89ca829335646ab83490292052c358882f06e50fb640a8658866f0cdc3bf4349828e14a41f6433786f2260a173c68b10310ac619b8348835b11cc1864169835a05a45cb8b9d1736205c14ac41307d106b60b48815173102ee15880ba82d325a45cb412d863e0b9a06fc3970c7d02ee064850f099a05a415781750b4e063c0d682410032281c0bc80bb015604b414a80df14bd16362908afd131e1b0433a4583924223242888577828e0a422b1c4e710a10d1670085eb09a60d1210bce151c3a232410b89208aa7175c3dc43f1974226b446043739f5e0fc41b945418636260a28ec03b05510d0e1a583428a272b94564438d871a3c920b0cb9b14de05821e5c789079501b622a853d0cce16fc036444b838e112a1d3c04117310e363e9831a827b3b74798813d173d0b7e1328766850315d40018f470c860e9c140413d9da2))) (q (ReplayFast.packedGroup 6 0x11845cf8397103216b42d880c908ee1664298832900ca034423b4065972e0c8c0d4806501e2056c48b8069038603ea078cb97065210c407f876b0e3612bc0d580f701e101965cb81a9143614fc40a8b930f46064c13988a30cc61fdc0e6806900ca07f4144834704aa25d40cc816f0156153207dc2ab099503c60788b9680cb01945cb40f18a6e01bc26d82b51049020607681f080cb07fc03281f280d30ca418081df05950016001800517320ecc3b885cf061a14ec2db4005800a11dc5ce4005800600145cc88fb07662434489810d0a5901563b88752800b00143028b98800b00145c9800317320154000881511122bbc26887710c39015640a88890b9e0ca42188b9d072e01a2002c2791731000e0018b991112205c07980551742000c5cc8889102e03c42e78c150b96171c2b484c11f963ebc02a8ba10b2a006436384c700062e6408888170b7a3d7411588890fb6372470a80811a5a175c70082951c7e266c19a8d4317263e7c5ce8f1d05c61034185885f0e5606cc3898db31dba0df4798823f0ece05641e2800500ea105c0a3843d068a13a2078c003102e16f407840f38d761e9a078c05500322e4c00b8b9c8007000c06dcb990d760c32001c0551742044400c80db1732000c1868faf093638540408d2d0bae380414a8e3f13360cd415187fd1eba173c7e585c7182a350c5c9859508a215f479885b10a3e131c7cf8b9d1e3a16bc206885f1b6606cc76e837d000a083403a8417077e3c941bc814d07d2372206dc05508ee2e72069c82f130e14a2030c4b705160e0a02ac01900aa16bc5ce40559732000c0308b9900320152030c29d0ee6222426b4055889e2e7432b81770765014620683510801006600c8b9911462e6444486bb062100be22780550b9e18fc1d1806080332b9478e8b9301b600bc5d0811100322e7c71f849b1c2a02044cd8ec91a5a1bd470085d7000624142708dc9086a38245ce87b11a8638742c185450ffa3d7414a83270d9e105c1cb8f3108a23f2c2638f9f01a6190c1a48faf0a220efc028837a81df1ac4792821681b700bc5d084510b2a000c00c89051f962e647648d2d0bae380414a80e71b6609e410c8ae5062e28b424d82fb1c2a06b43678e3f000a3b4439e86b5173e3cc405d80d39eba3b247cf8f1d0a8a0c8430386b1105e0e4a05dc7590aea264c1728358812703cc1a6820a80ef107414e402f80322e64001829d0ee60c3200cc111173a00bc5d0809302222e645ce8003005e113c5d083970afe169c5c986271112104c2e782310cde05f457281c10f5a05dc03b81c505fe02dc00c8483120a20a4102862505ca09644c982de8127104c2e7866f136d01de32784a5149d00be5cf8b99111204445c98b99005e06a42878b9d089e1bac2d386db000602ec40a815b1e623d747648d2d0bae380414a8e1501020bec26686f51e3a14cc6a184c71f3e036c23a8faf12523724250843506e6034c02582911c120fac078839d100a17a4367857b0636105c30986b11e4a181c4178f3b0bb61dfc7e18fa31f620d0c2bf85cf012622aa017cb9f17322e742d3844f0006044448283b302ee03bc01781b109e2140c0d7850106a212442418102805f04445c98b99173a2b941d98177111203bc51d810d00063ebc10c8e3f02b63d743138db30b4e3c746a184c71f3e34b45b1881512d20c346e486c50ee60dcc4c78a1f005e2b9400189050b4e0444299844f0afe173c07d84ef0cde191426684970f6602944dd84a703e900be02f8027005e01da081c2e5105103ee31384290b5217ec312835b12822952077c8890546135a017cb930862222422787ad14761ebc5128177005e0f5a06dc8151142163203bcd2d0bae380414a8ec9064e039c18b8a2d13361b3c20b8f31027a09f403b40cf8d76228c2aa40c58cc60582060c42d080902a644d82ea813b189c08140819a862e4c69685d71c02039c51684df061e09a4273896080ef3854002405f97320c343b987508077079c01d824680ab0694054403b819e227a00dc181080d000e02f800306d22e4c2cf88a31731000e01d8ba1173a0e5c5cc81111736114c02f853d061a1ff435d82a3172610c40c4883d00060c8c036817508a2006c2d380a5046222d406581d1039e051413a8780800704445ce803b17422e6424d8889061a1aec5c980551f961ff40778f5d0d8a38fc5cf8ec900be121c0018f1d1b66086409f8575070237240ec406d8a46017201dcb99173a2e6c229811100be019429e862711122b9428d806d00ee181401d407991460a1a01dcae511122e6c0328b93086215b4512803b06d60ca4492819d151e0e4203bc261030e06bc0d2819d076216dc47181ee80db14f40328a3b01a20d7a02fc05f17321aec44488a30621017e5ce85a7173604445c9806f00be2e8403682e317321034218807701560edc0408079067e031203bc111173a017c0368b9917362e4c21883150ed604e45cf8ba10b4e091c36384550ada1f5c233406d80be2e8451d8b9b172610c45cc805f174204440378b9d0b4e14f403b80c100d6036c036809d048d036e5cd8b9300de10c4035853d07660ec44448177027e0f5c23589251426224412384ab0d0102760c0809c80db2e742d38b9b0a7a009417982e102e20aa403680db0732096a060c2a30619027606882d680ef2e6c5c984310ed6) (q (ReplayFast.packedGroup 6 0x2e4a03cc079174104467988149173d03b65d08b63004e0fea052cb99014a00142ee8ba0818b2e5c4448ba1017a16dc10182b2814b2e7c5cb8b99000a14cc05280c501da2e7c5cc8005001103b65cd806f17422054541888101d900265d08b63102a2bbc444862703aa2a0c482879300121a542cd82a715e6226c42c40ed950603c2062cb9f1732001402acba1102a2a0c4408054817b2e8440a87a480ab222402a83b2814b2e4c5cc86bb111200145d088150f4d0186635858680431374030401b905e0d043ef82b0800b2e6400d80a5000a202c32c401b814a00145cc880b172e02f4010801b173600bc00080c50b6e2b940a040c982aa0912062c673120a00e45728669116d02f65cf86c10d3100be405829d038e2a3430e4021804202940028b99101625a2010c021172e00bc0884021814a00145cc811100362e7c4058b9d00422e4c35e80c480430e5c05e8b970a6606a42e78b9b101600840c480c90f6226dc22c80ed0b76014c12340c9973e056c44284490ca60a8c2db86cb0876063406488248223006c5cd80a5173201da062cb6317362414256880b029e228c0ab80c504b21fdc117873282071a4c42b86c2817b16242d687b2814b00142a480bd182a2e741b68b9d000a006c5cc8b9f017a02942c984c71dba2e6c2a38e3f1d9234b42eb8b971b9210d42fb82a5064e183478e8417113a266c2bd80690e32350c5c985cf01fe04347ae8fcb08a215f4798853f0206001e42a8801120a221456e881102222a9c54b8b4d16a61b8c3388ad112f62be45d6817b1286226c0da85b70bda001a088c8110ef62b744008905110a0ce4297867d13120eac1228af911ae1b8c556897b037a226c1e340a5817a3054052836d173902965ce801b1dba2e6c2a380bd1c7e3b2469685d7172e372421a85f7054a0c9c3068f1d082e001444e899b0af601a45cc85cf01fe164c38c8d4317262e7c0868f5d1f9630542638f31014a040a086c1150741040e7d78f9f1a5a175c5cb8dc9086a17dc44e899b0af62e6c2a38edd1d920a94193860d11a6277430383bf07263c94417831b0d621f4c1a485110e8102965cd85471dba38fc7648d2d0bae10d42fb82a5064e183444e899b11a6277478e857b00d21c646a189051f962b744958faf01a61bd41d08f5d020604ec0a8857508e61ac4288882f12e60d0405287d30a81040e4828add01a62e74400888506b6038c17786e314ba296c52883b911ae2aac54c8aa70162180c41a86710d6503fe44286c510fe00e418840d3950e2b2205ec45111d62e7200dc01b06522e742e78005017a2e644058360817b006c2098b9c80db1d644ac86b101a5006e00d8b9880d70814239403b838e2b94164401b973e001400d8549172d006e002801b101622145ce892900d6202c495847d172601bc01d406b88fa2e4c218806f08f601ac08180ff017a088c326859310160d842b582f5030601b40b841039016071c572893a81ff1bd45b1880b110a24a45ce847d172610c40378a0107b211ec0358d430b263e7c7e58f1d1d9234b42eb8e3f0a92162c1688dc91eba3ebc21a853d0f62114426385f704de22cc16b845d133621540c084b7028e3cc436787590a22105c4b987d31da21514358882f05823cec79289871dce01dc76f401b8936006a01dcadd110a17542c886c50d8223cc1d588710aba0e1440987cd10dd006e0028801020600144008b9d0b32221400d800501fe1c6401d800517261524482806f086205d44008b9d0b32221423b83230a7a114422985cb0b8e15b42be853f08f616444d8880510de13ac497884909262b9421382ee8037071c572854b027e24a45c9843100de11ec50088050c3a006c486829d07ca0774279410392d22e5a00dc3d9100222142a58b9308f601bc57285490b22187448686d31596145423581dd03ca013c1128b070afa20a4371801b083614fc52881e90712059c4cb403b800a1c645c980ff02060a8c00288750a9220045ce8599110a11442be853d00de10c423d89b1100a0b5c0c084af0a3a00ea081c005110a135a07fc00501fe2e5c0028719172601bc07d40ff900225a207dc54915ba24ac400830d05b21b041d5838501ef04c407840a58efe1f7c31782370506086c27c84c71f8501964898ac8800b000c56e80650b9e00145cd841f1732000c5428a870b6e0c32002cb99000600145428a870b6e0c32002c0650b9e000c07f8b97000601942e780ff01f602940028b9300de10c429e832317321dac2b68103065a24344898a1306d61fd407b410380ca173c0018add159103fe5cc8a3712d204c44cf40fb95ba107a07bc7d5056e01ac16b855905b903c65cc88890bca1872052c0650b9e000c56e80a51591037e498833a814b243448988ee80d33cc41904065973a037c5ce806508ee000c56e87e7000611dc03280dd000a000c5cc806500d22e4c4868913132901a623b80d1172e0c8c1cb876b0ada0bb406e4065973211dc40a839700062b7400288190a7e2e7c0328b9b120a01a40028b9900ca05a40d48533064611dc5cf80031736056c1d48397103216b42d8853f019220542cc8add01e20cc4322856d014a07c4365897507b228ec3fc88250886063408f884b11ba21944348a5d022503c60028b9900ca26dc0b440699726033c35d869b14de055c45186630d5215e437d811280cb) (ReplayFast.packedGroup 6 0x3f2c78e88171c2a09bc02c887501ee266c7ae8b931a8615a42af85cb0b8e1b3c218841700ba2e640048b97000a21d45c9843100de2e74442881700aa1304500805708a6148a02ecdb31256086426a815f1f3e13044d8847b0fa62014768854502863ebc04c89f11e62121c0a3806d0dca145a02ac055172e1bd478e8d2d0bae372421a85f7054a3b2400a8005173238fc193826f13361b3c20b802900122e7c43a8b9300de03dc2e385cb0abe15a42b88d4300b23d747e5853d0952110c06c804b1e62184402e8511084a1514358882f06820e4c07d405d83fa14f46ac8d570fda052c32582f3011d01560028b990012221440b847a808b3ebc2638374802b0054002881712d10056014801500122e640e38b9d00ba0e5c0228b930862015415186c10f0a16dc4f981dd0075015600288170395011643a8008802b01745cc8009110a2e740028817002a08d411985bf0d5a175200ac00500ba002443a8b9900d62e7402c801508a601144cc86ad06562612022c453172e01bc1cb82b7008a022c1ea4015801221d45cc8b9f00d62e7402e8059000a005415b89990d5a0cac1928984802b2e5c29e806f102e0b5c04381270632005402a876a80d7002443a8b9280bb00240148b9901ee2e7a02cc009000a205c2c54045972e2e4c03782b7079a1ec44ae401d8c861d642ba801d0c4601140f38ae70ff6227a029c1b50f6d00f6696851100d500a601485cf173a2e6450d8005102e072a014cb99005217745d0402980522e745cc8ba10012045408940299c7e3b2469685d7172e372421a85f7054a0c9c0048b99173e00f47ae80291f3e2e8478e8b9d1c2a09bc098899b1726350c367841700b217342e4805d173200240988b93173a014c0a2405d9b6604f426a82a301da057c3e98faf1da21514263806906ea181c79288ff1476044202ccb99001222145ce8a1b09ad00f60048005102e162a014cb9f001210e45cc4009973e00144b68009173209e44878003172e29240028817148a2fdc1168231007a000c5cc8009148a1b2420189af00c2173c0048b99000a000c13c8a45172e08c41168028807b2e6c2df853d0a6a2e4c3b5843100de26142b6852300ba284c1b5803d146618ac2a7805908461f7415582e5013a30541ef807c813b08b43b5856d173614f40c482310b7e2fdc5ce839701821fcc20780ab17560f3c1dd4061921e2b74524891b093e23ca004c00912da0012004cb9d172e0014004809d173614f411682310b7e01845cc8003102e0e5c054876b00de281452e80a4815300145cc881717261aec4518304814b189c02f8125150e03c4052409d8006018456e8005102e2414069805f8a76187202ac5bf0d5a017c56e8b9300aa228c34d8a6f020e1e9c5b28b5f128a223c37c8485086501865ce80050012173c5cc80611736205c001822b17ee11841cb84cf015219bc48b8a5d120a0e5c5cb853308c2173c002866f046208b40018817111219e410482e5013a06a445581d3039219fc45e879b059e063425782bd05661d4a04ec90515ba027405285b681532e4c35d805480c32e740048b990b9e286c002888906dd017e18c82db042901564828add1726033c451869b14de1e9c331848501c5002602a8b9b173200240014055974203445cb8ba10006001440b805500c201bc02f8b971742000c5cc8a4300aa01844d9853d03520312030cb99000a205c5c988a30fa901565cc8055000500665d080610b2d00165cf8005174200640548149173605042ad8660828300145d08b990152202c4428b97028200640a48b9b053905260028ba101a200145cc8019015203de5cb8ba1101622142a58b93086201bc0a08ba1172e152c5c980f716c6202c442839f08f624a4500855d07b2013c16b818d04e2212c3938823007221fc41b8967112d05063b98a8f151a1a64122887f007221ea07bc80b110a071c572819d125216dc07b865f136a1a1a07bc80b038e197c438803909f902a6054800501a22e82054c0a9173600640028ba100062b743f3401b898e006a054cb9f000a2e845cc8815172e00640018a8315ba0194440846d037e0e7c4c6804f015201bc51d80a505ae063455485b8815323bc5c940a58ee20eca02fcb9715ba2a0c3c180f68033029402f800517422e6400c880b12d1017e02f8b9b172e05245cc8141000a029400c8b9f173a2e8435d82a30352143c40584ad0ee624141cf8b39050e02a401c8353157a0bbc4614141814a00645cc80051742202c44285d482732e7c09c814081db2e843b980ec8293029400c8b99000a017c5cd8b9f02922e844058885027210220a4c0a500322e640028ba11016072a0a0cba11016221420441398c4e2e8440588850ee624145728793027e0e7c1538af315f2075c1da405f814a00145cc801900be22845d0880b0fa9017e09c80051732029400c8b9d00be014c0a2405f800a2e64052801917422e7c40582d900bd014e1518329172e05045d081a90a1e2e7c5b1813100de14dc405877309f6014c51d81ed100a111a0a2c88509ad05065d0880b06c104467d784c70c5209dc141825d09f23f0c2ed882f1a8620146968f3102221ac437283c51e8d017e5d0844b00bd04f65d0880b0f4904e60028b99014a00645c981318d7622145d0880b1146176208acb9700de0ab440581cb06ee286a089cba108fa)))) (q (q (ReplayFast.packedGroup 6 0x6a018cb990d762e8440a88a3060900be5c98b990d762e4c5d0881511460c12014cb9907da2e8200acb991742205400a401d89ee1f5a00ac00700062e845cf800115062e645b18a45111a005403c8b98802b2e4c09484f6800f2e745cc8ba11016001c3b981ca800f00042068ba11732202c5cf839f000e0b8c44284c116c60fc4446812906ba2e6c28682490245001e5d085c1172500165cd8edd0795000600280010456001a004cf9f1f5e3c747928414800f00545cf8b99000a001c004881700522e6c2908ba1120a12b42ad82d3003a0e7c238880f11d22ce41da80c314c2128a014c01517362e640028b97000e00a410c800103162e8440b8009110a015c482809280532e64002800900022e845cf8439173a001c10c82af04520a4c5c985c0803b22142b986c10971001e00280010456001440b8969172e001c5cf8b99002a2e6c0048005102e0172003c005102e2e6400480151736001c5cb853300122e7c5cc8439089e001440b8001110a015c0c5801517362e74482850f03521bac16b8031006600a41ad8353157a0bbc46140078272072a000cb9d000a01145cc8009000e18ec5cb8001003a086437a8267002a2e6c2a38edd05a218347648d2d0bae15446e484350472234c4ee8b9f01fe04347ae88751a862e4c2ab85711f9600bc0028b990002007440b881100bd00be7cf85b50a221094768831b021601a43038393105e037c7928f1c803b00545cd80091732001431d8b97173e000440b801d1136229401c807d00a60014004863b172e34b42eb8dc9086a21d46a180151736241440b86f5005e10940e5803d0b421442017c02f1f3e2e6400a8b9b0a8e3b740048007000a011431d82d10c1a3b2469685d70aa22e5c6e484350472234c4ee8b9f000203fc0868f5d0ae23f2c768831b021601a43038393105e037c7928f1c80a724140e38ae509120a7430e88e903ca0774371882906b6251c52d869d16be1cba017c005002a2e6c0008905102e2b74069805e803b00245cc8005110a205c2c84007808a0014004801517362e645cf8397000e1a1448281eb0b262214450881709922bf422884cf020618dc12c81db0409001e0048b99000a00540228b9b00022e5c69685d71b9210d42a882391d92385416385f704de0bec3678007125608646d984d504f23d7400e8f9f0a8e3b7446989dd1e3a15ec034860708a2016200ecb99002a2e6c0178008800f3b2400485511a5a175c70a82c7172e372421a85f704de0bec002804504721b3c00a80011f962e7c5cc8593000e018402988a300722e4c6a1801d04ce01545cc887f002a2e6c004810d173d01567ae8b970dea15442eb8e15058e372421a85f704de0bec11c86cf0c2e16d42888424803b001c0308009172e2e640028015173e01140008fcb1a5a175c2a88dc9086a08e47648e15058e17dc13782fb0d9e014c4518d43003a3d747cf85931736151c76e88d313ba24147d784c708a23cc457280a300a9007600080450b262e5c37a80151736151c76480090aa234b42eb8e15058e372421a85f704de0bec00282390d9e3b7446989dd120a3f2c5cf8a49007a3c74212857b08a20074798831b01dd014e4428817067a3d7403588550c4e2b943bb805309e901ae7cf85931736151c7648edd11a627744828faf098e11447988ae501460152030c015173600045cc8076800f01145cb8015173600240028001120a2e645cf839701ba05f429f806100d600e443f800680d7205c42a84f5036a189c1a740619732000400a8b9b00122e7c79880450b262e5c37a85471d92154469685d71c2a0b1c6e484350bee09bc17d800504721b3c76e88d313ba0e5c0308f5d00da04ec0a785751a8618440358f1c80fb2e6c482897d15e60d4a036cadd120a0d6c07186e314ba0b9412183b880c31204030406b80122e7c00a8b9b120a03740028d2d0bae01142a88b971b9210d411c8fcb027605442ba84730a2210941c7405587363c742bd4001808a173c0008005102e25a2000c06b1f3e372469680551b661354000804508c200545cd8b990a8e3b2400485510bae38541638b97086a17dc13782fb000a08e43678edd11a6277413c82191eba3c742bd80690c0e01665728015173624147cf8f31008a164c5cf80091a5a02ec71f88750d62350c417815f071a0162035c055173224ac0044055808a2e5c002866f136d00065cc8015008a002400080550b6e071c0028045172e15c433789b680ab22143294045973a01140688ba0808b2e6400a8b9b174201dc5cf8b99001201ac36284411f3e03b400a8d2d0bae2e5c6e484350bee09bc71f899b1e3a15ec5cd85471dba3b242a88e15058e0bec30684170e32350c5c98ba102b63d740228f2506361f4c1b9805480d72e64004888509ad01765d0890515ca144c0ce8773151e1a6432f8039019101667d784c70c52176c798831280ab1d044b98ddb1bba11fc3f7883a807713540af402984ca125200ac005002a205c4b44015802a00a40048005102e2e5c5cc888500aa015c01d8055089a016201dc1c715ca06e40e585b709822e4c360890d033a2014037843100762b2c5d08a0105ba11ac027855f04c621b404c405997322e4c0028009110a205c2584057855a21cc32e40559a5a175c5cb8dc9086a17dc1528ec9002a00145cc8e3f064e00a40048b9f110a) (q (ReplayFast.packedGroup 6 0x16641de8035142e05b41f14035806a15fc00840358ffa2e741cb80030822004402080ad0b320ee41de80d705ca2e7c2e780e5025a21e43378b9b00e2027c36589c500aa0bc404083d9022e047c0908035053e0a5c230853305ce00dc00880030ffa2e740728879072e1b2c5cd84110b9e04b4178866f01020f644e28117023e048401a8297053e02b42cc83b9077a035c172809f05ce01145cc8815021202244c086b90de61e9201bc2470122099c0c080610d4e169425982f70ba100d61cb841100220104056859907720ef406b866f01ca01fc5cc881500aa025c0878247006a00dc1848533097a0b9c12886c3010902462838620811b2e7c5c986d5011900460688b96801f003c008833306fd016e02d800280f301e4095407f80fe2e72047c197018d02365c986630165022e172864680f705e414c876300f5021e02a8ba080fb035c0bf407994260d5203bcb9d0da20eca035cba100aa0fea02bcba100aa1e52011cb99000300045cb88a1102a1f5200ac091011a092a000c53d102a00040208057004601f400a402380f22e4c03780010082015c01185a7000602b40358077147607ba03ec6d70db20b3445f4077811a01f2011c173102a000c02088a1004602b402a80770c62252c08282cd147a092c150828d109e1e2c3e48853158d01f602080910b4e092a020c0410005015e001800100f22e4c03780ad00ae1664364808680af02b400080791726205402a805700fa16ac2c389ad173d01f603788150f1e01f44508304810f20543c7807d11420c1203ec0151151015e0008057135a2e7a02bc055102a000436b86d9059a165a000c07900062e4c02b8a0d124a1dcc00040578002205402a8773143d000603c8b930862205402a800301ca0004472864110b6287c00c85a708d61b1a000c81500f23b24000805711420c1202bc01500060e9c0568b9300de05cc2d380970496024402b8887024d015e00183a7012e01ac045853d0f3500060008003074e1c54700841100f22e4c07284311eba350c40a826700aa28341fe885b143e2e7c79880190b4e11ac7cf89f102e60a0412f8e151e3a014645d80e7054a137c17d8e3f00ee266c6e486cf00ae00c43a2400180f22e4c03788150a6e0ca40008b9f00f22e4c40a805500a2000a000c001141a0e641ca80b7060a1e3c45081ec80a3123c194843101ca012450687d700a2287c00c816508d6195a03cc8a3102a008c2d388151146000c02080ad00f2025c135817304960a343fb8b9e80d70254035407980aa2e7c34d8003008202b40c088a3102a008c26284b508d628f4258817304960a84146884c80ab2d8c5cf4025823a2e5c6e3856700a9008e44c8408803f008c012801f0b4e05c203bcb9911420c1203ac0e7145a137c3ad87c080db2e7416d891480d702bc12540698b2a0282030c09b017d017e25f80d5172d01765ce841102fd01161078044808301045cc405b973201042a48b96803b0dc44e6801c80b314640f040438d76010a02bc3710a8a007630386b1105e3ebc263801c8073273401c405593a200f201cc01712de037c01c405383420f6a022c207048d00ee26e81530076016a005c6ef001500f649f80b511e20c0a01dc4dd096e0a4201cc607105e0072019c927047500762ed834b003a00a4285402f85f225bc00b80df005d005e7988016805f181c417802e8007000c5c98b990d76001a017c5db069600bc014842e801b00340744031918e22ec108402f9f86089a014cfc30a09009e7e58236803b3f2c13b40178c1e0c8200ac8990ba900264ca8b98800f0c345cc40058e460df2001c001000e2e7400180050ffa10c440d4005800a1ff40008007173a123c5cd8b9900ed000e0028b99102a000c5cd8b99173a001c00080050ade103421883151432072a001c007000a000c5ce8009000210342b7872b173215ac124830d026e0c1a004c003000e00145cf8b99110a00045ce840d16c6201c2b78a8316861e744d989a7050e1dd42dc8839106a02c40ca4003800e001400185cf017100165ce8007072e2e645ce8001000a005c36480070b320f0c40b81ca800b00742a480290936007443a8d431b922e640038b9d072e2e5c5cf8801110a13042e385cb00021ff4247801b004e36cc00a8d2d10be175c21a85f712aa0a9471f899b066a0df42638f9f1dba3f2c2068f5d1c2a1f4c0028f1d078206cc22283c500d20024303837907261b9441783491e621ac2014cb9b17322e740038001072e1034218831514320c32013cb9d0b5e000200ec003000e2e7400083970b9e10345cc801b173610c418a8a190619006e5cc830d0402149200acd2d0075001e5ce8007000600045cc8b9f003600545cd831508622e8440a801d14850056003800317422e6400a87e715062e7c40a8aa1073d006e5c98079173100560148015000e000c5cc8b9f1742205452189b3115a210c3ea4015802a3b740038169005e00c46a18e3f1c2a2e7c5d08b990006290c0138a451eba000418f840d10b6245c78e85cd0b9226cc05e8a19102a13dc36588ad0faa3cc42db8771107238ac69685d71b9210d470080e70e4628b44cd837d082e382470e88c900ea01a469685d7000e38040738dc9086a28b44cd8e091c3a232403a818d0a66000c7d7800115be14043e2879b0232084c6ab83d10a22241c35885eb066e) (ReplayFast.packedGroup 6 0x1fd44dc402780822e640bb80770005008e001801f173a009c5cb891505c22e640018023009e0202013c005012d007e5cc8b9d013e0e5c02a83e100d623dc022861c803b2e741ca806c80372e64151888909ad005e00b8093173a000c4868913002e00fc02a8063143e182c06d8b92802f2e640018b9d08220e5c3fe80070006036c362801b0d822e4c5cd8797065a2362008cf1d0dfa002400884dd096e00ec0bc8e14802b3c747d784c70021001600280410a922e5a004cf1d0066249c06f8017105e009a002c0050012172c5ce859301320e5c00184110f3201a436880ad053205d403688170e9a092c07582410202011c087896901f203345cb87f91756148c02c4009800a2e741cb800300122e6c02d879900d21b4403680af102e0d941208b93086e1ada004c005173a164c1cb8003082200245c980e5002a000c5ce805b12da1b4200acb9700821e6403480ad053200dc0ba806d0a4609043a6824b008e019c041810f00c2192c00a87fd03ee046c4674009920a00145ce8593072e000c0048b9d000601043688817015213fa004cb9715fa02245cf881714de10dc5ce8397173201b40508365008500165ce8003015a2e640478299003a2e5c002804102d5001670a8b9d00062e640478009000a2e644518304800b2e4c0728004803b2e6445087d4801338545cc82a30d7600165cb8009173a0074001891505c202b43a6829902ea169c020824b0106380404d8dc90ffa3d74208802b1d923e7c71f8f1d1726350c02688bb00620a4412384e500ea1a24011899b11922e6c76e80050442151c37e8faf0021002656e803f00ca01fc4868003173a00743058009172500765ce801d0006207400f84631731007e3688817010e006200ecb99103a2e74001808f1e620e541cc84111f3e00a42d78ec900720d443338261003e012c5ce803906a20e645cf86670b5e3b242d381751c7e3e7c133871505022b9400e83e700462e6a00ecb9d1e623c745cb809b013a06141938e150046137c5cd8edd1336151c30688d3003a3d743fe404b8096169c0ba8003053202b45cc874b0452095c02981788097385405180450d9a000c14c8b9d015a2e640478f1d1726350c026804b052201c404887fd172e3d740208e0100a1014e442804d0ed900e65ce8b99103a000c0478b9f053202b42088029008e043c01c8053172602445cb81a703f6019c2218889012900e65cc8003053205d45ce85a70072000c09985df172601045cb85c5174100e65ce80031732023c01c8b930d76072a029cb990d76072a01ccb9d0b4e05d4001813508ce1d9a013c31d004d00de5ce80ad0b320e5c2088036805f014c1de400d8b9e000c00685cf00060e5c2cc800f00f5004e00983970b32173c116807a802300e4008802e815f19b400140ab8b9e0fbc5d040a981e62e62011c0231741017602e8002814b142400140a380aa0fea050c45f0022194202fc05f0005026620c800280532e6400180e51726228c151831111122e62013c5db0c52009c01480990505027e1d2881c813b37245cb80410d5d026e6e48b9700823804162409984ba004410d400180022e8202ac0551741009e0088026812f0ec45d0409588ea2e82049c8fb174102460688ba0811f1c945d0408d80220eba044c0110785021600883d281030a1c5d0407f88ca2e8203ec48d174101ee00881e280f3004423740718ee62e82031c479174101165468ba0807f2a0c5d0403597261a3c047884c802300445478a8d164a1872008c011006a24145728ac8806b2e7c5cd803517322054001803f098a130c02787d4807f11445cd80350a7a2e64022881500061fac0388035173601bc21884510a7a00445728b99008a205400187eb007e228c3a3861b05aa1cb4564818d057612d438385610d5500fe5cd843108a200d45cc881500061fac02a806313e212d401f82f3009e0d544ec871c80e32e4c45187470c360b54492818d096a12cc2b0856505ee1aac48c870680c700445cc800315ca067440a85610aca1a843698a8f0c3900d601a801107622e5a027c2b711462e4c21880e500de26f201ac07100062e6c0688b9709760c8c01a835700d901160388b9b000608ac03e8b9300c610c40278595008a0a640ba88df0e76106403d825304fe114419781e70a7214ac249815d08150116008804507622e5a022c0710b2a000c115827b00fa2e4c0728b9b086201bc29e8079065a0112027c04f000601f45c980e5173610c4541892507fa10445ce407d80fe2e64451807c80ff2e64444407d973220542c84071808203445cb406181c2222a027cb990d92001a022cb930022000c07284510b2a21742d98063025604cc1c5804f15ca2b2a01ac06906460902008cb9d000600d403f8b99008a00445cd8b99102a173c3f589c0802302b42cc807f1732205401a8b9300aa173c0088061173201fc01a804480c32704208839706522e7c15183bd0a86198c53782bf06ce258c0294045902a01545cf89ad01190046008803517262e644518815060900460088041015a166401a8b9300fe2e6445188150b9e0a8c36a8879066219bc230853308220e5c2c283bd006e0ffc5cf85b104e603d410f87f7087e094417e82e906120fe201ac003173a1ca401a403780fa0ef201ac7fd0b9e000c0728b9d0022010443c866f06620e5c0078411015a))) (q (q (ReplayFast.packedGroup 4 0x1f2008c0071119003e003881c801b001c038400b800e0f82004c03f000f00142e78003173a0e5c003800f0ff9001e5ce83970006001c0368984800f2e740038b9b065200343fe40078ffa173c1cb80030822003c00389170662115c042400797260e5c2e78003001e10445cc8599015a004c03c853f11fa02245cf8817046219bc45185e30cc61f4417882a306ce00d412c88e7005d0016004800517362e640038071053900260028b9b00062e741cb8905014a017417288290de6001a002c7fd0046007c0468003003e008c0158011172e3b2471f80051b660b0c3dc8dc700160c9c1f48edf0dde3d7478e8e1504de017c4cd8e010d9e234c34485d3075a000c00b802b000a2e5c1f48edf1b8e3b247cf8db31a8600944e886fd1f5e0054263803b001100460028b9d1732000c00f8ae5015a169c0088b9d0046000c118822d0f1a036c5c94011804e00441478dc900522b2c3e1813e802301047008b9d0006104400f802b122a0b8417280ad0b4e0ef4013824d00e6032c1f186ff1f5e00c40018017003e00ac76480231c7e00146d982c301ce0a6c19387c1145a266c367801b173a104434685cb0b8e00847ae8f9f1e3a0cb4482860b08023b7c6a0842b11a6274410e89cd007a0042018c8290de61fa2014cb990006244c486860b1726) (ReplayFast.packedGroup 3 0x60018021001a2e6c5c98b990ffa10442d3800b002e0ca45068a1f08d6236c07280a700020c24003835509b20b842768498800f000c3fe800b002e2e4c5cd8329141a287c1cc8395001e104446d80e5014e10c418485a7015a2e7c3138011172e007c1b1853700de1c6c05b87e305ee2b943d583d90556008c003826d1741008e0db884d025e1e6c0cd80fd033e00b4562893680232284055400d8006189c5cc84110016005c0e58ae5001a1bcc008808b093900865cc88a300161aec44485d8803f000c5cd8527009e00045ce401b82da116c32b4001800e000200cc00700ad005e0038054802b001c00c4013800e)) (q (ReplayFast.packedGroup 2 0x1f6a003cb9711421f52001c01d000500065ce800500062e643fe841100422e4c00580170002005400782b91736001c577800900321e441728627093a1c3c37984d680130024000400780062e640058017000200540078411015a0652000c003004200040038b930092006c45840079732002c5cb88a10fa9) (ReplayFast.packedGroup 1 0x11732004a000cb931732002c0038001173200145ce818f0006002c0b182931112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840001020000080240020000000000000a0084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840001020000080240020000000000000a0084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840001020000080240020000000000000a0084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 103, 157, 170, 173, 183, 205, 212, 230, 235, 250] 0x4000840001020000080240020000000000000a0084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
