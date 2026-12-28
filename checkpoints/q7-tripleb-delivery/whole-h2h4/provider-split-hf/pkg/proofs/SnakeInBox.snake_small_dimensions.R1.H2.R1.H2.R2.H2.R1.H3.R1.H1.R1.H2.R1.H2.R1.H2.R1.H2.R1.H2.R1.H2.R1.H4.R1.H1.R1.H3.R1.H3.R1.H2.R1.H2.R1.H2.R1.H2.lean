import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xda1a432825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e2344668c9)) (.fork (leaf 0x102175) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43282d) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x5a034)) (.fork (leaf 0x17a2b45582d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a89d)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd219c32863)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xde1a433863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e635469893)) (.fork (leaf 0x1021e43b869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45582b) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61bc35863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d459895) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ca1d432825) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722c454889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba15422815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f62f45d83b)) (.fork (leaf 0xde19c31827) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a232462889)) (.fork (leaf 0x1021c434831) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844f899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21b43582d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234466891)) (.fork (leaf 0xfe1dc39867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1942682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32849) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x6b056)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d63346584b)) (.fork (leaf 0x1e61dc39853) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1c629451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc51833) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f22e45a899)) (.fork (leaf 0xde1a433827) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1762744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1021c43786d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x132834))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee35c63897)) (.fork (leaf 0x2022043c861) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346284d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2e45a895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10213d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021f43a83d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3346588d)) (.fork (leaf 0x1e61cc31833) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235462855)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43584d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x112a23) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x102159) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0x128820))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e63ac71863)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xda19431845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622a453889) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1be27c4d897) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xf616c1d81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17a2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15629451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45a839)) (.fork (leaf 0xd219c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021e43b839) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61ec35863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x2022043f879) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12781e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e27c4781f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x104a07) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xe618c29833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3646a855)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e23c4580f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac3284d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x18624c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13a2540e815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114621440))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xea1b432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0x129822))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2844e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1f61ec3585b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a839)) (.fork (leaf 0xee1a433827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635c69853)) (.fork (leaf 0x1021e434839) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436869) (leaf 0x124818))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x12622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0xf21d439855) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc568ab)) (.fork (leaf 0x1722d452895) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc5a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a804))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b635469893)) (.fork (leaf 0x10a177) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe1bc3384f) (leaf 0x123816))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61b43584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19a32c4684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62cc49833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [73, 121, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1ec3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x5602c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3945686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ea1d432855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394668c5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e27c4d897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc3585b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215429845) (leaf 0x5b036)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e61d439833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746689d)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45a899)) (.fork (leaf 0xee1a433863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e43b859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae31c61847)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10e1d9)) (.fork (leaf 0x13a2444688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45689d)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x102a03) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5582f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61ec39833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17627c4d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1b435865) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc32855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a815) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1622a452889) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b899)) (.fork (leaf 0x19623445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xda19416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219c32829) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d638c5586b)) (.fork (leaf 0x17a2744d81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1722d44c839)) (.fork (leaf 0xee1a433847) (leaf 0x11b806))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x20220438861) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xf21d439865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c457891) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61b435863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10613d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c63897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61cc29833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x87)) (.fork (leaf 0x1d62ec5588b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11218f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x112a23)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xea1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234466851)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722a453889) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1121ef)) (.fork (leaf 0x13e26c4781f) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21a433865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d63346588b)) (.fork (leaf 0xee1cc29833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16629451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722d454839)) (.fork (leaf 0xee1bc34867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13e2744d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43a869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10d1c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4e899) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x2022043e879) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe619431823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a432829) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021f43d875) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1e61cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1a625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc59833) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235462895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1d62bc5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3282d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x18628c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x122894))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1f61ec3583b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a2334658c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c23827) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d232463889)) (.fork (leaf 0x1021c436851) (leaf 0x124898))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe21b43584d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x10f1a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43b875) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3382f) (leaf 0x123896))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61b43582b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1422744d895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b23544a855)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5702e)) (.fork (leaf 0x15a2ac5282d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a631461883)) (.fork (leaf 0xe21b43284d) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13683c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca4055cb3d0e9202ac3a3425384a62cf2059c0b3015e1d1212bc6430c9a1a7a051c0a31679095630f85de84a702e4058874484a32d1424d83108497273c4dc8394848f2cfc24d819a846f296c6078a5884673dfc2268f80845f262c5ac422b9fb604147ee40a38142028c3a2421b9256086a114c6490cae1a7a113c69917c61a6a110c7d50fa603b210ec1cf0475084e4dc8212843724a407641a183422cfa10cc81517f2203204ac095015e03c210bc66717c6199204bc09701e1085659e874717da1d12109c9c7139e2d1c199839484232d244b98c0912d9083e06f80f083ef07dc5a3420d86262d12105c3c5168908263e88200840f2cf42d28a730e8d081616582c501d5080e59f8121092e05da067c96b019e25c2100caf3101507fe3e38ad3157507f607b86db0e4a1b4a0fdc245174a08fa0cdc19b167d07d64bc81f483f30cf419f80ea83ef07c44a481f592fa03c20f9c911122a03b20f8cb47128a03544a441ef866a0cc407541e7859e05fa0f2c33b067203aa0f1c319063e03ba0f0cffd201905ee0bd8e3683bf05ec71a41dd82f638ca0edc17b1c6107560bd8e2e821f043c6a241d1821e350a0e4c10f1a8107160878d3e8387043c69e412d825a34da0e0c12d1a6906f60968d32837704b469841b9825a34ba097c12f1a3106d60978d16836704bc68a41af825e344a0d1c12f1a21065e0058d08832b04dc65b418d826e32d20c5c1371965062609b8cb0830f01b464a4131826232120c2c131190504ce0998c76829b04cc63a412798ce05340938c588307053462a418195a617c4401417f874e0e520bec86f167d05ee71580011c5905e640c881b103a207c078890512122d620bbc197167d05b64fa89f701d905ae59e874d179e1d2a0b1cc8d191e052e2f98b40826b18245a4412f9a1a03dc687412d9a5634b4091c6f902462cfa094cd1b171a3472092cd471a9204460a58157167a1c8459f410f9a7203ec69d40db99f633e45c38cd080df036c672400b801633d4672810d001604ac09b8cf500de329c65b8cc9001604dc0368cf500de33dc66e8cdf19a2331465a81631949043665d8b83197901be6728c9d16ee327a005c16b00de04dc65c812b195604d464d8131191604440878125025204b4086800b2016402460d400b801630a2086c10d186d04b60968c40825304a46274125824a317a087c10f18dd04460978c7c80df04dc095806d026204cc6668ccf197a32dc6538ca9193e325c6428c7702da049c0888c5718b2314c623806f188905b6633868118c505ae09b812b00da33846718cd102c2332465b8ca902c732546468b75191d05866688cbb16fa32f20a6c14d188603cc622414d8222311a09bccad01f232ba095c06d026a3262036c137029a04ac093811118d231ac6318c5718b2314c623806d188905360998c78826f04c46434135826a04cc0978c7a826b04c4644413398e2000c639413198fe03d4640412f821e04ac636410f824a043c62e4125825204946264129825a04a461f412d825a04bc8049007183104be0058c26825b043461a412b821e049c62d410f824a043c62541258252049461e4129825204ac8039005182d04ae0058c24825304346194127821e0444624410f824a043c61d4125824a049c80290031829049e0058c22824b04346184111821e30e4088812520023ffc60841258016307a088c10d1859043e087811120064004609411180163082087cc2f021b2ce4615400b966a3072004c009179a002a085c0091796002a082c0091792002a07fc009178e002a07ec009177e002a003c0091756002a002c00516d2001a07dc00516ce001a07cc00516ca001a001c00516c6001a000c00116c2000a07bc00116be000a07ac00116ba000a079c00116b6000a078cb3b166e2d52077cb39166a2d4a076cb3716762d42075cb3516722d3a073cb3100150396581800a81c72c0400540e19512002a06fc8bb000d037645c800681b322dc00340d7916a001a06ac8b3000d034e458800681a322bc00340cf915a001a066c8ab000d032e45480068193220c00140bf90fa000a05dc715000d02e6389800681671c4400340b18e1e001a057c70d000d02ae3858006814f1c2400340a58e0e001a051c705000d02863818006813f1b2c001409d8d8a000a04dc6c30005026630d8006812f186400340958c2e001a049c613000d02463088006811f1834003408d8c16001a045c5d9000502262e78006810b173400340838b96001a040c5c9000d01fe2e3800680f7171400340778b86001a03ac5bf000d01ce2de800680e3163c001406f8b12000a036c587000501a600385830009019e003858100090196003857f0009018e003857d00090186003857b0009017e00185770001017600185750001015e001857300010146001857100010136001856f0001012e001856d0001012600485670015011e2908008808b0b040024043857a001201fc2b9000900f6158800480730a1c000403585020022019c27b001100c60988004805f04b4002402b81f60002014c09d0009009e03b8000804b01d4000402380d20012010c05f0009007e0028023000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x396a18ec31d1cd105ee706817a8313382c0c441859c1206120eace050305001e1e981d5000e380c1a28e12800f001c71043d39bda0f466ec83cf9b860f366d683cb9b320f266c181c39ada06e60928d58834733fc0a64125863204940e181b91a3e33f40d14125824a352a18ccce7062b32fc669413598a604d20f0cc51026906560f08195062a3fca0cac1951ff507860f08319062a3fc218cc1951ff10a1e1438fb306323ea2143c2871f790c9e1938fb106323e9a193c2871f75077e0ef8faf06323e920efc2871f7107760ee831b1e69077613d8f4283b7076c18d8f3283b709ec7a041c983920c6c79741c984f63cf20e2c1c503920c4c72a41c9863e398a0e2c31d1ce106f60de81c50626394a0e2c31f1cc106f618e8e6e837706ec0de83131ca106f618f8e5e83770c7473641af835e06ec1898e4e83770c7c72e41af863a39aa0bdc17b035e0d1470d41af800e38a20c4c1df03120d1470c4189800e389a0c2c1dd030a0d1470b4185800e38920c1c1db03060d1470a4183800e388a0b1c163039202b469181bc82c704946a7414d829a07140dd81af1a4105360928d4c826b062409a8163030a05340c18326878f1bac5a043c193e61b7c3e3837a8417230c464820b07250bfe13889950731040607b83dd020e040214bc0f305fd0a2607b82888523000414b83db05210ef607b814f023a04021ddc0f504a9002624c8009078614f42b143b98cd22f643374139847a2e64120410981f6112c08b81a5021204e2067c0cf16910ed63c18b3e87671ff45a043b18ff62d021aec35d168d0ebe000888881ff03fc54a410b8216156a1d6c0f90c390e964a58b46874725b45a4439192ea2d221c7c947168d0e360008290871725245a34389800617421c3c0fd13cd0e1607b810086bf0d7c5a3436586ca2d1a1b1c363168d0e0e07d871680f303d403c42c381e600b20cec19d167d001600282c286ff03fc259419983322cfa035c00300d50dee07b86d2861b0c345a243798e8a2cf21bbc74d16790dc63a38b3c86df042c594430b86162d121b5c97116910d4e4b58b4883670024599418b8ff22d02099c0f50bbd04360048562815b06cc0568d0319f21abc67d40ad86a6062c672810d031633941a980ad0266335c65f8189026a058c0c2814d064e060c6288b6d18a504366688cd5021a04ca056ccbb015a32f2158ceef05623bc216fc2d705be03aa1b4c8470be219aa1b0cd7f0f2636021adc3e301d50d66004853f0ac50d5e52e8c0114a90c9e1938c648317062c6764317862e3f421aac3171f9d0d4e0c58cee82c7058c6484135826a32821a8cb41103a1ff21a7cfab09463eb21a6c49d09222d5a190ce9b06423a721a5cdd51042375a1a4cb4110361b8440043479dde25fc77843459c2221d470743439bc637546eb8ba6833f067c59f434192f625dc5ac433b87420efc1ce432d8c0e0802195c49b028211aa194c8c70b3a23ca188c7250e5603b20cbc1d903ae03aa0c6c3c5078e061e303869882c301ec04288f0826f0dbc4bf8b46825f0c445a2412d8e721cec076412b81e61642094c7350e5e03b2087cb4110022fa43fe406f96822b4436f87f880db3a6c1978e9c801704a4194810f025a04c4694812f031a061c005806d025604dc6848cf91a1632ec0b0806f197a33ec31f8c8e80df3254654806f197a33ec3398c9e80df32dc6528cb5199633740378cf0830f061c662819701b633620c6c19701b6063466e8cf30016342a194c1251aa504a66b38d65065235540948d56865304c469281c103a206d60928d50826306d4194818b19e604c40c68cde8653341c0c58ced19ca341467d8b8919f1062e0988cdb19b20584099c127198104c60938187198d049e0c58329065604c40998327024d0cae0b18c92865304d46514327968a0c9c63185b718c10c9e59f8c6300b63182003ce1d000e387a18fce57000a396218ecb451cca0b74733431b9e5209c479543199f4229d47d143179f9a0ba47e543159fda042c7f741959fea00247fb418d830e332c0ca81350256329a0c3c18d062a058c0c34315826a3292189cb451c960abc724430f96822b4437387f88613045c0d2819e826b327409a8c9e860f23144dc859b11e50c1656887bb15810c0e2f5880286031ffc5a042ff8c4216642c842fd8c3e188407642f994d6296a17bcf7f089e3e02050cb41014a02843fd42f5811203c2179c943168d0bc63fb8b4085df295c5f88a5e85db27ac4f680ec85d71d2459e42e995ca2d02047c69d011e0b9e35480f085cb03041e2839685a711bc23c8b5685a3112422580ee859b0fdc1fa80ea859711c423d8b5685832d141388314857f240c48680f0811f1a740478698857b25145a342bb89e60f7c27442b994d6230452b42b788822e4421d42b58f5a1ecc5ac42b38c4a26aa158c98f131203c2156cb8f03390a8e4b78b48853b2304479428f9b0a366a146c97517be25ba145cb3f03422e440cd40b381662cf2144c6dd0da50a0e47f8282850f3ed407f8fb6850b2e8411e421d84ca0872141c6ad13cd0a060788895129909fe1cb8bb9072509f675f8ed484f73cdc07e8f3884eb3f5c13a4279924a24b41c9422b84563f8213ac22b1fbd09c64ee8b4884b7096c34f426b81ae037447842638196033447842578c86193412b825b97aa1a8212ccb3d1096)) (q (ReplayFast.packedGroup 6 0xdc22c2cf7f0aca3e022c1c135069e049414781b906c235aa095c5ad0b2a04aa2c0cb3f04ca15fe090819e8afb3a1c5a28ea91d5615ee1908e8f1ce639ea2bccea51d4e0c8473983d08adf08ac1fc82750add15de4068bf5101515b63de8b4089af29cc26b4401903a17ec407416394d6297a005c34f0802058c6b485750ada002a0b1c163001515d628b8d548ae73d144fc8f46869f346c1e38d1c83c30d3c5a24135826a16a40f045719e36273c78c456f9fd606522b6c1310159124e2498b46815302a413684fc8ad705242b4c49508d5159e05b84de8acb288450f80f08ac72244503456181b203341d1455f962a27a4562439181aa032c1c840758d3e01d434c455d81e2117c44b80dd11f513be57984ee8ab71aa42d0849f0ab32f5c33444c58bf613122abc6ab0d5a2d622aac90114ca23ea2a9cb47113a17c415e453d8a7a2f5c22c454f8d4e17ec34f454d9682018c03386e508be02ec1804545892e11aa1ddc601077514fe42a85a5042d11665a0881b08b114f65a0881b0dca0c0210acb3d14f61b9c10a453b967a16945398311015514de14c852a8a6723d406988f28a6316a42d282c3028e2cf2297cb3f00aa2cfc250812102a605da273c0ed02521bc4273452d90ba215411f813d167902be0c580af076514ae155838c8547036406682a28a530a6c5358a06808b01141ba80ee8a4f021404086648a4b181c1134523864a03ba290c50716ad147e28684e888db11b45ab44e184ca138228ec78b01e113ee5a48af30c0e0d4a0dbcd7f036e360210cc3611ad60c5a0a6c4fb0215049e2fd821881b7049c06d814c8a3735fc3d48d8083031b8442a81808a333dfc5108f808a2f35fc0d68d8089cf05b4273428d851a2d2221dc43b176210fa28acf5f1ee514460da81d08a1f36ac6d944f7862213da052c811014a202a280c2db05aa03aa27fc1cb039a03aa27ec24d027a08fa27ccec51d99111e71c889f1c751116223844489ef1b541bd44f595e6181c19680a5102113be55f8c0f1579139640c84e489d70dec07640b181620c02273c0ed0dae0dea272c81f16b1138e7738efc89c3055411d403780aa00da26fc3ab072913761b8807f06ed135e1888a56826f04dc0774445888a2d5a26ac077010a1a6a268c81d01e1133e1378b56899b0b6c16a819689930e645db8394898f23d45fd88f6812f2d24303836b019e025c34f44c5903a2042260c81d0bfe204225fc00101d912ee2d088f508fe02145eb866c8973225c48088f6896b179409944b3940e02c4507424184762e5c12044b18b4623d404482ea895f165c09544ad8dea206c40944ab8d462f7c34e44a994d6129e44d84a591e6020447d4281968e07dc0fa85ef0501127e2d086a90cd9124e0fa80f1112a0e92248c6a70bfa1a7a247c477065512365a3889b15c60af2244c5a514f623ca242c6030265120e4e385a50be22154333447f810a020433444698316024c18044658d4e17ac33541e983d207ac0bb44638b3604aa1eec3dd07b603aa230c11d0709117e5078a0d112e1b94078445d941a035c50344598dca0ec21f0c891075d0d6e3948840855b2d1c2f783b301320e2a09fcb3f055a066a05ac3e106b500de01b80b5027e0b0a22bc3f107de03aa226c1a5035203ba225c4f309d1112656789e915750b8e319813285c30b8417180ea886b27c44f980ec88671eec5a043ff9eb63dba0e4cf4b1e3e07221facef51e110fce7648ee487c73b2476f43d59d423ada1e9c0071d150f4673b8e8a863b39dc74841d583aa0c721e7cddb1bdd0f366ed8df48797070c6e243c99b5e37121a2cdaf1b9506e60dc8d9a805b00b46ba431f9ab635d218cc02d1add0c5e6ad8d6e862b0c4c1fa8ef6862706bc1f98ee0835f06bc1f18eca835f060c1ea8eb88307060c1a28ea28307001c18f8e8c800f0c4c0c181af000e3902189c3131cf1060e141818307a6381a141c28307a237c2141c255079e377212ac1c3079a371a0e1c1c3079636c20e1c1b9079236720dcc1250386361a092c02d037235c2016c1a3024a3572007c00f001a03cc0298205005903f64e180fd050503d649585e501ea1f2c3018254824f049c1ff414d824e33a40a683191a01068e09381a3062a33aa143c287062d0fde1fb831687f70a1c1fd443187ee0fea217cf7d1f2110b67bd8f9088573df47c744299ef63e3a213cf531ed110967a98f6688473c540ee44219dda3c0a20eceeb1e05106e7768f0088333bac78044179d7e3b5a20ace971d59104e74c8eae88230714741417b9bf605ea207cdfd02f510366e98de6880f37446f344059ba637a2201cda51b75002e0058d928803002c6c843ff99d2068a093c3ff024e330a1ffccbf19ad06567f2819483a33f8c0ca41c19fca3fa20dacfe31fd102b60568d7882c702b46bb400b815a002c6be413182c6357a056c3ff036a07440e080ad0262349a1ffc1631ac50ff60b18d60832b3f9c0ca422b9fb208aa18bcfc9062d0fee7e3831686ab3f141aa43f99f860d52143cf9f050d0fde7ce8286864f3e6c193431b9f320c9a0efcf9503bd077679381dc83b73c940ed427b9e4609ec18d8f3084f709ec79f43f59dba0fce76383e39d6a0f5674f83459d120c7e1898e74838b391c0e241bd9c8a06f20ddce4303750c7671f81ae8627001c18e831f1c7a0c4c726431f863e) (ReplayFast.packedGroup 6 0x16d40ea41898b6a0622207c5b5081d05ee2da817a87a716d41e941838b6a060a362cb4715a60af2361cbf7158511d605a847508d51b064d480c707291afe132823a8d7b13b427885e68813227c20485e31681042e278810a8d771bdc1e046b98d06117405d80f08887048422146b780b616cc0bb46b580aa14c2359cad312262af2358ce950af91ab631188471081143e4f6837a89bb378c1a1834b0a1d114e229845501dd0dde6bf87b11b0102e626e80b906ed01b674d8e9d00da148a2e6c5cd168d00be01784408d4b18d443a82428b9b17340fb469d809a015c38c86dd0dee13aa34dc15704391a5e3e387cb01d91a5674d82bf1d391a4e5a284a100b20c2a348c1230dee2cfc25084368d1f19c455c468d967e09940aa82028b6b380431a8dfe815b16d405686891ae502b60568d8c8d1335fc6c08d6b173e35a2275c43509d51a1e5a087c315a617c41e3884703151a1609186f70b9d0a9e153838c8d0728245fe8a0c8d032d1402c83c50615179e0d581a716ad04ce2f381328cff269c16e839487cb065c1f283848cfb355c18f8b3d1b12362c28b8d69062d0a16142823e8cc70b1c331467b90d6188c34f467790ea0994408435b962e21ac311835a8ceb2c5c096886b0c462102117c983045d19ce43286ab0d4519c64968b48852f014414b4663874e0e721f6c0910c250fae1f583ed0c290a5e1888296881b08f45bf8242880b10342028dd51bae37345d38dbe8cc32b44503465f96822b4423440918cd20244333442799ca163c06d41dd810a01dc35041bb83ba109a0c2c185037516d60568d8e884f16d421341c58b6a3d920dec1bd088e0714742465d837a3a0231fc1bd1cfd076e78981da8c2b030c30a463996922be2251c4a3168918d642e8b408c670bb431a43e1802a18ca02ec05d07c116ae31185aa855b0ab45a0453785aa0cc429b45e9938e18fa2dbc9130b6d11262a884488b4f018c2d3459582a2165229ec53d1681175e1ed85368a5b211c296429b852a0a6c53588fa8a530a6429442e38f8217a417142d785ae18e20aec8c702b90ce61f783388bab16cc2ea42f79efe3e0417b85d688c30fb4230438f871e2d1a18fc3fd063d07ee43a886b03f5196e53985328cb3226c53588f28cab0304264465387d60fb4075464f89922d12325c249059518fe2f8863e8c8f0b341c6463f91362b8c4a7463b90aa0c3a31cc3eb0a5518de78881da83ff27dc0ff415382a60b0e02a82c28c6b03b409486f70f6e0dea319c4570a55187653985a511e5186e4898ad30c331eec27746179692244c579836a8c2b031407546138a6603c2308c3c30a820e72307cb3d0b3215ca1bdc6df06f505762d9815c8c1b21d412045c7839e147a2dbcad307cf1eec2e343e587ca0f9c07542f196820bc40c54489967a17dc2b9872b05d90e7e1e2839e80f3030c03c442591361222211c4230849049609281b9051e145c6b4437586ea2d241a38b4680b7016c2db8b3e8b733be413dc5b91e1a09ea305ca171f0114763c7851c817302e407843759dde0dd47784609913e282a300c60716910fd61fa81c88b9f2cfc0aa85ce8bf720445f5880e896b1ee430284b48bb318ac2f287b90bb117e60a2814701d517de3738a6d140d0bc65fa82f085bb0b745a24043808603ba2facdbf069637246ef4587967a16942c345f381860b82184c309167d178e5688a0e86932d0442a83488bc31b8c50345df95022a0c1a045dd80ea029404b45db9246249c07645d9924e18140994339867211ce14a82c50a5511b6239846c868737941a18dbf1b91175e2288b568bab1c7414b45d3809e03ba2e8c5b51ec5173e24d81768b9b17b407845cb892e10da21fc497087d11860a884608b931f442e3caf315891716435880a8b87211c5a045c1908e17c433345bf95a6062a2deca6b0ab9158e07684350ac5071e1d58337099106fe6bf8d81037e071c07742e78d4e0b9a2ddc69d17ba1a822b9cb3d0dce29b41b8405b80b62d122b8c6270cd50abe1578b448893151c2244033806a00cc0cd4117967e045c0d2819c87c310d41f04553938627345ac43f7968e2b4c2a94131869e35ac59f8b3d1aae145c0988d731b1107860f083f6884715c421141c98ae615c40e441df83c2077a13dc57104f50ff61a783fc83ab111c0ea4007869e111c09a80071d2106ee22381ba837b111c0de4411888e1042016c135069e00b2056c34f015906be09a8447069e06bc76f43d3826a0d3c22383d287970d3c09a83ca84ab0d3c09a8254862704d4223834f0625060e09a834f088e060c75b4319826a0d3c18c4283869e04d414141b9869e04d40dc4125869e04d409241a3869e04d40d140db869e04d406d41c3869e04d40e18dca8807002c201443183c210c2143c1e1050d0fee0f083fa864f0784193431b83c20c6a213c573084d10962b9842483b715c40ed41dd8ae23c5c0ee45b98ae63d3a2dac5731ea10dbe4e6836e8b5f047c1c245ab908e168a0a7c14f02a603aa122c243170a09122cbcb4701da165c44782bc82bb188439a846282b7056c0ae80ea8b53298c5348b588b4f01942d8808e8b4721b43998840871f0e3c5fd838a8b2f247c49080ec8b2b125c08e81768b271f445798ab88b2333ec3578cf88b1f32ec3138cbc83cf152c0f3458d82aa162e13282428b132cf42cc858790aa))) (q (q (ReplayFast.packedGroup 6 0x271c3a642778a2609dc00445dd84e20f142ee415983e6180a0a8c15902a118a6091877102ed086610c85750e31182e3058f7e807f18a41ea403d807a00fc0974757814e02ec406475580b6016434c475388fa0caa10cc31f0e3208641f0474f90d6061a1a9c2af06a505460a880ea8e9b169453986cd11e51d2e43a80a48e9327a42e441d19b5236cc0e88b408e8f377c0c44303903a0c0a275c6f30db213aa316c5a10d5219a22e0c62d0b811d1630388108e8718d433442f3980a0bca141c2830e830f3c1a58b4087972d041e5834b079d13f605b84fc8e7f0304296473d80da03e434a45f59b6617d217cc6cd05f11cde0fa879f06811cce43487330c610f9606283e50c29181616a860487ff36fc1ff41c1938e1b120cac1c1032918c642386308e6b03b436f83008dbb3dac0ef45ef8bde1b722c7c0630b1d087630a821c8e630b9c0b0472d8cba3a4a0edcefb03b51c9e39386948e1f1bd440d870e8e3b17b44be894e83a30d140f841b5836a0742387c81517c212b2385c5f503091bee3ca879716b117064e3859b0b810e7e163839e8df3036c18b433f9d52139a19eced907c50a1e19e833f0c2a1c720efcf611ee63e3418d8287036a077c0e8458b827a162a364c7b50d590ffe5a08da906961c2a0efc70f03be3e1c7c482331eaa0ffa360ce730d3906ce57b81b28d3b0c7415686299d0e0f4213acf8704e9173603380610b9904ce31481328abf2bcc2af4605867a14aa04acb470fce02521f2c01700260f92246c1d700261b221adc84b06b5103e02f87d30d3906f620781bc82f705ec0de4411881e1042115c17b0821070611581c0836b08ac0da4403891a100a2cac48d1da5139e2468ed0815b02b437d41899bf206221f0cd8b0df1034e0698b46857b1a5c2734297857a2d1a02ec5510d81012e0258296802300441f0405180a2017229bc3d7028211dc2a243a58f6e181219bc5e5066d02161d28b4680f701ec04243db87b614da0a3c595167d003e0a3800e8b8b240447f84e487570ccc1d584c8871b181c2e242a5854a0e32317ced91dc5163e032858e8c570ccc0bf45838c5618bc07643ad8bfa0eb2047c2e70b06023a147c28f06890b9616382e48e530ccc33142b3962a230c4ec82b28cfb151c33e46fd89a2203a33ec1cf0bb504c609886f8888f19f437c42ad9d4e1bf20f8c34b1bbd02be5a081f1088e02bc1564511967e35ac28b818286df2c1c537885b06dd109e17382fd0cd902a621381a3015233421aacf5f06363dcc1438f870456144213ac28703be08ac1aa81c104ea0652007c0bd001d1c9e07d806c8e47155c0b044bf897e1852390c6350ae11c762fc823c8e3707147bb44539bee0622021cf7f08a63e02011c02300851c666c486f88e2f3a9437e4715851e36d2389c28f07911446288871183be1c3e1aa82748e1b39f4747470b87920f3a384cea50dfa3b32192ce9b064a3a722bcc5790df90af656782bc8ddb36d46df85f51b921bb2383cacf158906166f981848507334467285910795075614181d48e0b168447a47039efe1bbc7c0460381da0b8e30182e287a70f4c0c183d50e030c8473946ff87a20f5236ec97d071d020e0418664855b0ab4078426784ce030411d459f8b3e1aa41dc435b8fa20d6a055cb3d0b4a29cc05541338f9e04ca178c6e705e11a8e3dd8b408c0b1cbc37b850e826718140994397939e26d41cb43a58be20e922bcce87168a39f474785788367276c0d945b5892203c215ec89b0579165e31a82428b1f0b9c2d385b10b072f7c351449381f203c2223c7c70f96165a1fcc24904ba090a1ddc81d1036124a1a7c24904be090a19bc7b907750c56124825f047d07261fc8274824b1b742c78124826b0cdc2c786dd0b6a07242238135069e0c5478444178dba163c2c143d5866e0f52003c6dd0b1e16d40034403866e105a13ec33704f900b62c7802c835f0cdc2c786dd0b6a06ba1e9c58f0dba0f4a1e5c58f0dba0f2a12ac58f0dba0952189c3370dba163c2da83128633163c18c42838b1e1b7414141b98b1e1b740dc40db8b1e036a147c6dd051d070e36e858f03850da636e840280171b740058da51b7908ae1b4822a84eb0da413a46fd866e3aea37dc6dd1b411be636e8d9e891b0cdc75e43a5938e1232069c52703ea03c406983a4812b07c404a46f1878a03041c944d190361342007c03b001d0e1608383848c632c7c318884083071b7419b858f1d0e060a2b7c36907f615ba377c45301f21592376cde11b560f22375c6df0cc11ba636e858f06320a3c2ba81b8895f16b425743cd87920f340c2416394d627a452b411393d2058a081c11302060e121b4cfd30c723f5219bceb1066e3ac45a489171d650cde5a383371d650d0e6e78342831717ac0c581618cd62f4433740b1817602c2042c161010a300447c40958fda0da4333807b0129050e39b8143167d062e0c5809507651b766ca856d1b2d1b5e74d89031d391b562e88f76879f0f3c0ea46d387c60fd22edc267018209021d7c0ed0bb60eba368c9b9139e0e720d1c58f03451b3e31f8e9285e72d1c4e385f105e51b3646088c701d91b2e5358a0e834716440d1421184e208443038b4887370e745c2839a8d93115c1de46c7830a377c6f946c38d862ae2014c35d00520d92362cb470be21b1208fc11f020106162da818483ab) (ReplayFast.packedGroup 6 0x1ab45a040df9bd6061473d86b11d2a139c209827d040e24a401e8221181209b43038677043621d4132832d0136048c27a8913168e24947c9854b04be09bc495816d1e0a3b1429b81a50bce2d1406f8a6b1eaa3dac17b887504e23e4c108873d1db202641b98ee701e23bbc2108efd0b42135421186371d0e23d421485d11d1e293c7bb87171f163b347718ef904f63d7c7b98f87064e15bc7df8a9f07d2140c506844f0875081e59e820710aa2d020f6cf930a960e544e7827102aa05b411081ed1f26152c3788b4483db0384311886b168a181c3aa868d0d0a0cb20d8c6f309ed008659e85a51f26125c091809b004205ac3d881b101de03e4078826b168a07ae2eb860905ad05e62c080938126203a0b4c6df15a2156c35c415b8ab603c20a3c80f070607b40f58a21087d00a6033806301761ae450582e9113e00a209cc293054d041644f86ea81c729d47c980e3020a0c4459e412b97a223da082c58701c714dc44b866081bf29ac44b8a0b01be0842070cf93092e08fc5a0863501c614dc59e831101c1038e5a086071f2629ac56886df06de283422e830101621684071850f14a623d40bc887309a9038e091880502ee016c29240e18db6081a01ec9251f26152c338803d01c23e4c16c8b4481c31bc45a2408d8bd60d42026c49702de11ac1f48304807b3e4c01e82d9168900f64928f930a96244c5a38c090ce224a40b48929009a244c5a38671124a3e4c2a5856705fa181c6048271011a128c5208a39144e28fc5a2821101c6166c231815d095e016c59f8155041e00f47c98913168e19c4492854b0ace24a402682fd04e202342518a411472289c51f892b168a0844071815d08c6016c346859b078604ac070889f05ae08bc35184f481c32cfc492854b0a6e0554346867112262d1c19d84a30c0e302447b88f301c2092c1f5846b08f6041443a87570ebd041614585e7020a08a460487570ebd04ae5a3804d1f260bf42518a411472289c51f8b4501c604ac7c98b470a96159c02682fd0b36118c0ae8b3d06b6056c59f805b0d1a13d429d856d0c6a04e430a8b3f08c6016c0a3821f08c20f1c2c48b40807b03c407c849110ea08bc14582d7007a04aa0b4c39b04f2273c1d38b45118e2d1c7c9854b0ace166c1f5815d167e125c1018a7511e6227c0aa804d05fa0b5c30a811d0866057459f811d1f26055424b859b118e03cc43a822f033e118c0258a4b14a22cf40b48294886710cc02d80710d6e067410f8461078e05a42c48b40886718547c983eb02ba2cfc24b820314ea166c463804d05fa03cc2a58463009618ec5258a51167a0ca4132843309e90ca659f811d02aa125c0cf8169052b2d042468304807b00f4226422f90d6056a114c87310ca154a107c56101aa23da0adcb3f02aa016c2a588750cf2051c30a823f04961d0a095cb3d02ba2cfc7c98a3f1482118c02d84af0b36289c51c860707b60b5c155889f04a20ca447b89cd01c204ac43988650aa608bc563820e8257153c11480ab057d038e7c9854b01e6079c323829501862cf430a815b0baa04ac0258475167e016c08e8147033a21d410f854f08c20f1c0b587a901e2037c06a8a0a811b2d140468271125201347c9854b05fa181c4958a3114960c440948071168a2cf459f818d0d42084429b88730b32037c07182e7142a155c565836f1681166635486a70ef22d02046c271042216647c98495125201344898b470ce224942a5856705fa30240a48647118e118c0ae84af00b62cfc346853713d229ac5308ab115321dec494804d05fa181c604867110ea035c34f80a5011a0b9c06a875e8ef71adc0918b410a7a100407880df08bd16662cc8b40852b0a5416b4599967a166442a85728ef32b4422f475f8bc62d02323c54b03ce0fac3b1463b811e0634368853281af21d41328200811b166c091854b02aa013416c849b05fa12bc231805b0d6e18a404680d701ba037c47c82110da1023617380f10ebe0234368866c888f03c415f87048043067c010817686cb18a40cccb950331086610c8446804700a4011836486c70d8c0a5863b1681178632380ea85230aac148420f8bc2083c50742c180c2018c15f420d968a09c41608b7104190ee61dc866f0cd2052c4e7835c85df29ac17747778e320d84223402f805e10da3b8c985131a2d623b7c0b707551db64dc855a86172d1424a82ab061504d61fa8135068e3b120e1c1c303091dae77d827a8b7f16fc5a047698dce198221acad1086a2b12058c469016203c23aec75d11fe05e2333c635049a199a102c0eb040a053c161421987fa2cfc6b58d7304311d9e6d98dcf09b90bc65a0885505e11d4616e88c304fd1d36313839283e30b740b141c383460ff46b987191b6a070c0f88b408e3b169453d8750837f271c38e40938246067a046c093011a19da0dbcd7f1b0206fc59e8361167e06dc3a642b39372249415944878352013c09f414d890e0532347c3330d1d1d965a08ad107611d8e23e856a8ec311dc2b5475f84e20f14248475d89ca24040bc4523938e169433242eb8b4a0baa197c32f0a450d661e1850b06b118a643a8628883309f420c475b80ea025a267c25f099d0a065698280884b271c21240b981722832101c1550eb505460a880eb00aa080a3adc54b08d51d360d880ee88a329b44f48a06889f11442278b568c07)) (q (ReplayFast.packedGroup 6 0xf2108c487167d07c616c81f0841f17bc5a341c183822d1a103c7b50e65080643586c883db01a42e641d387e2074c2d741eb9582302455d41e9858a0a4201bc2db006d079e566836e836721cc0d941b187de1812099c9150265064e48a82e282f3273c17f404d809a3bba00fc7770431007600f801d036d056e59f813d0b01051e4f482ee81f703ec15841398dc605aa07ec98113aa03f209bcb410aba1b7c32f40e7962e16aa071c441172610f2070c3df091d035e59e8a730b4a096201ecb3d062229cc01e40d197ae1d9205ac3a90742179a04ec3a907421112026cef106ea04da023c2e701e217f4350402982aa152c1f58544804324ac49480b500421eec5a040219f262d1424d8671124a244c5a382d9004200a44b180e30a960cec0a482af008e24ac494815d0c662d02023c04d04be09bc06b812307d615142e5843d008e0b2a026c09b1f26008407189290ce224ac48980291812257c4b1854b018a030c5a282d9009a02740688ad1168103465a38f930a96031406080c3018e2d1416c80e1162e293c53589e91682126c16c80c1018e05242a580e701a21a7c350805b0c520dec076859b095e0fac24d8753065605bc12181e90802037c07840e7833e066c091805b06f6118c07640b5967e05743198b40809b02d402640d18d520b9c35380d108bd03867c9849b029229ac4f48ac1059a1d4c195848f02722d04070836f13d22b0453582af1f26075c0cb81cf0bc2227c29485e30dbe034407686cd05ce166c2318a61095e23dc34f805b01ce18a4200880f0b8a03c2070c24302de067c0cd812300b60dec07686cd08c5027601489290ce224ac4898b47004230244af896301c6026c5a28a6b013a2b445a0409d9f26294416c80c3018a152c4f48ac1059a2d04195848f0652030406380c3018a0abc7c986150bc2227c29485e3013a034407682e700e21a8204dc09b168102a65a087bb01372b4429e404d891e2d12014c0e30042258c4af892512262d1c4958c090ce224a47c986a302b605240f3802902522cfc7c98b41055e2b4429e809b1f2628c4529804d02522cfc7c9854b14a2292c18280f7013e035c11d81d905c2092c070404d81da0bf4038859b0b76037c17340298152038c5a0824d1f2619c44898b47124a079c0a4854b0c6a1a8c010896312be0abc4958c09125201347c98671124a00a45a2404d93d229ac568853d011a2d1416c824b02d2051c1d283c10dbe089c59f812300b6125c0498251033a11742238a4f009905a607686cd05fa166c29982e70cd102360468b4082b724a449580a90c6a1a8c33a40a9925624a4054812d162e1a8c43586ad1681051e5a08ad107821b7c4028300827319ec33a86570ca2098c17340a99f26038c0a4854b0d4600844b1892b125208fc1428875040204e401089631f26038c35181490a960a1411f88750402257c136826f044e02a40498b4481531dd47aa8f931ed619c44898b47124a079c7398deb0a96038c05482191b7e0ff40568db91b9a1374229863f001610141158d6b19ca052418a802112c61a8c10089511de23b647828ec50b22051c23383e909be0e547df8cd107520e8437482f70dda061473d86b11d2a139c2098ee704fa108477e84230c6e10a42e88f771f160fec0da81c9064e3e1c7b98f5f04f63be47718ecd07fe1a720a3cf93092e048c492854b01c600841578913168e19c42e5843d008e2d1416c833b059615aa09ccb3f0dee0574076409b968a0b6404d4105809e066a071c92912562cf418885a516822cf442a857281bf032c06688f68137126c340403d8db6161a014c54b0051008601e821b00422cfc5a083a481270f5c2a582d90ec100a616c86f080433e4c01082d916890086495803d125200843198b408043244c5a38671124a3e4c2a58567007a086c07b892b02da24a41108c0901be031c06083eb0c2a00845a38f9307d603dc30a8139092e080c53a860702aa05b4110854b06fa024c07d86f301ae13dc59e853709d61b64096809b02de06b422682430052051a04dc19b0b02203c5a280290ba5024e1388f9307d603dc30a8497040629d40608607018e152c0aa80931f26125c1f582030a962d0407186de81270b9c34f86a100b618a45a08f9303fa2cf45a28537020a0b5a010c39b139e0e9c010860701ee18547c983eb018e055424b816d0442024c7c9854b0a6e125c1018a7502aa05b411086f309d61b6406b812d013605bc0d68243028e206c5a0409b82aa125c2c0880f0176282c44f82d71689024e04989cf0272026c36f8b408137113407c8f93092e080c2a58b4101c6056a049c58101263e4c2a58537139e0fac07b86150272125c1018a750182031c04d80f902d22d0204dcf930616016c5a2804f02aa125c077830910ea035c0478b410136038a049c6770125008659e831103622cf42d281391f26125c1018a750c0e05540bc82890246026c40281eb14ea3e4c0aa802103260c2a0f5c19d00b6023c5a2826b03d505e659e81391f26055424b867702f200840fe8b4081bf244c5a38671124a3e4c2a5856719a2068c1fe80ad001608646dc84051ad6055424b892b007a086c49482211d8a079c13f83951ce609c41d489cf074207b443a826d04ca14946728dbf065a016c2c88dcd0246027c04d86e909ba06743768411031218fc06f8875162e) (ReplayFast.packedGroup 6 0x114c0de865d062e1ac420180c5043e104c57986071db207ec38b85951dce10842b684d90996073c5a089f70076355c26d84d311860b743788b49040a35ac28b8ed9069633946d48dbf03ae3e4c7828f6b055612840178105009a3bf431b81bb1d0e0f4c7678ee31df209ec0e28f77085e077c1fa83e3035e3b0c1be8e72826b300437540c996822cf436689f7007707f41558690806f136c2698b4911860b745a081d703b20e4c138819301d603cc064829103ae07640c980eb01e605b416e8413058601540e78dbf1b520da45a0834b080e136c26988c30de2339406d83fd015a36dc6e68de306da086417081bd1ad60e4c26c8b4915e6181c76c8f05099615b401d8517006e39cc668832911821b342c881d11d0e0fac0cc8e7b1d1e100c09a81fd02ea048c250819c826b355c0fd81d50e2e0f442ca83d51dce3b3c2108ee31dfe18dc0dd8135108e070a09acdeb0b22334428b8d6b069636fc0d78efb04f6071409a8f931ec23de421786dc819300f4076821b019213ea0fdce9b1d3a0bec16086910dae1bf20c9c4db09a60b74461839307860efc1c6841309b22d245a084cb0ada104459e800109b2073c26d84d315e6181c5a084cb0ada0aac2508011086e110444f812304a2064c4078873064e07ec18a881f0c6a093c227844513d22b442048a0914d2298c36f87ed0aae0bf433544139682076426584d90ada0db459f813d029e2cf4208c001118e05b407681fd05561a421b6c1cf169215b410286cc85232d2426d84d3039e2d045178a4914a6075c0ec84d90ada0b74366803d0292081459f849b0522123c37583c1113e048c00880eb0c2a015416181730339081643786f7065900ee075803b04090d9e1b683670bcd0fb6167854308d5047e27f811f01d50f362ac866c867b1aac428833c83333a1c1e6416b967a29b40b54177833205da1f5ce87168a0c5c20a87010c7d0f3632e8e930af90ebe5798744840f2d141e28206875b2cfc6b4836106a10eae3b38452822b2cfc09e8114853b29ac448829c871b273c2644377822a2cfa07dc0fb00990dbe1b78eee8217093c29a848b02150c5e2098e871d250bbe0d18316830b37ac177818486a335cc38c42e185de06220e8cb411b5207440e782e085d7169432d40ab91862cf453980aa854b228444683ae850f21bc3038576847337346f14235942a286c5ac422f94e60baa0c3c86f030d02ae4dc85a5015608bc1f64095812a2d220dbc377036d045608a81a5033d089606e812a840f2d141558692812b02541038b4708222b8c5a04207812a2d1c489418f871a2cfa04acb45018202dc11a82250c7a02544ec874f00b6063c10383aa831f185400083cc812b2c5c1d68239031e2bcc43589e9046a089431e868f012a11cc3318615031a016c2e185a3075502561d6823915e62c5c4f4868f01860a1c31e886b054a08d41128351012a29ac1d68af313d221ac14386071022225c1f5889701ba283c50587ef16810fae09588c11682080409680f486a3023c02d8b41098216ac1a883ab0a01081e1038b4086a30b9c078835107d50f361d6886b079a2d020acc15916790a1e1188239031e0eb458b8287058a2d02143c2871682211c07a81c3082f24a4208cb170e910fee30389d9019d0fbe42381c287d71b442ad43cd8bb204b431843ad8f6a2d0202ccb3f00b20eae59f811d071b12840bb4385967a16941bc4383868e13e21bec1ef08e50a964f4809514d62d044238ad10f861532149c29305490dee44b80f0831f063c5a0424d8bda09321b9c5ad01d9051e3668146831f063c3e14371941e2fa4505418f962e030c06284570589008e5a3818f025e1af4011436f8ee23bc204ac0c3012a03141ee435994f61b9c2c34095812a2d12083c92b090902565a0809506b2039c59f8231020e2cf41ad435986b22d1a082cb3f035204121acc3db0c29041e08383bc83271f441c641598b4a0dc204ac159016e08e4118863d03262d0442385f10f860b8c2df850d06162d2448989c701290936353897d0759064e5a0824d16922bcc3da8847046a08c40c9838d02460e1430a80010385093605b8b3d049a2d020acc15901ce2d020acc0b70d0e2c5c1188b3f077a18540008b4912262d042e0815883ff166c32c40e3855e038a0acc1ff02b10d4613886010cf50cf62f88570865335ac59f8cd10b221ba2193c87510d613f2182c8c302c5031e44d80c70f961f1c30140c7884a031c5a4861a818f0c1422480c7064e2d1446183ab05fd0c9e182889b03810c2e199844a818f02dc0638482860b244c5a442ff890621542f88be30a45085659e85a504290686134849906b1067e59f819f16e206820dbc51b092606da177c1cf168236a42fa42c593d20b12174c2b100060132171cb4115a617c41d940b9967a1b9c5368289062202e2170cdbf06960f32162cad103d50a9e53d8768852b2ff447c429185be0caa145c14309462fc410842898dce29b422e428785d22b3c28f8333168d09e643a86070d31098e13d833d1df5097e4f4830484b32bcc48989e90e0d0946091812110150936311848284972cfc24b857e825704ac47d4125882e049459e423f8c4a276412d423d8c6a211c11e40958fde02520a8c151167d070e3e88674837306e40e1422f89622cf2114cbbd050d0886492855e81cf1f0c073403d80be)))) (q (q (q (ReplayFast.packedGroup 6 0xd841a241e98c2a0e040f4447385b2152c13f430d8aa22c542394091893e03c200dcb3d1096188c316809080330c3400d801886ab1b547c5876b06a901ae2cf80f08083010403543b5815a101219ac3350769121e7398e7b090d122605f84fa87070b641be435f913e052c4a0835e86fb03041e2827e861b0c34203844d06fa0e0c27144878d82164406b44858fa608121cfc0c1073d0dae4ea836a83073344672818286c333441b0416b8a3a05aa113c0f1008e17f4313860d044d060e2c8818289073d8422281de885b18dc13dc5b9038907262dc81c50e363d54119842a838b3d7c222842d04f607220b5c6e302d506560e28194885b3dac21641df9ed6077a23ec6a702c111d6167862a8033101c762837d089a3b342718717003203ea239cf0508990df676c84071dc6107422641c784f20df20bacaf30d6502de0ba80b70c362d2205bc1750f7602dc5a482c4816f2d1c5a281750f76154458a80b7038e2d242778ad0883729cc52b86c30e4a106a231c54b0a6d04361e18541021900262678008845f2cf442a822e86a32bcc1a8445190aa023220dc92b12521b3426b4351962a249436142a1913e0a843738ad108a10c6e43a875483bf10b40ef42758daa3e2c18d841b0b72108c7af81c51ee609d20d1c351034511867c9831a889321944398b5887ff048c1df417582ea2d2411042f3967a17dc179848882eb2d140ba82191691028e051880e86f3029c407408181020de213dcf6b1f163e347bf8f810a323dcc22a827a832b0ffc0ca43518aea0d4206dc0db0aea00b2215c42d089107261ff842a832b06547c581c8889b108c31b84290daa11261ff8f8b085706d40e4c31b039107160e2842a888b07147bc44318ba210aa20ecee91dfd101e773841c8017002c2034405801610121ffcfbf086107267df81c88337273c2a8899b073104fe09f819a866b25dc19a436d97a20db21fec0db07fd08863dd8220852f21541fe417782ee2cfa148c297168d049614881248887154433f431f863e2d12148c1a3052108be1178b3c805b00b438c443f8966157200dc01b0e2d066e0ce819b024621d42bb437981120de2193cdbf06960c9a209c05101d90c5e46f88e106e10ae64f582b8861b0c3418b44038a8e100a036c4d102fd006e03080630d29006600c801b00d90c963e18412836f39cc360831d062d032628284e880ef1c5c06486d7064a06dc1e5407380ee01ca1c9c56508bd02c6341845d016105060a083928867179417c440387b2100a217c05b02461dd40ce4425851e0d92210c9b90719104e58b82c4882303dc28040e185b2150c07044099efe3e043058a1d0aa50cae16c832a88070ccc27985c68503227c150812a83a32d1c489828082db05b40e8422195a2088218fc72d063d0dee73d837a87ff16441484177824212840bb437b85860dea0accb3d0dce05621fec6e70e390fee5a382a109e60d721fbcb410f750e7e19983a7073d09ee13d8f5e863f0cfc2bd831e87db14242818b5685030a045a3406b8352013c03543eb83f636ac3b343e18a8e0da21eac1550a8901ce03988f687a321d4435823a8793165c04643bf88722f1421e43b78dfe263c39343ad892e110a14bc9c7052d05fe40885fb02fe203a1d5cf7f143a3e021c9c47d07d901b60368b4485f70c3417d437d83460eb46ab437b863e0c367438e8e825f04bc5db830c86db2d045a385f115a616842cd80ae84070b6424d8202840f21d4436823a82b32cf453d8158802f1d7447a88fb0b420dea00acb45002e005428082068347068c38c83e10d120bba1b4c0c104da08ea0bbc177167d0d965a086c7069509ee13d82e91df10d86672859106310d16389857505490cd64bd86fb0e6d0ca644f801081b3035406c88f6842b215410a43279b921d1a06dc0db0e320f8434486f8843308645a342f38b3a0bb2009c2910e2a355c1b080131aa9086644d8ae305e602120fec369043105ee00582ad080a07ec0bd402d83fa00b218fceab09cd0c5e755859485f73aac20142e18cba0c5a161c65d1d290b0631f8316831337840c440ad815a36da156c0ad1b71002e056800a824b04941a242a5824a0f22148c1251b69068e0d1831e84f3068c1fe40db81b60c7a12ac2a501d9047e2fc811e82770fec5a4410b84da09e2080c13b0201015e1db810a807b015c01e424d925612d210cc405043108e61e3866082f7114c0bd4219875605ea0fec0db07f907ee6df834b0471075640e824c83a3086c2c941af92262d22080c11d020106664e3859b0ccd064e5a085f10b7d035e12a874081232cf404880d705d603c20bfcb3f10ea048c1b241758a8e1dba043ca6b0cc101f64e7899d073101e603e8087066a073403c410d8a260432048c5a50121004e28b8b3e801b004c00681ef02fd04d62a183e909d103261568e8707a100ee24e810c800f001c01d892b169100ee5a08337000d00de44f82990dd5001e01b80070d9900de1b68b3e805f1bac366400789b6134c4618b49006e075c30a8b4105ba27dc003839d139e004444f801f0bae04d200fcb4712260fda003c56d039e136c26988c305ba1bc45a482051ad613642658291006e075c30a80b70192145c04a8ce501b60ff46688591005a007c0c28deb06520ffc73e8da916820d2c6df89f70076355c0038369080e02b46db8dcd1bc6) (ReplayFast.packedGroup 6 0x2d1421084bb053a0bf2043cb4914d600245878b4103ce2aa455a8ab3066e181c043813d02862cfc35d815d0bf618cc3668158810f00242a48ab51692026c5a08ab3066e29ac5548aaf1536042c31a823d0486189c43a83af09821f9c043845d0d722d14448808f09320dca085cb4100122acc19b81bf066608144e78291021629ac55786cd088612645a2410b852a00242a48ab51692026c34a8b4105223b64559833702163b14303859119ca2c540df833314d63d547828f931bd639cc1a58cd104f236fc005822b155e2a6c1138b450186089403a887510de2cfc6b581a11b52036c25083810e163724056876706123a1c0c483cf1cf60dec17484150d9e1b0437f82fb0822138c766826307c6108c31b8f5f07ea11140ef420580122ad404d8b4115660cdc5358aaf15360ae45a0800915662d2419b810b162a06fc1998a6b161e079c7c98aa9155e2ad454d85490c4e18841e884f5065a0ebc260875d168a3a1c26483a104ea230436686330dbe2cfc7b584a104090ae6232855b01e2157444b802e852b17ac23e422588be03c444b82248523273c0df833314d62c3c0f38ab51536189c22180e084eb29ac38285bc844f10845a240e197c6190c32480e107660566448875d025501ee0ac835900f62cfa053c5a510aa0bac053421d8c3a0d7c29f414d8752093c0a641f5938e06bc2f484a703e903860b0862101c1034606880b083a317fc40e85fa83332d1c4e381d0826b13b42818134815f18d45a385f1138e06bc5698199015d07fe2a38403168e17c44e381af05fe2cf42c5863506da085a0f9c2e7079906fe5a385f1052100260048b4483432cfc66882791ad6068c6d48db2823736a4147410b913627a4535802f138e2b8c44d8a6b095207fc0df843e81572d0417f8b3c80f704441f04009968200245a487bb04b101c644d8ae3138e17c4535807103fe281c25986df03ea1b344a786590b3607ca038c5a100f60f3200dcb3d062202aa004c00900e2006c5a38b4901932d0407381590a8605241fc81a105b20ccc159833b0191038634b806f05f903261f4856b00660b2a04ac54302920fe40d0833309c2030c06282cd00660caa025c55b0b69006e00d82b31691006e03882d9168e0ccc2a1833b169201c42a18009167e2d1c1998b4101ea006c56881a100961234100404b89c2163406180c50c6a0b3410180330c962cf40858358806713b4064401b8a862cfc24d833316820aec1ef80e10a16141459e803d0d9a09940aa820308da006c2c68033006a016c0cf804b023603b4000821c8037025400d42158b4212ec23f829480132d040048b49090a03d457987bb02ba086c21a412d967a12441ac400996920acc5a08b4901ea2bcc3dd89e915a22b1449481f116822cfc5a3833300e2150c16c8b4901ea1eec4f48af315a22b14494812d02aa0cec1a7800883e32cf418883588013055416c83330a860fa42b4847108f60fb409a84ed00122d5a0acc215167904b6096820080e301c45a44131967a169442a8159053a0c42053c0f10bd6085a038cb4115a227a4535848f1f262d1c1998547014e123c5a38b4100e209d40988b3e814f0ae41ac830502c60d5c0f888c71d0e0df419d869701ea1b3436f83c1168203d436684a30a8e2d1c7b5820508061264043868308ba09043a888d5119e029c173826504e22cfc3b987590712089a102cb4101ea1b342c88ce51e0a151c5a383331bd63b147398cd104f236fc102834b167e35ac005813d0a2e036c1b0822b069e1c5415683eb064e1c2c1608e7b06f609f47478411016a3d5424c80870846090426488cf04de36a41d48ed91d3a0bdc1c0871708520f3c1aa40b5827a151c19983d90616124c284850309920f443a880b504e210bc29242758e5e03d40a341318806151c1998ad113d229ac0ab869b04ca128406180c50932091408684570c6a03d4159851f028e13c42768581013e2cf4085c2f311220c4204fc3330bce059419d81d30a0101c65a383330a8e2d0456889e907ce24a4495809f0c4e3dac5a082211e0a2d1c7628e73091e37ac668827915a227a41f38929125604a41888131055a0fac2298b3d167e145c6b58d5705de1c54385837b1b7e055c1f082831cf61b04766841d0c6e0d2c005822b058209f41998a6b1f26030c2498f550932086c03886cd16822b444f483e70436166c59f83e10c0e2bcc3dd8dbf03ce29ac13a88750cee042c27a808f0956207c4ed84b90aad09d659f84a107c2181c2c88ce516822b444f483e7125624a41108f050f760d2c2a381e714d637ac7398cd1048a041418486351b52026c026808d0a2205a41f989c304ea0eac3058585089201d204fc129167e055c5a087bb14d6108411e83d101360cb404f8168893303dc3758615113e06c2249c3db020218521acc359167912462d2853f053a1794188448f96922d041008b41091b1cec39c821b13d22b442e4426387e6098a20ec62f0839104676c8406870f0d7c4c28386833b067459f4291968e06bc14841ff938e27ac4f680ed0d9a07fa0cec1a9009e067203ac06300ca01d4047827100e616b43688891082203b2195c2d906760b2c19543d393b212421b7c2b112120dba04ac095084100766aa8b3d1ce60f4c37f801d0a361cf21aacecd0dfe0f8c0edcee3083a076c1aa448b853a03b21c0ccd119ca)) (q (ReplayFast.packedGroup 6 0x29ac316855d01e2117c51d845d1426286436f84330e45005e0198009156a2a6c5a0806f001200cc00b8aaf156a2acc54d8b4100be01cc201813d167e05745a381c1111e0af407a8b4880e72d040048a9b156a2abc00b803300be100c0198063168200242a4801715662d1c0e0817d111e01cc057858a80e72cfc0ae82bd01ea2d22037cb3d10aa16943708a7301660c0202fc06700c61b9453586b901a100ce00480331682017c528835880bf2d145a48033002e00245a081bf162a032404a8b3e80672d040048aaf169200cc02f8b3d002e0bfc2018b4680bf03d40434033968200245598b49002e152402f803315362c3c201813d167e050c0f38b47033201bc2f889c70b4216c4313838f042e090442888750bbe0cd202fc03316822d2400b800915662a6c02f8627080601ba02fc017001215242ed8b410066017c5a48ab3040e100c0cc817d0b1d01be107809080bf07fc59f4033968a29ac5a08b49001203d45578033027a051459f815d00be126425f405f80122c545a081bf0666152426483a9002e09041d0842115662d242ed80f5006604f45578b3f02ba2c3c5548ab5153618cc286825d04d221d409e8b3f028629ac0df80f503ce017c00088c11122014414e82f90bf20dc409584a5055e22842518a8100f2113c112843902320cbc097808100b61914047403394d62d045a48017001203d45578a9b00660574037849901da158c00083c700e501be5a080091692005c2a4803307f2090411e826900dd01ce0e9861480df06fc199854908422abc55a8a9b00f62c540df83330a9213241d483a10a1a108453580f5161e079c5548aaf156a2acc54d808914761d4436682710dbe01bc1e086eb07221a0c0588301024601cc46782e7089e16c4072838908761e7c3cd84bd070e2d62044c15d01ea29ac0f38237150202042ae85a1004502062f585fd0766208c414809906d62d6203dc0f514d629340948891094a089404640339682002400b8549162a06fc59f86bf0b160314061824f167e0994250810d0666048422b819f0066027a039c8d511ce08da00bc009002e2ad404d4065967a1a0c53d8252802f01940048a4f168a002458a807300ca005c0048549070602ac5a34073802e0194004854916820524206863516922d1455a8ab31536152458a8b0f070603f2011c8f511e61d744488734802f2d040048ab3066e01945548aaf156a15240f38a2d14a2293c58a8b0f169201ec5a4860700122c540328a4f145a2aa45578ab515662a6c2a48b41029206840508b4506660b6419d80810b421aa40118b410012152454d8ab5155201940a481a1149e005a011c3cd138e273c368861104e2177427d85bb04b621d4157805b00e62cfc2e78247113e06440d280228103024c112407b967a00f4043822f10aa169417f80b5168e0b9c19984f30116219405389cf017e0ee40b082810bd60bd2032cb4100ca01ec5a48065167a29cc2d28b4110aa00245548ab50c0e020405980a281032d040048aaf00ca2acc19b8087167a0bfc5a384f3162a0ccc01e86cd1692181c53985a510aa2c3c0f38aa9156a15240458865014e273c05a82e7017e05841dc85eb05320a04078875d010202240ee880f078e08bc0bc812302220f9205fc62709922d1205ac0d901be0a32053c2ff168e1b3453985a510aa187447a821d014e05a44848771017e0a32045c2ff168e181c2d2885510221d7409588f50502032c4e782e70772189c3274087967a0a9c44881f080cb002458a8aa9156a2acc2a48b41010e02d4060824110ea09b41308273167e12b406a8b97028a08a41ec820b16920744074814d09e6112c28181df011601942d08b450caa0e8404e8a6b07da0d3422388f309020dfc44f815f083d022e5a48b4100122ad42a480b50182090443a8aa904da2cfc25681d101e203545598145172e08a410580cd049a29ac066808b01c103a61368b3f168e07040cc85f1138e225444785a1090a109a06ac0b5010e00242a48b15018209040748b4115661034127827304c221d45548ab515360f645a4860701420cb4199844b0ea2048c0cd83990a0603541d0809d168a1a2c1a683530879077e2108b44819b29ac1d288970a6604ac2cd80cd08250626535818881fb079c5a3836d033217c44e382e3071e149c40c834114ca131a048cb47038217c44e38895012103565a080090a922a6c5598ab515522d24050860703422c3c2ad81df1692181c0f380fd168a032c2aa84e5075e17ec06a83d083bf03c426884f50bf60f4459f8493168903562498b3e81970354065828c8143181c5a385f1138e05f424f83bb03ee0284407417d968e271c2f8862717c608f41b68664816b2d040048ab3066e2c3c0f38ab514d602d409e8143167e1aec437815d0c661b345a48159075d02d65a081bf00122acc19b8087162a2d240be88c7118229343668b450c660f0459f84a1016905f65a080090a922a6c55a8aa9034200245598aa914d6181c2a48b41037e038455a809b06660cdc5a2801701e212ec11380c3092605f403a41a1898a21d41e440e1912e0a8c09540178012152455a809b14d62c3c5a081e71536189c07083d1002e0eba0c4c4a511ea280c085c75d0601021e0048b4115522abc55a8a9b0a9206fc53583331692021c0608241041621d413684c1167e0e9438782250b42) (ReplayFast.packedGroup 6 0xb1200ccb49168203d400c8b3f02ba022200ccb4100320c945a4401996922d0407a801902ba022200ccb4115a200142b682d90a96023c4f481eb168e0df42318f550a2e3b1466882791b520ed47398deb045602b42c88ce501b61d9c22982c104fa36cc24d809f1ad60d8414783651cf60dec16180491b7e0d2c00483cf0d3a0c74766841d1ed600142b68b4115a213bc01084111e0a0c340198003003101e65d0852f09fd012616c84630a96126c5d0858104ee072c0e6852f02a2069c32981ef055601e4195833b113e012428386cb089e0eb2047cb4106b22b44002856d13d229440f58b48810333446728591054900266b58b3f0b220e02002cb49001200145a0807b962e080407a87390e7605b2039c05b02ed002e203800b089a0d1c27140439de2013417489530e96041200ccec51db22d2400c8f7f1f021464021845501f201ca002c005168101e619882d680e33a1c5a28e73039201c47778ef106ea0edc13140718e3610ac2a8819480a33dac7828671122613245a3800b07520bda002cb49056600144f4400b8d9e3b1473d837b010100160048b49000a2b441d2861902ba086a002cb3f013e01c413282450c6a2d24004805100f22d1459f800916922b44028855103d6152c3e587c70d9a044c25181630a8214e404f807104ca091410c800b04920a2c00240798aa2152c56881eb0f961f1c3668113094629ac0f38b3f013e2cf409886e70836270c1c28aef15d20ad42c04005967e099408a812107b614bc2c0811f035601e407782d105520a7c1b3800508720c8c2904051968a2cfc04f80710d7e2d2407a8051001501ce34a82e90e2e01ca028c0c3018a086425083db00de0f7430a803d03e20ef436689290816038c0284071968a00245a487bb15a22bcc55e8ed91ce637ac59f8cd104f235ac0d1809f03d615441b4859106c23394009870b1cf605d47628dbf00f601c418e407b967e027c004892b125207c410c800b1bd639cc66882791ad6068c1568405045607ec22982c104fa0da42c8836119ca004c385837b0822008459f860715e61eec7828f6b0942124c11d83d10cee1304052825110421a540ce81090e2e0134039cecd09c63b8c31b81bb039101c659f834b1bd633441e78da9068901be1ed811e80cb29ac0c486128017002c1598b4880671c0c2c2819d020a20740918875024d002e004800b0aa22d2416283f6805303140f78615000200cc16b400b801600a2019c03701d900a60048b4901ea0574044400b968a3c147aa8b490052002c0478b3f013e1afc1328245001203d431380711d8a37ac7398cd104f233942c880db055a10141158d6b06c2004c1a18453058209f44f480870a2e00b41bd8411084639ec0328f930c6a0a545688033011600bc76c807280cb27a45688b3f04ca027c35f858d049618d4032849702de059423583bd0be5019659e80910b4a1b84032400b93d200245a487bb15e62b4455e892b1252024c5a287bb15a229ac4f48b4915e6181c0338f051eaa002459f89e91bd639cc1a58cd104f236fc005822b1ad6068c15681fb08a60b043dd8b4902ea3b1413e8ad10c3224ac0438517013e07ac2a8836919ca16441b080130e16025420884231cf600843388af300de1084017862700f63b64039406780c6019c40d837908bd027e0ab813d06b100a60048029169227e42a88ad103d61eea04ccad10f7607ac5a4409584f22cfc6b581a3055a07ec2298e731cf60b0c6df837b036e3b141e580c71aad00ce56886e50d0602ec0318a6b01a21eea016c02d0e2a37ac1b281b900663552014c02915a21eec29e40338a2e046a014cb49001200cc04a845b08ce00a40ae80f5011100a659f802909c10256019846708b627e40048b4915a21864495892901262d145a4800915a218640108671167e01bc014842081270574319409195a22cf404388550512179430f8730806700245a480f500660574044cad10c3224a43194033968a37ac7398cd104f22cfc6b581a3055a1014115808904ca2d247c9800913f2079c7828ad11eaa1eec30c861b058a24ac7628b0f010e176c28b858b04820d8431a8da90c4e1c540468767084a114c73d837b05820b0c17d8411084600cc0178ed900e5023e2ed826702220d62045ca6b08ca18b42de80f10d9a1b7c22e4033806618b452685bc81132d240048ad10c3224a4495808902ba18ca044cb451e0a3d5400489f91692186c7628deb1ce60d2c66882791b7e002c1158b3f1ad6068c15681fb15a2186449580870a2e04f41b483610e2a0c9c160827d0e160dec20884231cf619c457987bb1f2601bc21086271db200bc03d807281033a3c00c407b8bd61a9c26086a502c100be53588d3005d01ce34a8b3f09422b4430c86710842030c313892b010e04f41b486070c363b145358f051eaa089474380751d1e21d438b83091d9a0ba420e8ee3085901be7828f550012186c7628deb1ce60d2c66882791b7e002c1158b3f1ad6068c15681fb15a2186449580870a2e04f41b483610e2a0c9c160827d0e160dec20884231cf62bcc3dd8ed900de17ac35384c110ea0f44390824280df002430d8ec51b7e3d5473986951d0e3a3c38b8ecd083a3b8c31b81c504c61bfc1b0834b1bd60f3c6d4871280c31b4c24140178b42156c14e82fc8013005c0048b1680bf0184034818a8067))) (q (q (ReplayFast.packedGroup 6 0x2c5688619125224ac0128851005e37ac59f8cd104f235ac0d182ad07d6114c7398ec51b5236cc385837b1cf60d2c28b8dbf10aa355c1778713079e1b04766841d080a08ac160827d08223c1431b81bb1f26060c76c826300c100de6ab8311052d00be158836f0e090096535808d00ca16842cd80f101da225c36f810b0255005e6d48b41069600142b68e730306005c2288d56804737ac59f8cd104f235ac0d182ad07d6114c7398ec5168200142b68011169200cc5a3837d0b220d8467280130e160dec73d834b0a2e36fc6d48713079e1b04766841d080a08ac160827d08223c1431b81bb001608cc7c98ed91dc63dac03840179ce61a5401f400b968200142b689e9002e2d04568800b16921864494892b0125005e59e808710aa1794187400b96822b444f48a6b03ce00142b68b49058a2c3c00582dd176e186433889291256005c313807d15a2188417e86df0046191432088f50eba0ec2011c09b15a2008c2d08136802f2d045a48ad1002e002c00286190ce215b404d82dd167e27a453580250caa09b406089cf0a5a085402f8224804b005c7828f551d8a37ac7398cd104f22cfc6b581a3055a1014115800b05b6001416a84ff07d6114c160827d168236a46d9870b06f610442118e7b00222d2456886190ce215b404d834b1b7e145c09e8f930072002421083cf043e1854360802b1d9a067c20e81a50c6e0ba439e827b007e0fca005c011168200142b68b491bd639cc6688279167e35ac0d182ad080a08ac28b813d002e3c1456889e914d63d547c98ec5168e0df467283610b221c541a18453058209f40128ba1005a36a41bb837b0822108c0058627050a14b42a68ed905d2138c31b827b0942056c77181711d9a355c243400b802e37ac6688b3f1ad6145c5a3837d06c216446728025005a04f40028ba106ee07345a48ec51ce6334413c8b3f1ad6068c15684050456145c1b087150686114c160827d06f6104473d8da9168203d46728011000a15b41628b0f1e0a2b444f48a6b1f26186404d867105d200dc368802f04e2002c112806900e6011a01bcb4115a23d5421180f50b2227a4668808b10aa355c06b8036804b3b146f58e7319a209e459f8d6b03460ab4202822b0a2e005c5a3837d06c21c541a18453058209f45a4813d16822b4438586190ce20cec01286270e9a0c541e18ed91682004456886191eaa39cc7c98e8700a100967628deb1ce6334413c8b3f1ad6068c156840504562d1c1be83610e2a0d0c22982c104fa2d04385837b08222b4400889e9000a15b45358af30c0e019c30c86711cf636fc07a82c5161e3c147c98039071a1b440178025043e09c4005822500d21004023812300b6063a005ced90c0e03d47828f551ce601d44328e8708123dac00540399eaa108c5a08ad101ea27a42ad808b056221546ab8283006f1b04766841d0c6e09ec76c8ee2803309b439f4017968200142b680331691004600880191692005a00dcb41007a2cf442a8583003500a61ed8b46802f2cf453d8b4106b221542d2800503ae076416f8ba50ada294c5208a51025a06cc4e689c30426189c30a800103e21794337810f0692139425c82e68023006400281d703b20b7c5d28049169200645a38039006e29ac4f48005174a075c0ec82df06fa05745a08607066615b40148005174a075c0ec82df06fa05745a081cf074a12541f4856d10de1c3c19980170096000400882ab0c660bf444f833706e2013c31c8961152e11042a78392809f0744143856507fd012e16f8b4101d6185423982710a4a016c298829d009500de00c83e913d201b402d8019000a075c0ec82df16822d1c5d28b490072014c07583330022227c0008a6b06fa181c2b68371006e0bf4339804f139a270c3688271031a16ec43986570d521a9c3268235021e03c450984e4809f00142b68b41168e00640e78b490666075c0ec82df167e126c535805301d6004401b889f06e201b402782ab0c0e005c57986ef077e048c40784d101ba04ac3668b4101e900a610986d10c4e09c412b81070051012e17e804b112e09ac1b8406d803200140eb81d905be2d045a38ba5039e2d2401c805301d60ccc008889f05562cfc101847108f6052424d8a6b06fa181c19d856d011e166c463862111e604ac368827103ba01b418b89e8811f00645a38b4913d200140eb81d905be2d0402980eb066600440008a6b006e03b407a406d967e2bcc0bf813f103a069c2b283ed056d014e59f82030936181c0a480c500aa054c0b9813f15e500e600c8005039e075c0ec82df169200e40368b410bb22d1c53589b9074a023c0798053017a14c4245408f83ca03ac0008011012a18ca036cb410bb200142b6860710de08fc38788c302ba0e9417382ed04a900e600c83e9168e00645a4800503ae076416f8a6b1682176401c82ed066603cc0488306807300140e78607168218943b68b3f1186075c0ec82df0292126c53589b90ada00e400281cf0c0e276459f88c3093629ac02a806d0c4a26e400281d703b20b7c0028b410ada031454b86b50a7a14cc0f9406d811e01b201cc1e501d6004401c829b113e0dc406e84d115e619dc407810502461bbc21e4095913e0c1a048c32901d5023e44b8561025501b65a080050ada18943b6860700d9012623b83d70ad5006600c8b49168200142b68033962a) (ReplayFast.packedGroup 6 0xd8c0a5835d07f612dc1448437087603c41578031000601141d1400599a209e4007859119ca00641568767080a00443a381bd1bd61b1c170800700020ce406281970c2a189c1388547167e3b645a4802509420c847b58b3d000a015c2498103069e007c17b8f5500460cfc20c84e3084618dc21486d5004200540da801b1f0e14542dc8ee30e123a1c386400d8002009c0038b4506720b1c5a08547001a0fc430a8b49044218aa006c9e90002009c0038b4506720b1c0078b410a8e1eec0d78333074e2d243038af3044207542db872909922c3c02e8271018a18540678617032e003449a893912f625dc59e833d0b5200b459f886f0b1e00a2016c10104720ef2015cb3d0a3a04e4078402989a203c437a8816804f2d1c0d780851681003642a800d00d500961378509078600ea011cb3f05d201340318105004621d4357869e80470dd407d81e3008100867c58460803f39f4161401b9f261c4200acf9303c1004e56880f5082e0fba008c0191ad60c640098b3f051e15d4092400f8002001c0078011073e2d12008c547000d003e5a3800f16820bfc59e400f968e2d145a48b4100460004007800700420f1416380c1002a0e5c59f801f03622d1c0d785f100020b1c06083c5072e2b4c33e87bb001e065c437870f03ee0e2c4bb81ed0d8a088412c801b160e2c3c0a2823d03260b8c0698011140227fc40c84e50bbe03fa011cad3035e2c5c09988470b9227d40e14015802a04f40cb83e08043151c003401b801e07e4378401180fe020a003cb41000e01ec5a4400d8f76206c0c04007800e2d12005c0c30019001e5a480070c362d02003c00716810026437867104360e6c2d9818c800f2d1c00083a7003615440038b1505c9001e5a480f515a21eec5a38001074e0b1c00d8551181e2c5430c867112520e541cd800b1bd6334413c8ce50b2200641568b4901ea0004163801b168e0e9c56886190ce2017458a839b04e200946b5836100260d0c2298b3f094215441ca80c501863b640108e870f763b141908f6b001204f428b8265005a01bc08a821102ee36a429e82e900b607f42dd8415063e1aa413e840709c6001a004cec5168e3a1c000832119a233942c880191bd609e40bd841504fa0ab40fd84531b7e006c58a83a7058e2d2456886190ce20e6c138805d0aa23b640108f050c0e0d2c3dd8af31ed62cfc6b584a1027a145c1b08011063e101c011804309c618dc0dd81c91dc63b342bc83cf1b520022005cb3d00162154373821b060603dc0f480b8804b02242d9818680472cfc250811706360c22005cb3d10aa002a00dc01b1681007659e871f0c4a27644928af310de04ec2c783d302d6025a00dcb4915e6097a00cc0db038d005e164876280232cfc6b5802c80171cac307400180022d12003cf55058a1c0c1864005967a2cfc28b8d6b0b2233946ab8deb19a236a406b4001800a2d0400085f115c615b4005845914d6001a005c61b1691001e00381f5169100060008005174a15445a089e901310006000800b1682039a005c001167e2d245a3801100160014118822d0446073c266862304fe09c443586070eaa063c0918208802300045a08b4900f5002e5a482b2800300140058b411692000400881cf074a29ac437856d000e079c07a83af028e024c587815880032d240058b47000a00040eb81d900320aca000cb49000a002c0eb8b471682001c15980f5099a27a40008b3d007a021c01481970c2a03cc109827f01da086c30e8271091100065358b3f027a00140058b4905661334579800709b2136c261860703ae2d1c5a084a10002175c0cb861500aa14c40a9821304fe0e5418a813f11e60f0c04e816702e6227c20f4001800a002c0e7856d01362d045688011167e2d2415980f5168e136c266813d1db2145c6f58cd104f236a405681fb08a639cc7628d6b034606141bd8e7b069636fc00483cf0d823b3420e83b504560b0413e84111e0a18dc0dd833b0c0e3e4c7aa8017167e12842b6809b14d604f40eb84db099a27a400384d90c4e087c30a8499020a0c24000852b05560a4c07680ef113e166c07c88f700360afc10681dc802f09fc1ca8315002e0f0c1d482f707c610c47b581da803729ac568809b04490066280837c80172d240058b4102ba03d4044400b800a00640058023168d006600c8b3f168e00145a4801b004a273c00e826d06fa195416d82d5004e07bc0a78058803b004400c8b4900363c145a08ec51bd639cc6688279167e35ac0d182ad080a08ac1f58453058209f41a58dbf1aaa2cf40058f9319ca16441fe8e870e1639ec1bd8e8f082201dc766841d0c6e06ec6d48081079e00741f982331ed601c2012c0190049006e5a083510bb227d400d4025968204b200cc00b168e001400c802387b601e200cc0050ada2d040088b4900663c141628ad1167e145c09e8deb1ce6334413c8d6b03460ab4202822b1f263b146df83eb069618642298671125224ac160827d00462edc16a8da9013636cc3858e7b06f6104400c89cf0336195410f8615001200ac1e7819f0d8206940d481ad1d9a013439e841d0c6e06ec01b859119ca35ac668818304c6120c1fa8e8706250066002856d16822d24011809b05ba2b4430c892b12520b145878b3f0016079c012801900222d040f38a6b169200142b682c5161e008c16e80330136)) (q (ReplayFast.packedGroup 3 0x72002c00100060b3c003854307d2009c1998b3f092e05041ea8155167a11e4237835b168a0ce40128b49000a08845a0400588ea0cec0628615032e047409a82d3099e090c01a819e8007001c01380010a8e2d14163833900060fc430a8b490c5608845a04003801e000c4378001004e001c5a28339058e151c19983a7000a2d241108b40800b1ca42648b4904e2189c30a860715e603dc00480a90eb5000e0008007168a2cfc5a48af30c0e151c01384a106720b1c0068ec506660e9c4f48b411b520d2c3dd8ad10442004c04d8f050e52132419d800b04e2031430a814f032e04741de83c7000a215415082f108d2) (q (ReplayFast.packedGroup 1 0xccc1d3800b08ea0e7431382710b4e153c5a4860715e62d1400b8b3d081e29b438f8009019e00aa005c0050002000c003854307d2003c5a48b45002e) (ReplayFast.packedGroup 0 0x2d0405b800f000a21bc0008003059e001c2a183e9004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808600000600000800000a000000000000080084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808600000600000800000a000000000000080084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808600000600000800000a000000000000080084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 103, 157, 159, 183, 205, 206, 229, 230, 235, 243] 0x808600000600000800000a000000000000080084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
