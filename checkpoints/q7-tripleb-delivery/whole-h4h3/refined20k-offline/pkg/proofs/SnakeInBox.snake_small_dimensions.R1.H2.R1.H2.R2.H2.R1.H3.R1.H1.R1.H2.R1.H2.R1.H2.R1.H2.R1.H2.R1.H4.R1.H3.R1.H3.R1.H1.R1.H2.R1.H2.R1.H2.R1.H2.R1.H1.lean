import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b9)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x12781e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x14224446889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35462895)) (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1322240c809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x114197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x108175) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe1642b853) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe618c29833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x106a0b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16a2cc51833)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0x120810))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1722dc53897)) (.fork (leaf 0xc21642b849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d239c53867)) (.fork (leaf 0x13623445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1d1)) (.fork (leaf 0xde1ac3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x85)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae15c29847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x104131) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842e851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x131832))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45782f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12689c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x63e)) (leaf 0x1762d459893)) (.fork (leaf 0x1aa1742a845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2ec5589b)) (.fork (leaf 0xba1542681d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x108133) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15226444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x101163) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(finish h)⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1722d4598a5)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043f879) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x10d1f7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc5388f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642a819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x79072)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x10617b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1b21642b849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19623c45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4f01e)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c31847) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x133836))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ea1b)) (.fork (leaf 0x1131a5) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xee1d439853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [94, 82, 122] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bd)) (leaf 0x16e2d459833)) (.fork (leaf 0x1aa1d42c855) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17e2f45d83b)) (.fork (leaf 0xc21742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61d439853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a473867)) (.fork (leaf 0x15224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1ae1642b853) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846e8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf616c1d81b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642a849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x108a0f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6a054)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10813f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e43a869) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762dc598a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x102a03) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1101c7)) (.fork (leaf 0x1d61b43582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c53867)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1d22a453889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c23827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae15c29817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43582d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762d459833)) (.fork (leaf 0xea15422815) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d632c5586b)) (.fork (leaf 0x13625449883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234448851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16a2cc52895)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x2022043f841) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x112a23)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842f821) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5382f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61742d84b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62dc59893)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43a86d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xf61bc3582b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1b21e42c857) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45a839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x10e1e9)) (.fork (leaf 0x14224447889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21a433849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2bb)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xea1642a815) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2f45d89b)) (.fork (leaf 0xc21742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3b47586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762cc49833)) (.fork (leaf 0xb215c29817) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc5588f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6704e)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e62d459893)) (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1c22844f891) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc39833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x107131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c841) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b452825) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842c821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61ec2d853) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4780f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c428831) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45582b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x12e25449883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0xf21642b855) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234466891)) (.fork (leaf 0xe21bc2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1a433863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x114a27)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c29817) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2022043f861) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1101f7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10aa13) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e18d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0xf61bc3584b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b857)) (.fork (leaf 0xf61cc29833) (leaf 0x130830))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf21642b819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19626c45883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b6354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023045f8bd)) (.fork (leaf 0xde19c31827) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2f45a895)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd212423809) (leaf 0x110a1f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1722dc4c839)) (.fork (leaf 0xba16c2a84d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x12223c46889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc5588b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bf)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x10f1c5)) (.fork (leaf 0xde1b435863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x17a2ec5983b)) (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc21642b855) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5388f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1141b3)) (.fork (leaf 0xee1642b817) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f87d) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x73066)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1131c7)) (.fork (leaf 0xde1ac3184b) (leaf 0x128820))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf61cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2e45b837)) (.fork (leaf 0xf21642b849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c53867)) (.fork (leaf 0x15623c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x4e01c)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc33863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2d452895)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2d45683d)) (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1aa1d42a845) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f4568a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c63867)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0xde1ac3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1a433863) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xae14c23817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x2022043e841) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1021842e859) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2fc588af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c436831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x19a324628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe15c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec39833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b819) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b635469893)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x20238440861)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xe21b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c31823) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de3ac738af)) (.fork (leaf 0x111197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x105175) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1101e9)) (.fork (leaf 0x16224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9e3f087e516e907de7eb81f71fb10d664688b1706af1d2c4314353926227da1a3cb1316e90d163b38a9a868721b460d886486831f4c60487d4867f2d6c3ca8c090f250cf64808aef14690a961528b6085430a845b0433b92e206ba19ccb63066a2f341d0433792622a4a19ac3a516c50aae1558b60866716b45b4432d86a20d2c0d54085810a1a8c5b2431983ae203c392871c862f0624274430f96d2203c184caf315bd0c1e0eb87250eda1c72182c2ab17820a92181c44d089206fa180c8b3116a2dd217fcae316d10bf65b48c1715c90bee5b0860d0482072c15042f7941a28445ba42f5940e28045ba42f38fba30143eb42f1826e04e40df42ef8baa16a2176c8ff14d228da175c5a905cb0f8c1f081aa832f2d944c4819713190b8e5ab848900fe03ea16ecb570912021407d42db87ae0f540d542d187560ec40df42c99ff24022124c2491ca90b1e1248e52857b092472842ad8492393a14fc2491c99047608e8d64853b04746b1429b823a358214bc11d1abd0a5608e8d5c840f081c6ab4293840e3552148c2071aa50a361038d508517081c6a74209841234e2143c2091a6d0a161048d34850708246994281841234c213fc25919ad09f612c8cd484f30964669427584b23342139c23f1969092e1258ca484e3092c651424d849a325a12ec24d192908ce643825d046631e2137c25d18e909b65a7831682df2d3c0b740a196a60282043cb4f010d04a624f812884d71d043ed426996c6153c198839c84c71f7c395879a84c31c443898b7484bf074434e895f0d2d04b60968b5884b739a4735824f86662d8a124ce490002392a123cb590252009c097423b80fe01ea104cd2d03ae34ba103cd4b1a9a1d32101cd3b175234f20fecd671ad206e60dc876916b504766ac81db1ab5042668081091a05002e0058d131a02340c0fe800b04a20964689811d198e335c674800b1a2a33c467d41fd99b62e8c66e411d9a06340465e8b99197d002e12f811d04b233641288ccb049e32ec1258cab040e080c104823b048e07f40059007200a30ea005c00b189107f60fe8c56848f091c630423b847631ba104c20918fd080e1018c8e840f092464e411d84b2094411f824b049a33b46778cdb19ba335c6638cc9197a32fc65b8ca5192e0474119820718ee31e46398c67023e319208ecc871902320c08e825a84bf33c467f425d84ba318c0e78c6484bb081c633425b8dda2d6212ccccd03b2333a128c23f049e32e211fc25104b208fc11982071912322c6418c7718f231cc633810f18c909661268c9884a3092c653424f849e09341248c9a849f092c654424d9922000c649424b993e07446504249840608fc64642038412080c63e420984760824636423b848e08ec62f4247848e09248029003187109260058c46848f07f462a423f840608cc63d42038412080c63542098476082462e423b847608fc8019001186d08fe0058c44847707f462942338406081c63442038412080c62d4209841208cc8008fff186908ce0058c42841307f462842078406316410382091ffa3fec6184209801630fa103c1fd1899080e10182071ffe3ff4619420780163102101cc4f03fb2d4c625400b969e30f2004c00917d6002a0fcc00917d2002a0fbc00917ce002a0f6c00917ca002a0f1c00917be002a003c009178e002a002c005170a001a0edc0051706001a0ecc0051702001a001c00516fe001a000c00116fa000a0ebc00116f6000a0e8c00116f2000a0e7c00116ee000a0e4cb5516a22dc20dfcb53169e2dba0d7cb5116aa2db20d5cb4f16a62daa0d2cb330015068e597800a83432b34005419f944a002a0ceca230015066e50e800a8333249400341979246001a0cac91f000d064e48e80068323239c001418f8eba001a0c6c75b000d062e3ac800682fb1d5c00341798eaa001a0bac751000d05c6366800682db1b2c00341678d8e001a0b2c6c5000d058e361800682c31a34001415f8d0e001a0aec685000d056e3418006828f1a0400341458cfe001a098c67d000d04ae33d8006824f197400141238ca6000a08fc6510005043e32780028217001c326800481ef001c325800481eb001c324800481e3001c323800481df001c322800481d7001c321800481cf000c320800081c3000c31f800081bb000c31e800081b7000c31d800081b3000c31c800081af000c31b800081a70024318800a81970024316800a818f0024315800a81830024314800a81770024313800a8173188400440b78bca002205ac56d001102ce2b48008816312cc00440af868e0012056c341000902ae19f800481530cf400240a786760012052c3350009027e1808000812b0bbc004408b85da0022040c1a3000901e60d0800480ef0674002407583360012039c199000901c60cb800480df058c000406d82c20002035c15f0001019e0ad800080cb02d4002406381620012030c0ad0009017e055800480bb029c002405b814a001202cc0730001015e035800080ab019c002404f80ca0012021c063000900fe02e800480530164002402780ae0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa0e15e828309c638d2141c4c71c8509d6156827509c638ca13ac4c71c8109c6138829b049a350c148427183fa35ba137c26f052e0a341418d4084df07f46b6425d84ea128c252827104ba09bc26445e98e6a2d722f3c03d16ad1796394880f0af5178e7998f310bc63cc42458f328bc728245b242eb96d2173c17545e196c206dc26745dd8b9e136a2ebca970aba2d8a24ac00109290fa655f8ac507d213ca1e9c1d707a5174e0e8807f079601ea0b4c1d7037a06140b4424584720912131c26316b50b8616c82e08b971fb41118d191a2e1c3c283814b16ad172621f8bcf0881016e031805b0879171e02e8065087916fe2218b97087916f64fa8bfb13f90a9e5b083d9176a0a9a2d9cb5d108e2fc442245ad96d216cc5e085ac87a30f445ac45b18b622da22d4c5a916d116be2d98b688b57210c5ae45a390822d722d0c00711c5105620a8b648b37000447641f983f2187a07fc0ff16ad165e0ec86d68b2b262c5b240a1813a0282185c001061516464c68b6483c7078c513458d83ae05a220bc41716c9106620c8b64883b10745b244b583c612d220dc41b16c9162e0ed875e8b13074403d40f981f22d5a081c10316ad03ee07d8b5681fb03f45ab410182022d5a2c2c1cf00550d26002834883cf079c5ad41e183c22d6a034c00300d107760ee8b5a83cb07945ad457b83ae1c7217cc00705f10e7e1cf8b628af31e645ad45758f262d6a2b9c79b16b515c63ca8b5a8adf07e459f43a7874e2d8a1cec39d16c515b65718b68801300245a3456b95ba2da22b4c83f16b9159e5728b688ac72b7c5b4455f8b562da22abc2a716c10aa61548b60860b0c145b045518e062d622a6c1d10d2d152e3838b588a8b1bf45ac45398dfe2d6229ac0090c4914be27b84fd16e50d0e43983428a572d6c3b38aab0f310a160eb88110e3a1d1213ccab1086628d2126c28504f234846918d191a2e33c45ab813f16b234046838cf5049a146666d86e319b909e613c8d010a322d5c6788cf5049a336c0618cdc83bf077c5ad452386be0d940d545218bb20624128451f93e630944fc42f39b361f9c6ce412f825e2d62135c7df04d505d617981750fc6072228ec9d113ae2dd2264c4c9190909e613c8d0a895b12b47e6451b895a3f2a28cc2791a1912962528cb08947128c6604517807201541c045159f4e3ea42ae45118ab215245b943b39d760ecc75e450f9bde21e46f8450b9e1a2714787450986fe02a41c045078fea08ac0e48005037d138e71782d91c5913866fe8def1be22f0a26fcb5701f62e7407c44db866213ca26cc38717120e0a26bc9c1137a2dd226ac6a316ae040c5c480fe835b15540d6853089a31db43ba81ae85b32d8416c88d716b1133e5b082b307b10a8e5b082b305460efe121824103550e8e35b86fc84fb1d2c3e942738ce609661d18b6284a3156c228423f839e197a104c7810ef206ba103c95f12b606ba099cb59025a2e5c09942039546119a08ec44b088e2dca084cebb077e3af2083c9f7185227ca005c203099e0474103824b1a92082413e8273001608fc12882591a52345c6958cdb19e2041c66d8d17195a037c5ab4107996a33240848cdd19b6346468b8cbd197e041c3758b588213335c6628cd519d633ec0848d0e84e709cc6728cf119f109f6678827d19f634440058d2a899f07f46b942039b0e36142678d75040635da267c24b1a8a0a4c14e828783fa35c2125c287099e09e4688824b04fa33f2267cd2704f2342c6808d031a4a34645d38d1684f3092c6788cf8849b08cc670424b846609cc673423384f2133c268824b049a132411944d1894a32ca267c4a3198513262648b59190619cc64044c99902014c64144c79c76001c71e44c59cee001473c44b39d0a24ec74344b19e7a0dec79f44af895e3e7455a8f9e895f2d6c7ce85431f3d12b67e484331f8d12a67f481f91fd509fe7f880091fe509f61398ceb04fe128c1288cc684e709f425484a504e512a62518cc4894b32b45ae8caf010a2d5a0fec1fd16c1128e65e809d197d12865b283c70622107224ccb6915e2200c571449586520d7c185447796ba1cc45ae8af1116e211223ac84516b911ce7c084fb1f0511c651c8c21147511b64c38b6488d720f45ae422d845a2dca0bac7d302ea1f5a234c093037d119e5488c111531116e2d78b6888a72d8c16881bf008a0ce2228c33109d1113e3cb8b5a886f2d8c24f804b073910d60dc8b6088672bfc5ae442f8a6614dc5b9442b818a03240d54425898613040d544238a6a14e45b9442196c60dec1d3441f96ca2404502895d08172bbc1fb440996ca2634610898e82cb2d6438081650df90fee168838087ef26245b243f59f0229b47c143f193aa276c0e443ef96c20b4c1f5c1a906090fa61988b6287cf13cc5d684ec80a7014c5b1433b92e60cea016c02d16ad0f9649681ae87430e845b143df9b4236da1eec99116c90d1e583834687b30a8c5b043d78ab60e8a1e9c7270e390f460b1816d0e0507b67d881ed1f650f3e5de82a287873c342278f0e877704cc5ac43a5879216ba04ec09d0d722d621cdcedf1de90e5e7a481e31e950e367e9838c872312dc2d4438f97b216c20fbc1f71fb90e360fb8fda86f712845b143778e062fbc3824245848a2d74439886c86e72d8c2a783a286e31cb40e4435796420d5a1b7c7e10fb5)) (q (ReplayFast.packedGroup 6 0x8ca37acaf116b91bce04186528de3020c20d46c580060c0a164c2b30d8a2d7212ec2c9007a0972377cec50ddb3a6c75746eb9b361fe46ce403f81fe03ec2e3803f037d1ba67c08a791f051b9e6cd82151b391b96786845f1e1d1b865ad8aa516b62d7423b873110ea06640ad81c88dbb13b45e684f08db33d8c7ba444f889e15e2363c27d0e961b1a36bcd9b0fea367236acdc51b991b4e39f87db031621b21f8c73f10d6062c3ed436385a60a921aecf0d07e23c3a1a1c73f0685098e15c82b316b62aac131423786c60d740d54235846a08dc0d546d196c20acc0d482a48d9f366c3f68d9c8d9b0adc1588b728d970bc407e46c98e962afc13e86c7828a1f6a345c6350c9618dc7948639058e1a2a35fc8710d7d1b163988b5a8d87021407d46c19a32345c0a58151037d11d62bd81ae82fb05f423a46bf90ee2dd235ecf051e3101f603e85888d77395c18a8e588d732d8416986ad83860a82354c147025614e20adc57102b615ca351c4d1152114ae295844f97fa113a34fcabf04f91a2e31e8f5b0d163d9c7bc8f888d17191425881f70c0e0a1c1c6829c87df2d8415983ee848b08e43458bf704891a6e43a81c88d2f0b545b946958ec21d940d746939b9a378a348c69d0a991a3e43a88688d1b2d841508bb30aad198e331823e8d171cfc439886a8cff2a8c33f46898d661532343c5470a611a163b38783099e2d6a341cb6105620b0c182468196c20ac41608556848b1cfc12241718ad205c423a467f8cd219da18ac903062a2d9233ec53b00760dfa33dc09d022215120aac8ff1465054e0aa815316e506ce0d981aa8cf3199411f41a7834e1632324cb651202192233bca3d147623f439781c8833328ec0cc8a348ceb1cbc2d1466b91ee166a10dc6ab10ea21b46038868842f085c10d83028cd329a453581c88cbf2bc42b1465d86220c2a32dc32f061501ae036806b0b51196610682110605060e0c1858c8caf12fc25e81aa8cab07745d881de8ca7083410881be8ca325044a28a34809f2d6c284838103be013c0b581be8c9f00c40e385848c9b24e44f9448b9412122c5b2464b9e323c6c1e18f011dc63bb2324cb65140a0fda323cb5702062e4c07e46178bb2061c2744601810603fa2ffcf611ee50af67ab8f35057917ee7888f228bf309d478145f59dd23c0a2f9cee91df917c67608ed68bdf096c75545ed9d2e3aaa263ce971d6112ce26384b28bd737d470545659bea3842283c4a91bbd138e6e48dde898b37246f24295852a36da0fec1fd1b2512be6bd8d92895b07f46c6429f9af63632148c2910c023c4a148c2750bfe3bfa13ac2750bf63baa13ac2750bf23b6213ac27509c63b0a13ac25b098a3ab212dc25b04ea0a4414f8e5e84b7096c74c4275895a09d42fa8e22895b12b42f98e0c895b12ac2f88df6895712a42f78de0895312a42f68dca89530a542f58db8852b0a2c14a8da2851707f41458d8e8477074400982db047507f614081fd1af900ae007800d039e012c196802a80f70744062807f046e01ea174c7ed0446141a137cb3b14fd05de174817681130ba404440a38956028a0b9c56502e508c630b823082b3185c0ac42338466341c13784af1a3d0a061198281095234220f6c1ed0959181630284ac8c1707b430546458c0a182a321cf7f1f1d19067be8f8e8c7f3dfc7c6463d9efa3e3231dcf5d1ed918e67ae8f6a8c6f3cb425146359e163c7a319cf091e3d18c67858f1c8c5f3c2478e462d9dbe3bda315ceb71d9918a675c8ecc8c4f3ae47674625855a3a8a124ce170491188e70c82488c4337b4700461f9bd6380230ecded1c05186e6df8dd48c3337046eb400b801636ba30ac00b1b5908ce30a823319c5185666f8cf684ff3f8413f429d9fbe09fa149cfe11fc90a1e7ef8fe48497092c6cb427184963652005c24b00163662126c2711afd092e30a8287053a0a4c126824b1a8d18561388d828c2709c46c0427f9fc609fa0fbcfd503ed12b67e284ac8c173f0c256451b9f82146a303cfbf0a3507b67cd81ec8c0b3e640f644c99f2e1322258cf95099112967c984a489473cec25142c79e720b1a1cbcf37072e12c47a14397872e3d3a300cefb0bff3b9c2fdced50bf33afc271cea9098b096c74a42ad9cce0ab214dce6505350a5e730829689673974148425b853e12cc2628e5b04b639b2262c4c51cf512ce2598e88849338ac124428d9c520a32141ce250505131e7108274853f17d414f84c71c3e138c71844c7898e38fa2face090be737cc2f8cddd0bdf371c2f6cdb50bd7367c14acd8b051707f46bc42819a3a09ba0fec4af03fa0a541458d3f1a360a020fec1fd1ad512be68284a999be33ca12ecc7304b90b26638825c84ff0b2413f84a91fdd09fe13f8ff685930b2425784a91fd912be13f8ff483db07b47d784af1f4907b60f68fb8899313247d684af1f4513260f68fb6894b12947d584af1f4112960f68fb48947128c2588f4689470e5c7a942c7858e12c47a242c7872e3d4215ec2bd09623d0215ec3971e990ab615682bd04b639d215ec4c51d050ab62598e9085370a6c156825b1ce50ab62628e80853712cc7474297852e0a6c12d8e708537131473f429789663a32148c291052e096c7374297898a39f2148c4b31d150926124829109c638e2148c4c71c8d0a36163828d09c638da146c4c71c89) (q (ReplayFast.packedGroup 6 0x21da43cc6570e0920364ab880c90ef1ca42bd487192aa243c428486795f615ba430c15f02621f7242fc2d90d91203657988031019216639081ae8ad304045cf80f888d72d74235856890ab2d7445b873108d61d52390c0dd01b21ffc39040d181a203540d540c381862d5a31cc6370c710ef62f883b987720ef45b943bb85161f241ef86e71b1104be5ac812f171e0eea3e3cf15072f1f1c79283968fc729cc7c1416d8fc605b20c6c18d0391214e010801f0d822d5a3cdcf5f1ec63dec321864503ee1dcc1c686070f3612c21decebb077a3af2428c8f90b350ee675e8ebb07722d8a1dec3bd16c517ee2fd82bc909f25841e48b6487cb24cc1f245b196d2157c5ed85b083cb2d6c0f38b8b03c921364348c0310cd212e3bc8abf152d212641d81af126e27ca423c1b1036a06aa3d6c7ad16ad211655f8209151d210e3988aa5146911ae609846a90833764287883f9bc637e2140cb5719e20a02256cf79095913c65788a3c814f13a405384f0907b2ae456184d69077259c4b581ae87ab0f5441cc31106961c123d0caf10f4120de5ab80bf0232191a41ac1cd001a0d6c018882a827b04ec09e852f05e113866ff84e11bb2378a419cb63069e09a2417c2a9173e0a82416cb6304b22f2c1d0437786ee2d62415c1ab08561612414c50116e5209e0688588904b2d6c15981e084530e0c5e48380844b08941148b728b13025c2c44517890a2dca284c5090a2e06fa411cf291ef20b1c410c7c51ecd207e19885be90330c4c0df48179792106240ac48d0cd220460c386dc901b2c64573480b887e2f2c21e43b796ca10745c98416815302a41db81be810b02145ab480996b614ec0ef4807891a000c0df4805946e2ffc51e47fd93b619a43fdc00308b206fa0efc03b03bd0fee1a783fa8ff3061427447f382f6163403b84ec8fdf243c2cd412d808a04b233ec4890cf919ae496866a8fcf0894114811c8e6f24c4383416182c206ba371c33b15cd030e06186e316b1177e2e885df0ad91a2636d868880c303ec03080fc85df2da411c82ee84570f1406684970e6d088e6cd8d9d044608ac0df47d9893e026c21c47d783be01cc0f047d3827604f45b9432f878e0cbc32e47d1815e06fa3e7cb5b0e622ad42b8428184660a0439c8d008dfb23dc13c45e386fa2f4c1c244ad9f1212c4303429583b6072212ec77b1b122d5c12e8cf1095a0f7c3ad82948a2b14542f18f551d963b7476286fc8d1714542f18f550d15181628a86048c6f178c31b42bd9eaa178c15e44a58a2a12921cbc5e3072d184e3bd861289671aec259425b8ef61aec3bb825b1d610a5e35d829685371aec14d46258d761892138c77b04e109363bd824c83fb1ddc3bd81fc84971dec12542758eee1aec3bd82751df917be3bb877b0d7617ba283c77b0eee141a255c77b0eee12aa3e6c7770ef612b23e4c77b0eee0a52145c77b0eee0a2a140c77b0eee0a02119c77b0eee08ca254c77b0eee12a46f2461b8016186a30cc00b0c3117e63bd86bb0eee17e2322c5150c8907b628a81ec8c17145430544c98a2a1322258c515096118ee7aa863a8c733d5431c42c78bc60b1a251c5e31e5e128a3e3cf551eb11f167aa8f5a8f87061c2c647c1865e10e23dec1bd038206aa3ddc1cb039a06aa3dcca9d15422dd23dac37b14262d8c19884388f63198425a8b728f5f2d6c15981b703bd1eb60808b8701fd1eae2ca8c1d0b211e9e1d88037070902160428b5c8f4b2d840d884ce8def2d9477283c30ded1e863348a3a8ee31dc40d7479f96c2070c3cec2cb05511e6e7c48f8b07ea3dc47ba47999f0212347c147979f023e0c5398a7505ed1e563bb877b05160bcc1ef466d891611fc4fd4661875a0ebc5b9423f8cda198411f479396c60ecc764478f87663b123c6c1f70c0e0e343b9478b90ca304c4314789900a2d723c3c8750d56219a3c2c37b07391dfe5518a988ee32bbc30ac8f91469002e3bd86150efe36243be877100151dfe138800a8efb1b9c6ba477b9a7617a469e45158a2a2d8a3bbc25d16ad1dce7f3827e8ee30934125476f8db61ac42a646d196c202fc16986d08ed702fc0da871e8ed306dc3b1c54f0a611d7e36f86710cf11d765ab80c9056600bc07d475b85e635da3acc3310eaf153c274475585720b242b44753836a1c6a016c041005a1612246ca7914ee072223ec483091a2dca0e2c1c3038a2a421f7c48b08fa16f21ebcb61017e0fba081cb6306620f5a02dc05b0b8e040a3a8c09d0d6e10f23a7cb1715cd1d1e0d782090e791d061bd8a1308851cf636f8671047d1cee19384490b7d1ce668c813f1a2d0a160d7872904122d7414281ae8e6f11f423c416191ee28d208fc161023e06ba39ac0cf019a27d2399cb590e471b6c36f81ae8a572d6c3f187670a551c860d78749060d1c7e025871a8e3b2c6459285ae8e3700bc2c24713828a057c29c4711823e043c2a2470d8aa204c42a2470b9632176c221468f8d561a3a33acb5d10e619d2383caab06890cfe5ad8ab10e620cfa382c32b06150236019858480fb023403e47038e1a1c2c5ba470196c20acc0db82a48dff1f7c39f87dc8dfb3b6c345cef31e0a1a2a1dac3b5037d1ab65b082cb0d5905b63ef81c882c705b40b185388df72d7443a86a10b551be65ae88b310e216ca37bceed1e023c522d5cb5d0b462ff42d5423399e2) (ReplayFast.packedGroup 6 0x235a15ec92712360eea148c3cd1236249c3e282bd0d761ddc3bd82911e451e6e30c879a8a2b0f3430c851484bb246c493825c8f2b249c48d87948d17186434545f1879a17c212dc92712361f1412d462d879a18b21cdc3cd073507f648d81fc84eb0f3448d89270f8a09d22f7c91b124e17ba283c91b124e141a255c91b124e12aa3e6c91b0f991f2648d89270f910a2e48d828a8467246c11943df924e0f7a254c927123612a230dc9270c35002e493800b1b7e375a2fcc3cd124e246c3e285f883ef18640fb438d8c320e324bdc3cd1db525e64938dbc92ef249c6dd4975879a3b7234dc8730d3525be019802a8f1b1864305878c92db1b4c0ec848c92d71d343ac4963807603e24a8c5e9146d253e45781e0929b0c0c5b241df915e2a940ef8b5a92971b4c27549478e52222a4a2c4e30acb1594141493f97a20df249ec37b142610ea49ac1bf05a20c341c24933954a2a5a497c49d0a6924ae33381c8925301e403b81e6920b2404482455d89ea157454c417b82f605ac2c646199f9e176c7e844e1924e36f430c42199bd2138210bc217043204720bec18f02f9249e6d887891b65249601c83b10451248e4108f788bcf179c1bf41bb94d228f20d9c1bb036524862f584b280f702641e5807a8a8f0d3c3308b730a8e0e9a220c4411736110a38ccd191a2e1c6438b8b748b3706bc41d859a923f220c547491d8502246e66d80c319b90e962ea83a49233081c2de49178f9e3aca48ac92f126a06ba489c099087124465518a3c921f0fe4221446d96ca11b46148594921717a4404490596ca28141ee42c992660b223fccabf15290f0632b83310ff105a632b81688287050c1e084b4852b11644ea829492070cc42ec87d88b93113404885c891f7026c4784773850637e470743bd879a3b1c76d8eed0c963c0443f88211ef23e2425881ed03ee1dcc1c6851b094a3e147ba8f63072e3c5478b8f0d0be611741de48f58b4e16741ec48f188722f5c21d48ef96c20b34159830505562d743c4830891d723ac2b54891898e2242141c7c5050512ce3e284b2851b1f1414646238f8a188a124c7c5049117be3e285ee8d972d5c3eb86ca91db2d9457983f691d7305c2b348e996ca06fc181831308350a5614a81be863f0c7c18546f389122d9220ec41d08320c4c37948e78b6e16e410948e58662177403884e891c70c542788b5c83f316e40fc46ad96c2183435648e191a21d2c355878a91bf062427a405f8886017c21c48dd8b9e176c2b6447b88f60f1423c48db9d6a1e4a184cb6912ba0c2246ccb5b00761eba46bceed1e0e18d431c863d0c8a07dc3b9838d0c0e12c47c48f79104221fc78c864b100f142c77c46d59bfa138428786d48f3f2d6402881328da7140c28281be8d5b2d843cf8b9f0d590fc63698bf707e10ed62828806831b056c0c6857282133aec75e81090769201e2818806919f1d5c2a788cd80e213ca465c0bf16b11c9e327888e825f19c413e40dd81b203743b087270e8a11d2047c08f025d23264988a050b79231e2a785d6918b2d8c1d38b8f04b1230e54f8ab9153522f64078813035d1f7e39588730fbe162a45dcb630ab601441ce48b9891e145a45bc7450af522c6401874e862f156c18b48af8a862a945ad48ad843a2da2455c1b5005522a61598b5b15fa21523e2ce1d057e386a125c7c504961c546c8424b849636a238acd9b1b3a2eec6c443cd9da63b441e6896116c9055657e887510e619a40aa81c88e1f1c3c38a81c8914f1adc38640af815e02b420d432186420c2a18bc5d1062d22964988abf15462a6a451c1bb0e3d22865ab84890076137a44fca37183e28ea109c213041e2dca276c013001e195c2e8818709d9227654c8c0d151d226e6bb84af16b636946d386e71b120a7a1e7cb61079e0a922c8cb651412164244ccb1d0011225e58b880315e22b9a44ac0c3067627ca434c2d9059621a2396cf151e2e142c77c85f28ce72d6c3ef872d0ae5014e339805316b1224e1e6895d16c909f6468827c843b257435142198432087418148919d8a0ecc5b1483386f620ca447cb6107b22e8415446a395de18ea310caa50d451876310861d1bde37c46f38bc31bb1223630684250b51222e5788a3490f324e454846e196ba2bc40b841a5946a069451c463b96d2158c60d85668a332d646808519046518de15f86e0894718dc31d4297894618ea141c283052d09c61388da88f8b092c6d5463b8f8a18ea156c7c51ed10a6e14d86bb055a3a92417c29b1d411f3e14d8e9e858f3cac16347338aba2d8a15fc733057e2d5a399cb5b116e2d72067cb61019e0a941698732802b005443c476581b6035c49c88448e0f2afc38342458f1209123afc53b0f9d0b263b2875e85730acc15c82c90ae51c7e05e871e8e0b2afc5b183310aba13a2327c2b305720b242b8435b86b6193a11dc00d047516ee21985ba86bf0d7c382472181ce1c821eac4bd07a90d561aa84b9065d1a264b5868890533e047c1847310511eae4178b608ea71eac5b246a781921d4a150c8010d321a9c2a641b98f1206e4150426d862a09b2444c31516a22412043c085010d12be30984ae910f0b6418246018c022d5a442c2d9059a1e2a441c939126e06ba142c28516b9220625c84bb03551c1625c870490ff3ca416341c1838221f6026858490f706bc10487450ffe)))) (q (q (ReplayFast.packedGroup 6 0x138c1628ef10bd63d7c78284b315fa18d428a84c70c7225ec1dd864b1f7a21fc2ce882108723a9c7bc810d0bda190c26a80fd090a164441483bc871716f424589cf06f90e0e22b845285772d745b08b5b0e6612f415d8783108e074411b8a8e857712f45b084bf16ba370c05c8f7116ae10ac5ad82b315fa132c7c0855b1b12143c7908d770e660c1415d8b5d1b8602e47b88f5f09963e046bb824d049613844bc8dd10c3a381c124850f1bb2379c6fe8e13051a0a6c74987cf076618a47908f910b323ef4140889b12ee37344208e0f05063a6c46d89750c5a1e34377897a8577133c15185a5070617c47de88af16b2340428c8a97138a226c14f8977071508de49c893710f502e65ad84dd09ca02e415d8b630b9e2d8411c860f092e244c5ab80cd13f61e9411b42bb81720aec5ad8b6316c2173c272849f12061cbc1f0884711de2d5a273c03b091e15041be42bb96ae2d643ea4237846e0aea05ccb610172183c5ab847916c502e605c8b6282bf0f2445084070b7d02e65ad815f16b202e427285cf093e1cbc5ab84d396c202fc01d88ab137609043d240d581aa25ba05cc0b916c50bb611281be81732d744c68fbd16c22f047038d77049a092c4bc8dc31ba237646f3850f1bfa384c146815f1a0608cc44d89771b9a21047078283105e2d6479084e10c3a092414d84e50b9e3be45ad87330ab6127c6c4872f053e2d5c05c8b5d0a1e139c26e8e0716c2370c498893b1d260aec3b58ea707663a6c4dd8eb30c563b240eb858d12ea220c2f4862d0d3a200457e82ed0f36168c25986d70d3502e63bf8b61017e0acc27285cf093e1cbc2a48bc10bee02e427384d309ba2d7401d88ab137606c42c6830502f617a41628afd0aba0bb44578a1d06fa21145048489090a1a74400840916e6168c22e89cb0d36000c4cb46d78bd61b5c4d54a1d8b1a2bf447c8851149e25423cdcf9112621454448897b06b63bbc77983971e023c1478d863510fe0a5c156879a82bf173c5ab8b5b16ba057c5b147d596b62d742e78b6302bf271427284e709a613740af8a05091600ec1be88af1096220c2ae415f8b7a220c3ff88768263057c09887d494372a8c54b45cb9aee172c5ad47f995461fe250ccafd142d0016002870e942f079c2f48a348d172d843d5830501920efa15dc1b1036a1a2c423420f841e0aea506c2ad1ef111e624b834d08f10e9611c83a491233a4c5b18ea70766262a345c2e506151456749889087173d7c5ad8b6116ae0acc7498e071aee093412589791ba2373410c8e13051a1f3c3c184e10c3a09243128ef91f222d8c75383b31d6618a428a8ec91bb225d4165862d0d1625ec10486ef11f20a0c51a8e0f0bd237e40f284c504ba0e2c1ef48ef96c202fc47749ff96c210ac26749fb96c2033426749f19d5e26e24c0c98116b127be7868f0f13db115422e8b728b970f7c15e85cb1b3527ae16282aa93d3384c14649e39f021b4c7c149e185020a7a3e0c5cf03560b943e049dd9b4a25da1bec37d06fd0e0e0648382939f22bc23346a38d462da24ddc32d13750eee7af8ef91e0a18d431c8eed0c963c0443f8f5f077620847c08f830dd21e6c28289cd8ff61f1a397c3e30e5d272e048845f0875272643f8f1510420e5c3cd42e985d23672489c3e31225271e43d89c58d3a21ca4ddc2e5002a06aa4dccec512f526de5b48af31026158a4dac03b104926ce6cd838b8b9636721bec38b06f926c61308668895b0a7c1ef438d9df20f242ce8ee31f7a3bc43228f0503ee3c64149887f04fe2084256838c87070d441c145178cc2145c396487390021dba12fc80104bd1d0e7868f0f12fa117422a822486930eac1a4472f812e10e22c5c74314d61cbc439858a935f22bc23849ad87be373a4d5c3df09c50a567868f0f0dca0a524d4c4a50a37146c1c649a79d3a3aba14ac9db05292696271892093473b144bd8eec8f1f1e3c4bd49a19b36367411181d90fd9145677c8de70daa384c14687cf1bc637e43148eb31c1e3b2414189751d3618b475785148f1b3be4779878c88d33c043e3443f888610fc1918468933b2bbc57349999c1e0a0a4cbc1bf05a20d224cac3df1b9e378a3e8c44300be1f4213ec05304fa2d624c9c32908711e3678286350c9618e443f863d10423de47c484b10f190c265b488bd06110c2e194830a9323017c168498f8dde25ea396c38717160e1235dcf8112da3e0a1adceef1e021cb435d8f1485770aec0f04049809202f41ad46198c3206aa4c6caf3116117c6018802a88f30f6c23f80cd08f117be2f783b30be1262e2f685f09313234410d456f916a15ba4c3c7ff100206ba4c2c8ff147d260e4988a9a8ce71d142bd426b96b61d9c552867282eb09ac0e4866f02e911ae2358b5c93031f4c099446b95fa1cc4235491b9b12246a377cea716c63a4c1d986ee90ef1de43a288768cb72da42e7865b12ff0efc2d4491b8f9a246a4bec6e5037e249e78684591e1d246e1ef875b05791e3e7538b631d3a3abc3c747fb9e1a3c3c37287fb06b906ee47f81ba91af23e41fb47ed8fda1fd40e447778eee2d82154cb61055e0b0415447c58bde17c23bdcf0d08aa3c3a3bbc2af05860aa21cac2c305490e0e0198585072a0e0a148c5fb05221aee1e18ee28c330b9424a46078c0e0e321e6ca1313f50ef630c83bc8503246c14043bb8c32) (q (ReplayFast.packedGroup 6 0x1052530c3ff0209297e188841483ab0d845b141d383aa074c07d4a5d826e180252dc44d08312966552803b16b5209e03f882694af2d8c2ad8051143a22ea384c545027e1c22528cb5b0a76226a526c07f083529263988af1147529160d587bd009a082a134cb63092e09a251fc325062d28de78386350c7218f432281f70c0e12c47c48f79104221fc1e18f189463005c00882e50baa10e2210cb6306f610845c88334945f2a8c2334a2d93ba0bcc1c644ad9b122d6c6ba82f30959233646684e89023174440847ef91ee1fba40ec81d0edd28ae5b48803162e0bfa2c2c2f1027a1612190c60d16c104e61868320806f2d5c01b813901f928a615d8998944f3c5c1cb44df96ae122401884de944b06fc16883251189288e398888a8f5b020c3d642ed88ba0bb232cc6590781288619d8896943f05cc0b7417d82e205f40e447d98baa1f6250ecbd1073d28465b485cf0cae16b224ac4c1092927f65ab848900c127ee3c18963957e2a5a48cc88312310fae5b082b307d524ce0d5832d102d21f644e8c1113e1205e3de887c882f2d9440b84168dab37346f486d48def2d8415986f6921f2d5c1598962886b10d449943ed87da243a33cc1af0e4619e2254cb570d9a191a02fc33100bd0aee48e86131b2227746e784a905762d72107c20f16b527c65528a90939f2d6c1088035142d1166255845893972d6468187390f9927265b4833b0ac5271e5ae869d08d5088e11182f316b500a6014882c938b14ec3b44915922a21440d7478d8f1a3e1a2c2c32509e502f605e8584934b0eac4d249b5873618ba26cc533075e13624d8c6a912d91a5e1618696934b0c8c1d3472b96ba11ac3988afd0d4211c40cc818c8b67346438b8d1686e323e4421418b96ba1cac2b9818b0b6506ee3348a3b03760dc21c3c661085e0e1a4cbc18d14750cf655887310679237e2ec833111bd029605680a493232a9451a497b8a0213ec5b940a5814a13aa472c1bf05a2011c1d447e38b9e2392389c7e31f011aa635487130af125e62198a3492ef08fc0d749758b9e1d62218c431085a0e724b7ca6514ce26c2489c5cd125d20fe6e6883f133106b629d81ac91df12bc17989dc82d3173c0b4408f96b204dc04748db808e0ec4416481b9b86373440d8b5c91a737e414648ab9d9218b2148c9210a1e2d7213ac2750521141e5ae85070a1e248244dc9b516b52236306895d16d121de05f870090e308dc547441d9ebe1a4478286330c7210722b2cdcd108100265088b1f11a6002222acdd908a909fe355886c82bf2d64680815e83ef07dc13f44598aca143a176c45905d920d64178eb2858f3c5c163458985ca162230cc4250c3119ae33581ae8fb71e2422d479d8e961b1c3ed879d0391206e26282ba8fdb1f5c0df429d91f21fba143c28705391fae2ea89128fd321044cc47d59a321c3c68b479d8fd21fac5ba455f97c2157a3cdc0d507aa0efa28dc233053d1296764869086fb0df4776445f96c206a43ce41539a32054c68b445596ba370c28789a485db117c22a82ec83db3d947ba8f8b096207b40fb827f0a3612947c3878d9ebe17fa3a3cf071e31089e6cd82271b390ba61748d9a8def211c18246ef9f020ed47c146d796322b9a312c3d505c606aa28ccd9b0fda367220eceed0a310f065b28489083905a6009800f0781039e120801302d10376073881b01b9188e008800f10690a6e311829a8493092414d4293849218920fbc1f705250a1e0fb82868c5b25d431646b392ea3bca348c9751de109c613889788497092c4bc428d9c2a0a3233acda712ed151e2a38b628c5322345b445f191061d1a00ac0110029087610e8b688bd7257c4e245cb8ffe21da2dfc0bd0be105be2f4816e86b70d6c37b40d5836a0352002cd191a2e0014360455d8d6a1a4228ccf191e02272228bc5e903c9145655189011469139e5028a1313f1139610483050d6a22121efc3df0989138650484890811137642382a289a7281449889fc8967284c39189f888f324dc438445786960c2a1dec6b306ed0eee59086b711a21d2c3c5405b807a016a1c6c89b12ed0e2e763897a8707183c23c437d9d3627c215dc50f1bf102e605c88ac85070cc44c840d3830206fa05cc0b916c62d84307847916ad02e605c873301a502e65ad8b5700762d8415980b904722d8c15d8b6316ae2d6c01d8b5d0e660e0c245837d115e0a0c54c438396ba16f449c8937138d0aee5ac82cd017e240c15588ab03620b92141c939126e271a05cc73301a602e20afc3df0b963672069c9310efd02e65b185cf16c22d745ad8331017206c40da89bb03a22d5c01d8237071604345ac40b996ba2d6c5ab803b0172034c11b815f07162d620afc3310b9e134c086c49f0e5d034e0e884d3138a2d6205ccb5b16ae00ec2738b6105660aec6bb824d049613844bc8dc31ba21874703824916ba143c6ec8de71bfa384c146829b1d261f3c1d986290ab615641988f2101723dc42e78ef91f2204345b08bc116b6139c15983b30ab215241988f2101723dc42e78b5d1df23e4449d8ea71d663b244ba862d1ebe2bf411b81d10d3a2004439867516b2127c06a80bf13760c140bd82c50ff6145c31780d30c7220a431e838d0886017c1c1410d8502226c4bb8dcd1082383c1418e9b11b625d4316838b16b2340c24f80bf0e72057c12e83051dc6) (ReplayFast.packedGroup 6 0x1ad45ac849f11e10f6e5ab803b091227f4284410196ca0f745048100871f25841ed85bc803b008c00e8aca862f08e422f42c185820b3c5b941698ab605a216dc23708cd0a8606d8b5911a217c4509871082bf2424479859a82a7379c6fe414d96d2173c1e485ac81f324c45174035806a0cc45b140b396d20f24508403596c6381c059899916d22d8416d824116ae033406180c50192195c5cf80bf0b9e0e3c14c8e0716d22d5c67886571a02370c5578dd116ba143c07c89e9105e002c30e829b16c218347c881d71ee23ef47af8ea71d66189c3c9862d029a0f2401a414d96b2234479086b714260e8c3868671109220ec2f582a10a3e3b943cc898f146d03e648e86130daa37f45168de71b222b446ec8a3f1b1100d65b48b610c1a195c7538f9116ba143c557800b1b86374430e81d716b23c8448e8fbd1c0e3be41e18acf13d20a6c4178eb30c4e1e4c31680351262220c4c785eb1dca107201acb690cae2d843068b5710722da4557800b1b86374430e8cf1123a195c5ae850f159e381c4f4829b105e2d8430682410fe616b47538eb30c4e1e4c31683c31df216dc7c886030bee2d644688b570ece00d45b486570b5a18343a88acd08ce0fe412e403582a60dec3a083ed16b62d5c2238403060600d411280f903ce0534033831682a735dc6e18d011e4224747de8b69020e151477287a30f7e10746ce8d890f1e0a7c490815f09561154360815309ee13b241cca8f0e0a019c0ef8466862f1444274425d954624fa059cb6105b62d8c6e18b5d16d20904678891d0c262d5c05f8d0116b20314064865710722da4120891d0c262d5c05f8d01018a032432b85d1122213b40c38317053217dc30184e91b121fcc0598d91145a206c12e86c109fa054a41cc8411b9a0e344778a2d1aea36440fe81b11b12346468b885302f606142ad8151000a13bc36987df8e7e1f7a16dcb6116ae2da406280c90cae0b6c215883916c52b4648e86131b2207f46c486c10ab62332567c6130daa37f45168de71b2237642908d88959b2da42e78a1107fa1d42488cb69047224421d1cb5911a20e8a19acb63066a0e7c3998ac48fef366c6ce87f10fee2dd24d7c491088e11024a6c93913910a565ad86e5124e0a54329803903ca07842f489ae917724ec45d4493812625320a1c49302851dfe498877e95970c0c189834895932a8c4c14ac7862a2012562c93b069e2a3a1c8c39116d12b065b485a90b9d2aee5b485cf071d29665b482ef17b60e3a32ec3290cb924fe52c88af127d2ade0238211041528f601c821103c120164a88805147a22bc32a4815902a254255ac8af0a762a5a559c1c90d361abc437493f927e2aca488cb690ba20e3a29ac5610a690eae1d58910956722bc52c837e952b2ae454e8a9694e72d8c75381090c55296e51e8c01147127de16883130e5913fe54a8b68863f2d8c1a6831e88430ca4210413d827a13e427f87d2924b14ec1a7892492572d940418a5a8d2b06fc32980351049196632c81e08ce71a54339446f88de122c2de491186260e121f2c72307ca27da462c6d3122121ae2a784b70bb9218e1e4830308890086010802316c60d3c16883250a9e23121c8c5cf0721059e435816710c521964368a7310c91b265ad892b0891165e350859681c70b6416986c881bf038c06f8414955f092c48e8612955b03240188816954f0efc2da4a6392e225cc19d84d110f10c263018912819724dc49c8308818f032c06385111225265e3b38abf152d159611c8b5d1b861592227cb5b0352226a224cb5b0ece05b42274327864e112421e46c796b61cc45528a8d09a2265a269c95309a50fc616c82a486af0d5c3578b210e960fc4363890d839219a44868a62928b376428789448e77173c1e4873a953f0f242b14a9595e2228a549cb69077e157a511cab1144522ee5b1849f066222ea546c731154a0662080c595010a03ea07fcb5701fe040401e864e85732a9415c4a8996c2211c2674a378d223bb451b499d872e0f0c78a47118d6e1c420edc01f0036076c5ac870f02ad255e58c89568abf2da42af845a92af255c4ce4a298662127c22249fb8ece258a3d6c0e501d210523cacb5705e21eb40df443f8baa10fa352c6990d4a1532134c3310c2d07560ea8268895b247425642bd8f2a0af45ad443b866210ea4a6c01f0032224c4ae894d101516462c8831506fd1f265ad80330fad03de07b80f50e721f545ac45e7869e179a138c2711b36092c1268d771aea2ee46ce4387869e0e1a33cc3e50cf1116622c8b5c8e571cac5ad42bb8f920aea40bc011102d26963e48a288317062c5ad46d792d21b5a4acc1b713f5237e2ad88de920b26945b144d9869e13620d6c34f0359236e46d8b628abb25642ae47c3920a2d9211ec4bf047a1f0a1c7cb69071e16a2451cb690ada30bc2b1407d87c6090c062807c903b25cc40e449587c21252073c3651145003e00780e691df23bc1c642a996c208e41544a83803a00641114a818046007c111443b8bb210ea53fc03d01f529f618a80b88cab19545ad440b862a0c442058b6494bf297c5b24a738f12176c56c85a885072d8c1418331074d246e3998a96895b246c256431f85a20c7a1fdc70d03910c7e5b1833517220e9a186c30d063d06ce5ad853b007612241fd834f0fae19f418881b294e3056c0be4a6f862a))) (q (ReplayFast.packedGroup 6 0x23e43914691941211fc2de46739496252a257c4af13ba19d438a829e8cbb2d743b9850e8c87062c0b881c90cd2261231bc9dd0efa08ca31ac9ab0efa138a316c48913ed0cae25c832b0ead01ce5288073101104362e783310219147628e816c8c4f2da430689108c3f199419f461b853e26aa094c051025108ce11989dd0cea1c5428d461382a6364433a89091aee146a093c61b024d1316262824b0c3a04dc30f45ed9d961a422dacecb0d65167e765862c8ae320bc3134569905e3ad22b1c7cf0c4d09c61388dd08abb09c46e9400b84e2002a125c24b1ba51316125800a857b0af426244e3857a138a29ac2bd1b9d12be48e84ae88b324743094233846612ba13ac8bd04e9057e0af81ae86c306a434a40c7930e09d205dc0bb018d0aee15d845881e31d84078422b86c208aa296c95d131912ae36d88fc862f0c5c5b0449392d2124a243ca5d16ad107e1a88aac87970f2c413438d90ee2d82199c56916ad0cbe4758b6886470ccc5b441f9890e07e200ec32300390a764aa829c853720042ae4281925a259c3f7404994060d4a019cb610092340411980330c26092c2558dc31ba204dc14d89e91c0d00ce5b180491a0208cc309824b00660e346e9859f1c0e09244f48dc30da900ce140803305263a4c49880491a0208cc2f687370e0e0d3c29a873301920314440832f04d210aa140c03305263a4c49880491a0208cc5ac8b6512ba28142de8735050211fc5b28a051262257439a803b05661b0c20f428196b617b429a403385263a4c07c804916b20a4c7498bb70ac625c44b98b630ae2075c1498e9300922d642da8b650ac601ec44985250a5a340411986130496197421582810066381c6c48d91145a167c6e9824913d2370c36a4571867617c4164894912862d6c15985708ac718344018af10ac516d6308888d1191049e30e81268ae320242f4888a8a6b0a0423bc2b3127d0a067038613049635d4477859f1ba609244f48dc30da901262da8049046a11dc3688d75050223ba23bc9090b6a01244c98e0705263a4c2f680bf049a35d415981b70ae20f3c12489e90a6a04da11ac9931c0e167c6e9824913d2370c36a404985263a4c2da85ed15e218d44b889731006381c31b82931d2616d42f68af10c1a2edc31a88030ada25745b280bf059a370c024885708ee0d5411a82aa8c6f09d41648d030466184c1258571049227a409b8dc31ba118d6306863a8c3f27a412440499c0e01246c4891d04e2184c2b88dd11212049e09382488bdb1d9c5558931152116d62da891d071916d67038d77049a092c2cf8dd3049227a46e186d482a708cc30941379bb2143c0a94105826e020c082459f8016374c30e4293923a184c125800b1c0e0a4c30e8dc31ba10f1e1e3865c8ae3002c30e85359b863742255cdd90016187c30e850f1b8a3742253c8831535088600189e2843f1d0c10f822113dd0a46255829085bf0b7c2538534882b2d942448af1082a0c5442143bd9546222a0c7c8b30b41052e0a581370779023e5ac80bf059a023a0bcc179031e21b222acb5b062614ec3f64451807a00ec2b8440b95fa18521fcc5cf08a10e5e4bf8b6887172d74350846a86b7366c6ce8a830fea1aea190c84f11262da213ac1af0e4a19ca12fc321096e16d20f6c38b1d4e17b2008cb610b3e169c2c985a50b0e00440f68aa7039e28c20f6c01116ba169c49d8015062a220c3a285e5150a251a008c97316ba161c2d38b570486090400881ab03da21cc5ac85930f1224ec1ea801516ca102c4ef895704be02740fec49f0f7d07b6042869d0de6297a008cb5d04722d5c3c480c90022207435885eb11a202145b283430062122457882dd0eba2d6c3b38636802325cc00887890b4a161c2d3859f0e3a1bd4573401184723764678891d0c26092c0058b5d0a1e187c6e18dd11bce37f46818b5716b21ce40fe8a2d051a0a6c49d876b1aea0af41fc882f0c4e2d6c179801113a625cc1218f210f123be451b81cd0f7a381c7c88d8908aa24c43c78e9311223a9c3c986b307660d6c3168f0504ea0e5c31a864b1eca21fc14b82ad1ef6190c0f68f7115e21d3a51bc5bf16ad28c649b828493a72d841c18b5687472d6450983a2806706ac019893293332bc42af49938496247430943bd877a2d624c1c74d0e9625d625b89748eb322043ac422b8c2208aa210c42116c525f615f855681e31d1418c40eb81e203ac07781a3148206841da8a7a928b3c344e98f0e8f273a9c3c948179d4e2d8c1d9862a8f2720bc7598792805f10ac0d58523005e205a39ec78112721cf249fc1b7079d244e1df860d0bc124266c482f308bd049e36a89e88247048c09385788667116c5f1833291fb25cc35247fd88662bc42d844ad895a138a14acf0d1e1e1b944be87fd00060a52479c5611225210651e8b5a8ef3005c0088b69097a0baa289c93b115e144c23342b58ef2260a0fcc2b50bee15040fc4839879206ac1df88268c4f189c7538eb29037370c36a47bf83560b944c947a3893e026c1948a30853f247414f4483923a0e3427b446396ca020c231848308351c4650786be8d6b2c34437459b829a2d9209ac137012204d22b2c8fd14d2296a27bcb611c0e15944cc445f9b22277220ec3130ca50a364f4828d0aca38121fccb5d1b86206c4cc8945047238121f6cb65023a0eda1eec09d0d62) (q (ReplayFast.packedGroup 6 0x47423e841a838f2d942e7830b16c605a4128874d1006071c5b0830707dd071e1858b630a42200c2e782510e9a156c2ee8b610b362d941e4828500a2139c0e1860d04be2a943d585b905b20b54161827f0e6228d40e38a4889cf2a9423341c7862a071a1f7c88303a21712185cb630ab617742e7816916c20a145b283c90b52183455285f70c06166c398884314760c541f7893b06161c1c46d848d80fa1b4a1f7c4fb02d22a945b2805116c2071454883ef09a2074442b43ef862a2d941e48b610002064421583ef0d061c1c08e8a4c88c30ed404288750b550f464a984e6850b1d9c5b083d115fa1cc402885eb154a090c23086570c2a073c14244618f120f4457e86fb00a217ac3218aa50e622d8c2ad85dd116e123430a84608d731ccc54b464d885618b21e8cb650792190c5528b610472090c1208bc10f1201441e884b70b0212f454b842b0f7a1ccc3418b6306621934345888705aa08043e584ef04fe140427d83b508fa24aa326cb610f6e0ae2321c6430e622a942384171857e0acc0b8464396c2090c12083d1097a1c1c5b144af849a054c6ba83d71a010fee3be84ae87a32d845b28243048217145b1417987a205e41fd4593857e0acc53845518d5615421e8c87507a1162618a83888b0b3e442584461910602d21c5c7210653220c26880b4861b130401742fb81861c8c44387490f150b7e2448588838f071c1da42b7918223545ba41bd8dbe19320dcc74d09dd04a62648128829f3d7c36c41358b8616bc05b83e68253182c48e40bd93c6053c41440b58e4625da028cb5916c202fc16980bd00a20f5c5ad80b50c1a04a418282bf0e622bf4552838b138e102c3634129957e10d205acb6116c62d6405f82d30252025c05e805107ae2d6c09a870700021cc457e8aa5157e28d418a8495086a2a5c18281b9057e02d209acb61037a09043d54133940e22d443340b596b6271c26880b4817b2d8c5b0841f0ab62d6416980bf093e04d4094833102d2025c17287070cae0cb418688e4816b2d6c3988afd154a190a028cb5907ae2d8416980bf08c2070c30683050d720afc3c480b500a22d6c3988af1112e1b844b989710d8d01465b084610c1a2d6405f86b9016a16941698b630b260b7c02881c3060a0adc2c28132816b11845b08b59017e2d9416982fb0c1a1ae412181c3060a2d8c2918b5900a2155415b860d03860b4c05f879f11e6127c07980bd10561094194853101ae0ea405a898088cb220c310446196b20f5c5ad88bb10f90d261a4846108ca2dca33ac6390ce91df63be845e925b19cc0fb491d8ce60a1a3a1cf010e86268a47ecf8911fa0a1a488cf8903ee23f625886728ceb1af433a48779ec61b7233ac63d10fe191449181f71f1212c4303463f9b2219d22ffc5ff1f0d0ab6156863e90430ab47bd481d904218fa36ec8211ef51b5e7838f1a8c673c14319461d9e0a3c6a005c00b0c3919167dd86448c0f3eec30346d19f7a1912305cfbd0c1519ce7de8606833727cc0cd89f48a9b02142a645c5865a21da2c4c47110390d862ed867280d701ac5b4400d801a1622150c36116b5036640186d681af0f242e240c181ae036415040bb818202ea316c3650da10af629a82bc8957204c25543c786960f1a20fc00d083d15d62ba8b628a6b12bc29a4585827a156c2c2817f0db9118e1cd8630838f118c4bd418b91fe29dc519417182b605c40c581c8815f01fc05740bd80a2071c1b280bc8047008c316481d903a28ea43bc3c70e0d18062e386008a8b1d043a885448c87056c3214135893e014409a42618e261d14130887691f711cc4f785fa91df3e047c186e90a0a001241fcdc3107d22366788506825304a45ac45b59df216d238ec37b092e041a325c17f011b24a4277404d807622340268351011911ee24b834d08f516d63258f050e3a16d2472c7e311c923ae389874516e905ee25f817a91930acc0ef48b381261134405421185a208440df4899958e097228bcb5b076a194c28b8a3a911b05a4312432186422a7a40dcde30a6a213c4d64659929e285a2d1cb6516b600ec32c4049941e01221e8c3d10b450a36125881b051921de7c08f830e261e6453a870290cb0f24181880a84ff21d413f485787aa1c1a3c2cb6306f628743c2484f95020012417c31507d919de24686768e4b1aac432417d913e06640be45518e061542375cb5b1aea1bac392406b80d6003a0f6c1ed1dd918de6c88636904f26e42da481d94b610cc53746d795e21b5a2bac8350f9d0f7e74d85ec828b26b41ef412b828a04ac2ba45ed8ad217b2404cdc313551fd65b485cf096e16ba3f7cb630662127c52b47ed92ba2b9a3e7c3b3094914ae333852a8423084402380688b8b17142db85ac8f272d64169879e8b3710cc57e8af10b351e3e1228ab28ed7090c3dd476185861eaa263ce9d098d1d767768eef13163b945028e9289df13ac5f084ee8adf2ac457c8a0b0add1d5e55e889886c72d8405f836289c7138c4d5885305d11d3e21989988cbf197c5b447459f0229d47c1405f8b9e017a3a1c3b316c504260848b628e6f12bc4848d768e6b0cc42ec849f11f51c9628d89aa8c27362430945ed8bda1c767538eae8e2b0cb432b82688e0f107c0d5424796b2026c12346f5857e0f62379c14909691b460e6802c8d67127c22943ad96c60eb424883a68d2b) (ReplayFast.packedGroup 6 0x2a8c035820116c2173c5b283c916b60acc0d4817f09ea29b449488e309f203a407287ad083616e42c387770239080600a8b5b16c20acc18b880302aa01441008b6516c200545ad82b3062e200c0aa83c900a20c0c3a8835880d72d8c5b0801516b62d941e485cf00d606ea100c003131219fa0e3cf0107763be20e1cb630662156c5b28b610b9e05541e4801516b606a41eb80510d060fac16c82cb05aa071c30685f70b361dfc5298a550f16027435587510f6a19fc0e186c4838f2d8400a8b5b16c60acc1538b65048206ea0e1c003003e05fc27a8a6d118a13e444f88f7023a1ca43a887230e1905565b28b61002a2d6c15981a902aa24ec4988b630076122420f83d502d2156c198864b075606ac46d807d037d055600a8b5b16c205540d482b3038615f43068b650792168c457846683872d845b28b6302d2070c0628856838705540e1857f16c6173c1288b61178200545ad82b303520aac0f4859b089e22bc0bc41c3802a2d8c5b0815517822d9401a85cf16c209445ad82b303520804155415596c200545ad81a902aa071c0e1421788560a8a0e3c5a5097e12f44ff41c396ca00545ad8b6302d206ee5b081a90b8a0f1c20f80c5054505e65ad8b6507922d840d482b30b4614fc01d81f90d060fac16a83ed023a0c541e08a1682ab00545ad8b6116ca173c1e4806b0352055425e89ff0486215c5b1417196ca0f245ad82b3035207e42d183790a7e0fb20aacb65002a2d6c2e78b6304a200d410083ea807b2d94244811d00fe106c20c831512f1005600a8721007a01445b0873115fa2a9430a84711086299453383150bd605c4391838b09a221640dd8155039e1aac35088a902f2070c099860d06c61c0c2cb8b6313a215541a78495056e0efc0e382170d561c0c2a8854b141e043c180875e842f130c29841798bd61c84232412b9426229a076c4910de5021646085a0807b00f45b082390d5a02a400a403d810a2d941e4801516c21c8401e8583082a01fc5b1841f084a2a945318896807b00545b08aa5007a18344cb403d807a2d8c5b08b65002a02141e4812b086616042bb85b70b72210c0e083150152070c3b080ec82572d845b1841f16ca02141e480150152130426183bf02f2116a054caa513f500f6552873100a200545b08b6302e21c84042856f007a10cc2c0857d0dfa09e451d87230152070c26084c308562d8420f894316c21eac16982d9154a1cc400a8051054e0a8c37a864f10aa134434c86b10cd225bc095854a8153005449880a8838315841f7403d92620054042803d098202a201ec03d16c602145b283c916c2070426181790645070649880a9002905e65b2848908561c1c2e9807f084e106201ecb61126200540428243007a032421280a8807b24c40428015007a1304054403d96c22d8c12082430f1224c400a8aa5010a159402883bf0152149c01781c1007a234410d844881531d9c3fc4085954a00545b0808504721ab44cb4085802a01443908085162e200c3988aa51492288436f89390eea08fc54d80a90f41021600a8b61010a18345528996810b2d945b08b6301ae0f2400a8051154a085c2d885a90ffa16e42ed85cd10860c540428abf0029021604287ab058605e40768767152d03b63308b65091213641c385e30616047424880ed096905e655287311476299454681710e4215bc37e8723050a0b4c16c86b1100205e43888868850b0b240d7421796ca2d845b18241048617120eac6990b5505c646a8a150ead02a65218786810b070c21a401596c605a4042801515e60a140288b61100617ac05484bd0b322a34421842b0e622a9447c82a709a205c2054c1d5002a01440428b610bd618345b185cf04a21d344018af3060e220c05441d596c6173c128874d010a01442f5801510062bcc1428b61060e220c10b81c30f5607fc0ea883310861a540834217810a01442f58b630b9e09443a6801510060c1c4418af30153210c47c8620802b2d8400a83e307c22d8c0b48706802b021402885eb050a173c5b0873115fa2a9416f860d042e1854238884309a2188423283150bae24ec0eb87ff16c6236c2bd80150e9a02a438342df954a2bf43988b610ef201ac1c8842b0c2a11c45468465054e13443ff8592842f0cc45b141c796c210ac4ff81038dea1caa054c48d09dd02161428b6116ca0f240e384bf097a10ac05485990b060a9c5788855010a1052054cb610b9e0a145b283c903f62d8c2ad81c7096e2a9439884bf097a10ac08184cd09ce071c5b085cf050a2d941e481fb16c60cc42ad8aa50e6212fc25e842b08661d3c30180a9038e12dc5b084bf097a1cc45b185cf050a2d941e481fb099a1d3c301855b154a0edc10b844b088e156c5b083c909f2141434b8a4500fe0b7a1dbc3030ece2a4449d88da81530edc18a8a390a02141427d80a916ca1ef403f841681531a0c4bd847d092224ac36980a9008e0e7a273ca3b1086140427d831509ce2a9422386970612085c522876703a208dc54844e7876e15f415383ef0562139c42a41fb8bee16e422d410396c6156c19884ef0402071c25b810310021ffc441887c82072d840e384bf097a10ac25b8aa516c6156c19884ef02060c143a683070ece10ac548864f110600f40e88932820705fc0e287bd03f624ec03e82d10205139e042830a87df0b54497430b96ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8c06c806b018a030c19680a680d701345b08015001e00f44ae805108de2d8c29080d91006156c1fc874d066217745ad803b15e616742e782b303520fac030888700ea01ac13f84fd0a86145a026c5cf16c2003c30785f7007a00540288b6302d2156c1fc85dd0fc6107c17285ad016e02c4614804d018a030c19689f30e3a284c141404d802a2d6c01d816916c20acc0d483eb009a07a42dd81e7143e1702058cb61083e0b94198855b0b9e183c2de895300ea0314061832d014f1c74141407596b600ec5b085f70c060acc0d4868307d607a40f0853f0d2e22e424880fd0162110a035cb5b00760acc0d4889b0fae0a840f981e9014d003e00a8b5b16c200f40d48051001e17ac49b893911062d8c4c381d7083e0b9404f8457062a2bf43948a35150a22da007c01516b62d84159803d03520144035803b001e257429686910b9e2d8c1c1841f02d20cc42ad8251101a233406f82e50ab6173c12183bf065a0a0c46d871d00ea24d206fc7ab054e07fc061878513e5027e10b8b6080eb030c030400f802a2d6c5b082b300d606a401d803d15fa2d8c20f8075013e1eac06f8bdb05ca0394198855b030a003c3c284f50bd207c4536894f147503965b0801500d62d6c5b18075013e107c06f82e517b600f44b082b3054e030c57e803b0cda0cc42ad8185001e13d42f48a6d113228ea06fc09f0b52173a04fc3b31c0e12bc00a8d7716b60f5c680823316c20acc18b84c5049604dc4f48e930ac63a9c48b88ab07ea0e0c79081ad1f22107c01e8afd1ebe00ec0d480510482120c1df82e503763a6c4c784571dc617b47768315038e196436b820d10fe0a5431887c70c720ab47b186d1104223f203acb6116c600545ad841f056606a40b485cf0662156c17281bb038216bc1cb8251026a23341a5845700ea2d6c2a0836d0b7617040b9816f03ca07ac1098491075101d60f7889a80d72d8c01e8a0500a20e3c5b0841f007a00545ad82b3035200ec03a8afd12022a8c51a8a190bd219541bc84570d1610ac1df806a80eb2d8420f801516b600ec01e82b303520a8c22b831506f22bf455186550bd228d2035c1e90b1900f65b0801516b60acc0d48b65079201ac49d80e901ca180c2fb857d12622d8c01d84890b460eac49585430a7e194c0f385e900da00f4144842b013e037c1f68075042100f65b2848907922d84341811d007a128449940e581d22d941e48b6100d6055400a8b5b056606a449c80e516c600442c7858303f21ddc0e085a31442150c29f882f128d03960748b61002a2d6c0d48b6301da130426180e513fd03b600a8b5b16ca01ac5b089311ebe2d8c1c18f211dca381c2578d7707ae340411982b3062e1314125813713d2205c1cd83c307663a4c7538917094a18c431c815507ea01447c88dc302e103a65b283c916c201ac49d801516b60acc0d480e912622d8c01d8489078e0eac0768af10afe168c49585430ca605e40f38a17085605ac18a80df042103b67728b6507922d84035893b01d218344988b6307663a4c1498ea70c560e6c0aa801516b60fd41e38f5f0912183c7908f910c062f041e184af1aee0f5c6808233049606a40288e0701ae070c21582010866370c36a89e9122e1294318863902e2060c2f4816b01da28d418a872d0f4e0b4418186f084032d941e485ad0b9d070e5b0860d002a2d6c035893116c60ecc7538e930c1e3c847c88ee5095e35dc1eb8d010466092c70383eb059604dc4f48917094a0802074cb6516c201ac0aa801516b606a449c8b63083e0f1c0dd82a303ae28840e1406b96ca0f245b0801516b60acc0d481f9007601ac57880e916c22d945ad83c9056606a4306857f0b4622bc23340e9841e16942c187ab0eee168c16a853f023a0fb41e080e8841f00545ad820f035a2d8a107c06b15e20554458897112e62112074c3150cb101ae0358b6516c200545ad83c903520acc074860d0afa168c457846681d301ac0748b6507922d8400a8b5b03520acc244803b03f21a0c1f584cf05aa090412185810b4614fc08e84a112662d8a100cb61002a3d7c7728e93052618ac1cd8b65078618c431c8b5b02aa0fd41eb8d011aee014470383eb0596370c0b840e996c20314064865680d72d845b280d7002a2d6c1e481a901d203140e1860d1782180c03585d50b5a2d8c2e2818302d603b4233406b96c201ac07481c30c1a3e440668f2116ca00545ad815507ea3d7c749829307863b942578d7707ae3404119824b00a2381c09b89e90ac60e6c6e18dcd0fd20f7c318863916c60ecc753817081db2d942448b5b007607e41e482b3035222bc12e88411136083c1fe840d11ce198407688e883872d845b283c901922d8c1e383970b9d03a60aa8b61002a01ac5b280d707ea3d7c749829316b607e40d483c31dca12bc6bb83d71a0208cc12580511c0e1a0c1f582cb05aa04dc1dc89e90ac60e6c074860d0c1e3e447908dc31b9a1fa41ef86310c723a9c0b8c2331b9a1fa474d8eaf13723bb43a381c710fe1f1c40e8f630da2208448840e9802a2d6c5b08b6505660a9c12081bb16c501ae5b0806b0c1a03e2035c06b16c203a406480c50cad01d603a82f881d300545ad8b61056601ac0d4868307d60a9c16a858102e103961218241061901ae5b0806b0c1a03e2035cb6102aa173c5b1855b066200540e1859b0382) (q (ReplayFast.packedGroup 6 0x5a629a8de282ab17641b28523030e1d620a1cb6910062bc42e589c8826b2da417f83210e1504be5b48af11455025e2e78097145104b632b8aba82131abc43a884c81db16dc2e1825e81d3370c36a40e596b220a44f182c5028204b206fc5f51339033e1e187468163214c15e40af944a2d8a053c0530fb9027e02181dc80fb07640b64075841204ba036cd8916b635d4179861a80ab07443dd40519f0a3c3478786e513b61bba024c11d0902050a01fcaa5068900f65528767152d00be40e864107ea3dc2011c4590e6d003e00788ad001e00f45b1802316d2176440184930cbd008e5b0803d16ca01ec5b1803f0566003c5b48023005e01240d9803b091214ec1a7804d06fd012655f8b6915e22a8c45282b50f020cec4e48813117a19ac47b8b6909e22bc45238566805f008c5b0803d16ca01ec5b1800f16d22bc420f8489005e24e449b88bd129a075c0d5831104ba212a017cb63001e2d942448b61004600fc0178b6900ea227404f8aa5149225c452082fc805f119c457825d083a113a011cb61007a2d9403d8b63007e14840c485d900460cac017402396c200fc0d48b63007a0624165855b156e176419884eb0da62d940078b6915e20acc0118931145d008e01d8489100a0c5412e8a3b149217a44948655037e144c011403d801e2da401e8af1145500f600788ad16c6003c5b4880316c200fc5b28331007a020c57884ff11ba0c842e38489121d00be25d802e807b2d8c1988ea71dca2d947b8800f16d2200c5b0803f056606a47038f5f15e213fc24c88dd0092042402a8f21007a003c5b4880316c200fc5b18b6509fe2bc446e8321066203e4028832700da12e429284bb005e10ac02c85e080db2d942ad8b6107ce13a4056818506be00bc24480ae80a303e45b08b63001e2da4401865f15e223740248931154625c44b98331037e01b400188d1041221ec54d82c90f960a8413f850d0cee0f9a01ece9300a200cc3f7893b069e29cc6808f91013e0e6c0a98d770466092c09b89e9122e129401e89e30a26210202acb630662125c18f4049801e2da44018af111ba12645b183310ab600fc01d804880a3122401f803b0756003c5b48af10ab62d8415981a900920b440df8229070a150c18a804d139d01260078b6916c200fc15981a9003605fc275836100ee24a44648a48807b3be41e1803c808f2d94041844d083500fe01f800f16d2200c58b8af10ad900fe01f800f16d22574351403f801e2da45788b5b0e62264418a8aa514762d8c2ad8b65007e06240238489009224ec3d38051001e2da40248813101e220a028c8a30cbe15b42ef889311660cc41b0404996c22d8c20f803f16ca01f45ad8aa500f6220423340479262003c5b48af116b61cc44c888f7007e06245b082cb16ca01f45528a3b16c6156c0e280491146197c2b685df11260cc44598361008e082c10180550a4e0dca024c78910261eac2928620807f2d940078b6915e22d6c3988991062a2a9451d8b630ab6200c31d84990bb60cc401f8489009224ec3d3894d117627943b683190e9a217442d89b109d501260078b6915e22d6c398899100fa18ec0c88aa5007e2d942448b63062a25cc03a84d10a1a179c54d87b70af100fe4988b63001e2da4578807d1006228c198849916262c1c2ed8b5b0e62264431d819111262d9455281991476156c5b081c5007e2d6c5b08b63001e2da45788731132218ec0c8822b00e900fe4b9807509a2149425d84b91592164c0e0842b03420d8c152805116b20b640248b650a06141427d850108fa1804230803e809313ac3a6830704fe033c3638049060101d65b48075013f27c43ba8b6915e227c43b689c880fb01f40078b6915e228aa03ecb6116b61cc40078b6915e22a9451d8199132201f40c8897309a2200c2c988dd12d225745b28893062a2d8c198855b04a222dc27988cd030a27245318503039e0d7c21581ab00fe122401f407d801e2da4578863a80eb204c310406d96b202fc178879280d72d646818739057901465b082b10729013618a873115e2264201ec62f0ce9005630381f6801f003c01e80510bd608da007cb61001e2d8c20f8015018a195a00ac01516b62d840d4804d0c1a0acc03e81f507d501365b18b61083e003c02680c50cad013600a8b5b009a07d41f5404d802a2d6c5b081a9001e2d8c20f803b0566079c036809f0979003e007803d127224dc02885eb10f5003e5b0800f0c1e014401e801516b60acc035860d15fa01345b18075141200ec233825d062a201453688de80eb16f44ad895f108901ae007804d00d63a4c149801516b60fd401e8f5f16c2183c790860d1f2217dc30184af1aee0f5c680823304960acc0d486e700a2381c6ec81370a1e14b44f48563014e33c403a8ef916c63a9c1d98917115601f41068215043e162c31780050c7214d414587e91d36263c2da887f103a1b440fb867309623e2436e8f630f8e3c043ae88091241029e01e8b61001e183c306804d00a217ac2de895b108901d6590807480fb2d6c01d81e10a86119a03aca130d6e0a7417d810680d700545ad803b16c2003c306803d15fa183c5e082b30352014450285150efe24042de85e90e521ccc32c895b12be19541f28b6306d20dd41bd89050742108432981eb00fa069c383404d96c2003c01e85cf009a16745b181690ab6) (ReplayFast.packedGroup 6 0x280c0bc88f71186069434d81c916ea0c041b387030109055645e86e2800b07cc0fa8a810d9e0012076c07b02aa05f407681c315e22a8c39a8b590a9e0cc42ec8767149205840eb8319101e1d3419084eb06561d64459864d0da503b60db8239079212dc306822b01da0a243b482a9084505f60e18af115461cd45ac854f0662176403d8b5b0ece0b245248843062a23dc45e832111660d7c0d5807b0f762d6c0e18af1047212dc306861702fa10ac37a41ab939215b40eb83d3085606ac3a6862d06c103de07b82e883872da425b862682631e244018b690792070a02ccb5b036e0acc292850d097212ec44087af03c210ac4ff807f03a6016424587b506a5027618882d90ced000e5ac88d1096e260c16c84b706622d64007886b119e19dc001866f0fa221941bd809d0a7204c4545886082d3340c3098d89139605a20b8c88111ba05c41e5416982d21d6c4ca42d984fe0b64347431f9b12146c25680f709c508ce11986cf13290c265b4823908ee03243144289866226ba140c3f10611075655182b312b2003c55f874b07760a045908b59017e223c18b83f10f120d5a07ac74b03921a6c0b381fd1195039e6ec8d891aea2232063c0bf0ece2ac44218a8d062a23dc24a82fb01ea031c4c3810b061a039c151410b83921a6c0ea40f59562073c33283bf0e4d03be08580f501de234414443118a9e136a084c6af07761d2c1408b2116b2221408480bf071a1e244c3897d0c3d086e468873104360c4437e8986862f1e0c272431191c2086c2ed87da83fb2344392416790ea260c0db82b30bc20fc43c48243048221b40b3821b0a4602742ed8b590e3e07f2186c52b16b50c2e45f836e861309141ec42ff8d1a2a2412a823a85fb3be41e1846885f707340e5883885f3093422f8dc30d250bc605f80c3079a2d6216fcd011aea146c37582d285b3176c4b542d795e225043288a23121508ce680823310362d62169cd0116b226ac427813282c32da4578873105922ac419d82d302c105f6398833f1562199c0be42d594d61f7a0f5cd891aee07ac5ad42d39026197a0f5c7c7144e3c3478786e50be6276c17481ea82eb1d9c55f8a8d02e901d62f5807510f5002e125800a859f1574005424b849615720a9c1530ab9082e1e18ef90dda15d410542cb828a197203acabf00e90b1e77c83c316c60ecc100426590fe0a5c13240d181aa1e6c1ea812d001a004c06842a5904e0a92161cdd90d250aee2e78b6303f20f243cd804500710ade1ea8a92856b370c0a242a58c7a05ac152420b82d6268c10542af8eca05ca142c81d10ee0a12156c6bd054f18f4152c87f12460a1610882190ce607da105c87f1e020a5c3e38264830f061c5b441ed898e07b20fdc1fb100e082a00ac923103a0052071cb210e961e2416c80e30f1d083e3fb89d70a3100561078219002908ae2ac822a844f089c111852f0039096e7b88ee51ebe0a92115c2cf0611085e5b18549075e0e9a028ca270db2085c11585fb00a20a120bfc9db02fd08964d1825b019e0892145cf710db20a2c7c288fb0bfd0a961e187c70db23be42ba85f302d617ec16385ff12460a2e320822b0515099e41389a304b6033c13342a1878607ea14ac467153a2a843998511151e001c3c083470dc50a2e109820d03ed085e10b822b041a0a1c1098f5f0bfd0a2634d81c90e7e21ba142c20d04260a1a114cf850451096e1e18462844b18e431e825a829f085425286bd10fe0a5c4d389a31e021f1c50686410422053c14341ff9ee20f0c0ff8f5f052e0892133c63910fe089206fc87f01be09965068641042207dc0a7c673029e08aa00fc2050c72007a12fc6730e8e208c10c401f9e02097c36b801b003e21fc4f182259246207411282191259097e78086d710fe248c320821103ee19cc10c822b0dd2273436c425b842221fc1438923043219ca0bfcf010dae21fc491802f04220a1c339821904561bbc0bf86d884a30aec1488e9d04b5092e22c83fb0045054e30981530c6d08b67c5860a84573e2c2c242299f161322112cf890c1508667c48584842f3d947ba42159d3a15a2109cf91135108467c886d0841f3e44322420d9f221812105c59f0c6508161cd8632840322ac31741ff915618c20fdc59f0c6107d629a821883e726b410c41f193723bba0f7ca7f16ad029e16c8205014d07ae2f78b6282f308dc0bc41a18ea60682022c6030089079e0f38b60838318340e041e983f62da20a0c4b713e104ae0958b58826718d425640d7955204ca05dc0d716d101a63078106808b0b5c05d403996c603541ea873b021a207c24f8331108e06ac2268447089605ec16881bf044a011401c8069073e050428840099586002204bc4b70b9e0f241aa8396801b0f2455d855f097e195c0068403012d02062e8849f0662026c2228863088e112c0c0826504ce020428884ea83cf0abc4f5404988e6012441441e596ca2bf446b41299ee23d947ba8f8b0f1a04a20e3cb630662127c39983e9038a23345e887d1008a0cd20e2c8cd0505070e3068390838312dc0c241bb821a03544dd41ad9b363674113822c83532a7455c84a6834f0c4c1a441a18b2216520c8cb691632200c2b541898fc21f9428e418792ca26da0c2c34f1389060e6ec850f0f8905fe37287c682f3172c0af41738b9628820b8c05911e105ae77c83c30d79))) (q (ReplayFast.packedGroup 6 0x5942a58a1504c102ee79084630e8e016a038c0030ece2d9405d800f1b1201c400180c719e2002c1258023059a2d9457e80bf16c60ecc1798e07011e272c0f989e91ebe03d46e182ca81eb092440b8ea701523dc45b2850b1dc63c842ba84630c72038a073c0bf13c61bbc35089c31152138401b40e396ca142c7718f21093e091c05b89e31d2618f437682111346097c0fb40c796ca000c3b380bb1c0e003c6c48071000633c4125813713d23a9c5b183b300461164262862b1bb202a47b88b6515fa142c39c850f1dc63c8468181690ee615d423180c70a1e003c39c8dd919e205a43b98ea7154a2d9457e8953001202fc06b87670dda269c74980e70c921f0c19b82b309aa26f44df8189157220f409f86bf031d031e4d1874704ca1f1c2fa80b7112224846e184ac817717ac11b89f0816f2d944a987c31336134a053cf210ae226d431c863d042207dc3398219124621fc35e8ea70ae9025e7908215094a118c31c863d042207dc3398219124621fc3a389a31d4e269a038c0bf16c6003c179850f1c0e2da46c480710ee6043405382cd0f461bdc6ba824d1212025a053cdd9001e143c70380710ee6008c6e18692812f370c4f0814480fb2afc2f5891e80e33a9c5b180bf0766000c00782f31dc6381c5b48f211b1201f416687a301523dc408686f71aea0934484855d00e23a4c14986ed0c56268c04b83df13d20a7c0f940979ebe007a03ecea716c60ecc001800f1dc6381c7908d8901523dc47af80711d260a4c376862b1346007c1ef89e9049604da00fcef91dc6007c5b24071954a24c4233405d817e035426e405b8c720a9a001cb69096e000c02d80c716c5016e001805b00ba00d45b18b690c1a2a942a78185069e1d9c398886b0662025c2cd84370c5a2d6451d88d114261adc4d8405d96d2000c306805d0472296202ec00300b62da430683bb16b22d8c1ea82631575000e5b48b6300062d6c0e0400396d2016c02e8f711ebe3c847718b650a16000c749829316c60ecc753862b1c0e003c179860d030a35d412689091b120a7c12581f313d2245c25284630c72370c16586ed13461d1c43f89230c82153c5528afd0e621d9c1a7898310d60cc43f1818b00fa370c5528b6515fa1cc406b80090a1e0bcc2858ee316d23c843c482390df21bec6ec84491356248444885f50f8e1b6411682870ce608a43a2871311d61e5c3cc82f509ae0574038407d8ef20e441f1842d08621eec1d387ab05a201f40534071828e078a02ecb6515fa1cc45528615001e172c06b80090ece254c3a58843157e01d418588ff14762d640718a6714ca0bd426b82f713f21024350811e80b7000c5b4860d16c60d3c02d848907920f1c05d805d00b62da41e48b63078e003c063860d05de01c40e682fb0ed60e5c5ac87fd0bb62344470817480e3003c5b1805b018e2da430683c9078e2afc3b380f5077e2b0202ec03512ea21ac1988abb012e173c038876b006218b43b183ab10ca06fc3e8853300ba124424e84a880b72d8c5b4810316ca2d8c1a78b690c1a02dc0db81cd03960b9402d8b6916c602dc0e681cb0ece2d9455f8721154a2bf442183150c320744253405b90d60cc42e782eb0cb61fd43c4828f04ee0c542198aa50e621bec519818b0892016c1da410396b6070205bc00f1b122da43068b63020606146ba824d121215744358731069e1d8c29e8b6515fa3d7c29b897500e23dc41798ee307663be40018e930526381c790850f016e143c6ba824d12122d9457e8f711dc63a4c5b4860d1c0e1e2411c828d09ee1bec6ec8dc30ac60f7c102806d0c7224840f68f010dae21fc4918641112217cc51381290bf61b943fd83b50fbd02de2d887ab016e094c6ec813713d2158c7538917094a081431c8a3b14f2140c3fd86c10d7a21fc491864105f21dcc37689a31e021f1c09485fb0be622440848d0119e2141a084c54f069e0cc41d6849f058a01142a3410396ca2d8c5b48abf154a2bf43988a35062a12543988aa50816003c3b3860d01ea01d41df8b59017e075c08140f58b7e09f4311400380062d8c5ad8b690381031e1a78b5b0a7606dc01d882516d207e415984890c1a14c434383c70176154c345808b0cc204745b9838909221ec40a4804308a9000e0f08b6500062da411c87310c1a29642ea83c900f60e9426084c306121eec13c842b0dea250c19f400383c22d945b1876700062ac45b4860d05aa159406382d5156218340ea81090d91031e06383c90982130c294842b02ce1b241408b590592086a063cab10aca0b543a587670c1a0f1c1e480f5061a1b2434d81fd16b20bec06385bf077e1ff2001c00316d20f5430684b7030a00d455d80970ed616fc0d5808516b1000e5b48b6507aa12dc558860d1576025c09883c90b36173c3b585bf00050a062df883881eb183400782b3036e03d442f868a84c70efc3b585be82cf003c3a5860d056606dc0b38abf03ae0fc40e48b590cde0d020f0c90115fa07844808afd0e622ac451a41e196b600ec29d87af0bd22a8c51a40e3817e18342f080e30e01047e08f844883af035448941d39dc61d0c30e41c38e1203f20c7c8bf031d039e5ad82f316b2340c39c80e68357098c14041a5957e1dfa0becb590792127c1238080810b172c55180091262284c5ad830d0ade1d9c39882c91076147c2de86db0e46) (q (ReplayFast.packedGroup 6 0x1dcc0b5887f03fe3e047c184730a02370c3498dd900f60a2400d40719c0e13dc3b982ff058501ae55287310b962bf430a86c308d617ac3c885f0803f005c5b482bb16b1006e16086f6802f2d940018e0716d2003c6c4850f00e22d6c6bb82b30076093457e85cb002e00244a9829f0c7e006c46885eb046e33c45b1806b1a02030443d815f000223e400f8773046637642e880751b12270c4de89c10a3226942d987b908cd01d6080846d018a030c064842b0d42195c423812b102a08f200fcb65002e003c001801b0bd608dc5b4807116b601ac060887b053a3dc47038d891aee093414f863f059e15746788d01000a27a41248ea712a62d8c1d986b71426142c0048ee30ae215d400f80c305e20f441bb8a071d2609847af8074803f2d9400b80710006006c5b48b5b00d60acc01d85eb018221ec57e801e80eb1bb405d406b96ca0acc01d895316c617ac11b80bf00d22144127806b0232045408d83050f0621c419a873317a20e72035cb6509aa03f424581e480d31adc50988d10b9612cc39185f110f6122c08781c2803701c46bb850f1c0e33c400d87731b8601aa00dc01b1ee22d6405f87391a06003c6c480711aee09340018b65002e0a7c31f855d0a162bf42878ee31c0e3c8405b8e9319e20a4c0fa89e90ae20f7c2318b631d4e0ecc37689a30e8e21fc14b82650f8e17d4448892100d2376404782cd1ebe038a034c7391b8604ca00fcb6512a624dc42888f9133e040200dcb59017e2d9400b89530006003c0048afd00e22d6c01d82b316d22afc3a58b2108f20c5c4b18ab5152a2a844388a8f0d3a0a6c49d89df0342065c4e189bd1382135c45f879c802f003c00185cb00e235dc5ad850f16ca381c5b48d89003617ac11b801700ea01a468086130a36007c3b9807d0a1e381c3b9800f1b1235dc5ad80691a02146c30985cf0bee180c5e08b650bd608dc2e58afd00760acc06d800112b6214447c810908ce2464678824f091628041198dd9014a0a6421581df09da370c165895b10a223e44a881950a062682052c00f0a1e381c3b98d891aee340428d861319e208cc6ec8aa1115e2d942f5823715fa2d6c159810101fa01840c98b6304ba02943c18a8f1586370c10782ca814b2d6c15586590fae0954129804305da14240df843b0732029203ec72310f608245b181cf151e1c7408e807d1bb1007e007807116d2000c5ad801b002e01d40348b650bd608dc79081091dc63a4c7038d891a02054c6bb86130a3633c400289e907be0a4c2b88f711d263b8c5b18ea707661bb44d18f5f003d01f639983310b9e1fac32b870504d2095c3e040698b9e2d942f582370b9600ec15980bf00d22d9406d800112b6214448c824f091603f408c811b0e5e1bda034c72310f608245b18069039e2a3c198810d0e66195c3c281c7024a0f8437b4075801e000c5b2801b0bd608dc2e58afd00e22d6c1598abf00ea01f454c895b10a223e43c181df12a2293a00bc00f003601c46bb850f1c0e362400b8d010c26146c081877319e235dc5ad8e071b860b2c4d982bc81ef0b2c07b82bc823b33c41194103801e36240388d77002e340428d81530c262d8c1d98ea700062d9400d85eb046e172c7718e071e42040c0078d8900e235dc00b8d010a36054c3098b6307663a9c0018b65003617ac11b85cb15fa2d6c1598ee31c0e3c843c187810412081c084846719e2214447c8e9303be001414986ed13d218ac4d185751ebe254400f805c820701f47b882031d261bb44d182931ebe18ac00f83df13d233c4002405d949e3dc200bcb63003601c45ad803b05662da405f80d5093e043402e8017069606ec3e0812102220ce41b580fc80373be40388d77049a2d6c2878ee30006381c5b48f21001e36245ac8d030c26054c28d8f5f02063dc45b18ea70766011408680f51bb204dc26289e90c56006c2fb811d1262042208ece93122e1294102801f0c72268c3768773023a265200dcea716c60ecc3158b6916b6043407a8dd901aa195c24f85cf1df23b8c5b28e071e4201743bc83e10696120c40f805f0272370c2ba84530446081400d89ab0c72278c490805b134e3c3c4d1817e823b366c1ad821f05590426551846682073d7c0078d8900e235dc68181530c262d6439c8ef9000609345ad850f1dc6381c5b48f2107ea2d8c75383b3021a03d46ec8137098a27a43158103034a3a4c48b84a5040a18e408489a30dda1dcc678816882132da42fb8b63008a3be46bb8b5b1dc63c0436b887f050a1f1c5138f0d1e1e1dec2f9845d035a2244678850682073a9c5b183b300e235dc1268e07001e340c3098b6916b62d6408680f5098a18ac6c48153026e27a46ec80d50cae127c1fa80031ebe146c39c8ef916ca143c7718f2100ba1de41f0834b0906017c09c8dc30aea088c10289ab0c7224844d389a303a63c0443f828519e207aa07ac0bf059a1e8c37b405b9e4218ac2ba82050d7a016a05dc9a3017501c65b2807116b217ac57e8731154a03d4060861510f503d6001800f01523dc45b2807116b217ac55287310b962bf46c48d0102a6184c4688b630766035c3b382f31dc6381c7908ef91ebe185439183290be221ec164810f1d4e3a4c67886ff018e0a4c1ae862b136a18e431e821103ee19cc10c892310fe1af4252891713d207cc3e681990fa9031e5ac87990d56) (ReplayFast.packedGroup 6 0x8444d181f103ee3b9444886730bd6081c55189010432245452d805d124500961ea806b108e01c41518f5f0472090441a8351005a3764100882b13c60c7c31c805312421a7c4d38f710549007e0218818803700ec15980bf106e0b8c37b8b6307a9003600b8b6900122d6c0fc803b056612245ac80bf090e00dc1718647027600345e08603027a2d8c1ea80d5108e1bdc3128117022605ec1688795064a069c2a4839e801b00245ac801716b602fc5b48b6307aa1e6c03540098006006c0048017015200d455287310ece172c2448b690792173c00f88d10d6e284c0068bc116c60f5419880250056003c0018731154a006c00b80a9003e00340128ee516d22d8c1ea83b31b12092c0118ea70bee180c5e08f5f006a3dc43b382f30a1e12247038f210796370c09386d50c5627a401882b3007620dc37b40319aea0a7c165883500620afc158826b02b6021474986ed04ce012435d40318152370c5b183b316d217dc5e08f5f07860f247b882f3090e00dc4f18097124226ac6ec82cd010100ae060883b05b6074407088010db621cc25983a306ee27cc2a6819f00a624ec07f814b02a223a4015827b01e620ac25f87f28057122416e81ef007611442bc88b510621ea435a8366804b284c57e86150bd6254c0de887a801b006c00f8a1311a22da400180a90b9e005c1e48035154a1cc43b3848916c60f541988039001a00947038b69002e003c6c480030152370c138800d1a02184c07489e9024e007c5b183b311a20f54753862b003633c43988aa5006a00e4772833114261adc7af8f710ece143c79087890472090412184f7077e09146ec832d0aea00c401586a905be24844d382251f021e6435d887507620104016825904ee132c16e859b0b5500962af874f03d22a5c4218a8d147616dc399831500d600941e4807f047610a420d4025825a009415f82b910aa06343d98162804b155c1ec803106a20094323839d105a025424e866080d70acc01d82e3151100ae01880c114261adc46882b30d4e191c16e80530d1214e40bc870e801b000c0548b69002e2d8c1988035154a1d9c006800f1b12000c054801716d2370c1388e07003e2d8c0688d75049a242409380e913d200d440b8ea70e622a9401c8ee51ee20bcc2878f2109ee15d414f802a803f005c001800f01523d7c01a8f71154a1d9c179850f0912381c5b48f211b122d6468187390c26054c167801f1782180c2fb8cf116c63a9c4e583b303e627a4124881700d637644ca8dc30ee626ac03a800f0006007c5b183b31d4e381c1798d030c2636240a9801b19e2272c0f989e916b21ce400b80a916d22f041e5807d0566228406a8413016501f66ba89a5106a00d42fb806b1bb2141c4d38827059e092440b81fb12a62bf41e18f71154a1cc42878f21030607c4067887f04ca07fc3e38f810dd2039c2fc818b03b21b247494075906a248477289a704ce15d44d182a11f02033c31c813d01be03fc0c180831aea278c159803680d72d64166817c803f003c6c48d0302a6184c5ac8b69000602a400b80351ee22a943b382f30a1e381c79080e9046a370c4f48b63066203446ba851b059615c400f8ee51d4e15d4015800d801a0d4435c843680573a9c24f8b6907aa0ecc6e18f5f091208e41208243077e376419682810062012c4d5833904ee041449083b1134e278c112401f96b2003c6818613046a381c5b48017079236240a980e913d2000c0548dc305e62d8c0688d750a360b2c2b883b30e723d7c2e783c3003600d47b8850f1e42254c00f8a2919e2026c04882911bb2039c10a8251104e07ec31c863d042207dc3398219124621fc3a381f11d4e060a00dc00f002e000c179850f1c0e36247af801b1aea0934484855d059e00ac5b183b300d63b9403a80a916c60cc45b485cf07860f2477c8f710ece1f6424f85c91bb204dc26288f113d2048419a83b113c620fc05340759a02146c0f989e904920f0c0548b6300d63b9477c8817136a3a9c7b882f31e42370c165820b01f23a4a035c33116d2173c1e48aa50e621d9c2e58afd0c2a17ac39182370e3a05042218405029900e61988b6907aa23442e783c90b962bf430a85eb0e4606bc0e78671056e0efc202800d0a8900ae0078d89003635d41268909059e157400b800301523d7c5b485cf07860f2477c80351ee22a943b382f30a1e381c5ac8d030a3607cc4f4824900722f0430185f707962d8c1988903103e127c6ec844d088e26540728773014e3b942028a1106a200aa01cce07001e362400d8d75049a242416782f30aba340c28d81f313d209245ac8b69000602a42e7801707860f2477c80351ee2143c79082b51b861dcc2b88b630766240c40f8dd91356248410a82c7003e3b94753814e8057231c21b401f96d21014203855f056e00c4015827709bd006e5b48003001e02a42e78017079200d428784891c0e3c846c482b3007607e400f8b6300ea2f0430180391a02184c0a982cf00d603e4749801b13d2370c36a407596d2005c001800f015200d4159803b003e2d8c1ea83b31ebe0f0c77c8f710a1e12247038f211b1203446808dc30c26054c09386d513d201ac7728ea7102e26d4038805b029e1ba4477892119e20b8c3e682d3151208e46ec401b9dca3a9c5b483d5076607e41e183c91df23dc47038249102e26d448b820b094a)))) (q (q (ReplayFast.packedGroup 6 0x35dc28d82b301f23a4c57881530c262d647b88e07045601ec45989af108e089c0f989e9122e12940b5887f124600bc0128467127624dc006820909561bbc10c820d03ee084c7c286d905fa268c3768dc3059500365b2848916b600ec1d583311236009c006831505a206fc0148a16804f2d941e4833109122d6c01d825d070a011c48d800d05a100961ea8b5b00f6211c1e485cf116608ac19881f9091200ec15988af04ba226c3eb83130a1206fc00187e70732110200fc00101b1007600a8b590ece27c400d8001002a1d9c552887913e224dc45e8af110860c545248a8d007a03e45ac800916ca2224244890704de007c0008af1002a1d9c4f8893701f2210c5b1831512762d9424487a7154a21e445e80091236292419883c9003a011c0aa86d303720c1a00fc8d104ea03c4358815506860f24085804701d500765b2848906620f2402386d306c20074069401b8bd608da00ac009000218345b1834f0a9e07045ad801515e62a9419e884314920c5426c801f10d612541988501075a0094000800916c607045ad8aa5149221ac28089750e9a00545798843062a125419e84d906e2003c3b3854f096e006c134842b069e000400481c116b6153c19883ad092a1cc43b3860d047208ac34088b90d9a10bc01383cf117a015423a401b96b6200c468827f003500965ac8263021a01143dd86cd111d007e00080d8802b00245b1854f069e12dc0008b6515e200540048b63000207045ad8aa514922bc44218b65009a12243b3854f069e12dc1e4897510d60cc43f180470e9a0ed416886d30bca12ac13987a711ee19e200acb591006036446e83c90662127c0e24009825e0874000800916c60cc401282b315e22d942448015093e200c0a181350f0221e412e83ff114100560078001003e002400b8d771ebe3c845b183b300663a9c3158ef91dca2d941e189b50c72122419880f91d26009401d8f7115e2381c6c48b591a02184c0a9851b1006050c46888dd06421e0443c86710dbe0974550802d0626088c0f989e9122e12940b5887f002a0884063402188220fcc20080fb0886030c38e40178ece2a9443c81428013087401281b700760acc00f8b650912005c05f8009020a01cc5b18021069e1aca00bcb65091200940db803b05660004578801f16b22d8c19880310a9e0d3c1988489036e14ec01d82b30002176400b893105ae03b42de88d900e6124c2f482d10055005e03d834f091206dc29d803b056600045788925075619f418a804d11b201cc0d985e9060622cc049849311160c8449e81bd150e203c44a80168063200c0a188d111ba0c840e78781127219c436f802d00622a8c164866300b20272018c34f0076249433e804d08a900b604185c7066500ae2c483bc804b2d6c3b38aa500562d6c00f802500122d9410e402580022d6c5528a4916b200b44ae830f0196061c06b832f0b7a00fc0d18a0115860d9c012402d96b200045ad8b63069e2a945248af110860c545b28489005a058406e402d96b22d6c5b1876715e21e9c401814301e2253446e86df004e00fc11f850d12da0fa2015c879028500260008b630012127c198876715e2200c078894d11ba0c840b881c7007d009e39e82c90bcd00965ad8767154a1cc40d483010ae5007e00089690321006e3988af30bd6234406e801f0ee205b406d867102461bfc00d401f831621aa00dc0b50391002e5ad82b30015005e5b180fd13fa0b440df8027105900360c0808c80171f5c1ed88248013012c311400386a21c52000c00916b6172c00b8b69001a234400d8001018600d455f874b00061adc50980c102562c8441d884910021a94077890c8007003c001800d16d2005c0048b5b0036000401a8b6307660fd406480c51c0e3624678800b049635dc011829f1a0200144f482490a1e12247908ef907863d7c07c8e930ac602cc6e18ea7122e080431c801f1dca12940b5887f050a0bf44d186ed0ee602c4015401f8bd6103c016400196d2000c00b85cb00122d6c006801b00760acc24482dd05c6191c0308025018220ec5b1887300d20004423801f05b500960078e070a1e00245ad8d7719e2008c6c4829f16d2000c00b800d003634041598489007601846e1802b0c8e0b8c07d800b049600144f4824911a207e477c83c316c60ecc01286031d4e0104703800f1b1233c4005824b001235dc011800d053e2da4001801716b6006c680800513d2092401d82b30c8e12240308b63004a205c77c83c307663a9c2878dc3005620d4100860301f607e4790878318220c1404a80bd1ebe18e40188ee5094a05ac43f877f050a3a4c01c404187aa1bdc7af8095017a01047b8805b00623b92020cb5b108e00ec1598abf14361a7c5628ab500a6013c415403986fa0bf2018c5eb082200b612e82da805703dc3b9401f915e09743eb801f113500965b183b3002e0f0c77c800916b6370c1598489007601841718e07001e3624678800b049635dc011800d053e2da4001801b1a0200144f4824911a2143c7908ea7102e0094703800f1b1233c4005824b001235dc011800d053e2da400180170b962d6c00d8d01000a27a412482b3091200ec171806116c6205c75383b307863be46e1850f1e421e0c3c08685079e09042418dd9065a20d47af831f0402248431c89a7104e05ac43f8625005a278c142881d05fa) (q (ReplayFast.packedGroup 5 0x3b940028dd90a1e001c4988e931d4e18ac06c8ef905760f0c5ad8d75136a0bcc126845f0aba370c09b869300da27a43b98921122e1f3c44881ed02d617d443f84a304b5001e00a8466800b2d8c000800316ca1cd406c400396b2002c00d8001001625740078d891a0200746bb851b16b600ec159801501f23a4c5788f5f02a6184c5ac8b6307663dc40048e0700663c8434884670b7a2a8454e825d140233c400289e90ac6000c00080d880073be42e783311d4e008448b8ee3094a081431c801f0662173c5ac895d08ce22bc3488b5b00760acc07c800d04722d644ae85bd16b60acc348846704ba173c01d833100420c5450088af06960d4400980c5018610ac42380030cae041c408817b047a226c2a48a15015a25441368a7506360c743dc82310112001c3f8822f0032010c043890e802708ac11c8b590d22119c12e8315115e2d6c01d82b3020203f4030802500c203f41a583310b9e22bc5ac87331586000c00983e301321fac21e8491015627544ec826d0f720c6c18e80070e2e05640bb81db02ae05bc04f4025951e1e0c34281df11361f5c47a85f70b32254402182ed0da610fc1cc85dc801b0e0400682d1012601840618107127a018c032890e803f37642878803023a1fb43b98b13160e0d1c37687190fee001c4d185071e02224436b85f310fe289c491802f00a2180c2fb828a801b06043eb8783151e1ccc277807700f20772005c01d16b600ec1598015000203e45788b5916c600245b2848907aa007c2e783310792200c2e5800b127624e449b8011046e0eac19d872303a20f743b788470a9a0b74487842b0b8e05ec02781bf115e1e9c0218315142d002e007800d0b960004401800916ca007c5b1801d16b600ec159801501f22bc423388af001622bc0048b65003e0f242e78015091200745ad803b056603e45b18733004a03241a881b50f921c6c1c083930505009600485cf16c62d941ea801d16b60acc01280c50856211c32b81df00ce1c12012c00916c62d941ea83bf0912097418a8b59001a00042e7801d16b600ec159802503621892012c8d110062d941e48af103be133c4a8857f0b3224ac38283e90e9a09fc1da400b951e1e0c44d87d7004a03241a8800a804b1e0419d82b308ce1e0c0ef8b650912097418983c90662173c0fc83d516b20efc01280c5018610ac44a86570336019c3a083f9088e112c14a40258f062d941e481f909120acc34283050c0615fc045892b05c206fc17387e70146202c20b8057014100367af8f211dca2d9400f83c31df22d8c1d980010066003c00a8ea70c5626d431c800907920cc42e7801d16b607e41ea8d891a02) (ReplayFast.packedGroup 4 0x84c7c286d90f8e289c78789450be627541078507112100362ce85a70f4a0b92005c00101b1001e5ad8aa516b61d9c000801500062d8c003833100120434002848916ca2bcc4f88879127624dc45e80130d3a08da003c00101b10016001800916c6001c086800b01ea376400080bf1006143c06a803b0566127c2e78ef9000a22bc39c83b3002a3dc470380331e42003c6c48af101f22a84552825d1d2635dc18a8ea705763d7c3158b651dc633c401b80fd00c2257436187ed0046092c14f89e302020fdc5898b07026e06744f487f7122e26542528773040a1bb431c89a30c7a3c0436b887f1246086410681f704263e1436c87c7144e249c2f986cb112206c428387bf0222340a005c005154a2d6a003c00101b10016004800316c60034086801901aa195c15980bf000a00ec36180070576127c49d8331042e01142e78001127224dc45e801112ba2bcc00a8013001602e446383150f061a1408081e711ea17dc4f6881e801724ec3f1800a8033000c5b1800d00120cc40868001000e24e449b88bd12760014579801516b609d434e80138ece173c05f803d0eaa246c21b8657038e1c1447a806f05c900360008007127224dc45e89570009002e01b8061015d001e00a8466800b000c5b183b3002a00240008e0700663c840078d8916ca))) (q (ReplayFast.packedGroup 3 0x184400b400396c60004066838308f622b45b240018002000c157800516b62d8c00481c0800b00040018abf007e24e40b940038002002400180bf000e2d8c06a800b001a043432b849f0662173c002848916ca25742458015001e24ec11b81c50d3a1ccc476803d14f9003e5b183b3000200cc007801500163a9c3158003017e001c004800509122d944ae880315e62b9c58980f91d26127c06a800d00be173c40f810d01ea376428780451df23b8c242848f0e723dc47038f211b121a442338d0301ca2a845528cf102a635dc0b481f51ebe234c3b989170f9e1bb410289a30c723c0431e86d710fe248c10c820d03ee) (q (ReplayFast.packedGroup 2 0x2bc419888030b9604d44a682170896119c3e98008800f0004001860f0c222d6c00b400596ca000423f80030c1e2da430880cd000a0acc01d8007078a2d8c198849715e2200c46881430c76237409a87810dbe19c443c89e7087219ec004ca6104b9001e00080030c1e2da427f8802800b0004001860f16b6) (ReplayFast.packedGroup 1 0x16c22d745ab80010006183c5b4800512ba1a8a002c00108fe000c3078b690c1217f430880cd16ca00145ac8b63069a126c00382b30076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082408004000048080001000000000000090008020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082408004000048080001000000000000090008020000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082408004000048080001000000000000090008020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 87, 100, 103, 156, 175, 183, 186, 206, 219, 226, 229, 235, 250] 0x400082408004000048080001000000000000090008020000010000000000000 hsat ?_ (by rfl)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
