import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14d693524)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1021842f85d) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1722844c889) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d636c668cb)) (.fork (leaf 0x102a03) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1d22c454889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1686c9590)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xda1ac2682d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e2344678c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14a8e4)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x73066))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6985b)) (.fork (leaf 0x17a2844e88d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446788f)) (.fork (leaf 0x19623c45883) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17def42a6)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61d439863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10f1e3)) (.fork (leaf 0x1662ac51883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x148860)) (leaf 0x1f22e45b839)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da374688cd)) (.fork (leaf 0x18624c41803) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1508f0)) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3382f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023846e8d9)) (.fork (leaf 0x1c22844f891) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1a228448889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1e638c69873)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x161ebc296)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10a169) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de37c6788f)) (.fork (leaf 0x19a2744680d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1de2c45782f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1578fe)) (leaf 0x1b232463889)) (.fork (leaf 0xea1cc2a835) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e2a4538a3) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ae2644b893) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2d452895) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xd619c31823) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1762744d893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x16c6d129c)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc3382f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be35c6789f)) (.fork (leaf 0x14227c4e891) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234466891)) (.fork (leaf 0x12223c46889) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15eeb6294)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21a433849) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f636c6985b)) (.fork (leaf 0x17a2744a81d) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6588f)) (.fork (leaf 0x19a2744688b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x184f022aa)) (leaf 0x1ae31c61847)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62dc59833) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 53 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 49 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1498e2)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xee1a433827) (leaf 0x7))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a26c4681d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15226444809) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1622b45288d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1776e72a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021c436851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x109145) (leaf 0x1d6394718a3)) (.fork (leaf 0x1822844e821) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635469893)) (.fork (leaf 0x16626c49883) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1171b1) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x164ec2298)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17e27c4d88f) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19e2444788b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2bb)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x105177) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15229c52889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b68f28a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 56 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(start h 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14f69728c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1021842c821) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x13e2744d893) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1762bc568ab) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1696cb594)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10616d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x10d18f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc56891) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15deb4294)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c6985b)) (.fork (leaf 0x17a2844e81d) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0x13a2444688b) (leaf 0x11e80c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1816fb2a8)) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x156ea6290)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xd219c31827) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x112a23) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d62ec5588b) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x151872)) (leaf 0x1c631c61883)) (.fork (leaf 0x108a0f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x202384688a1)) (.fork (leaf 0x1822844e899) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13625449883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c456891) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14c868)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61bc35863) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14227c4d897) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x11318d) (leaf 0x120810))) (.fork (.fork (leaf 0x104151) (leaf 0x114a27)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2b3)) (leaf 0x1d232462889)) (.fork (leaf 0xf21dc39867) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e2bc53827) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1722dc598a7) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 47 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 8 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(start h 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x152e9e28e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba334658c5)) (.fork (leaf 0x12622c41803) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1d62b45588b) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x16f6d729e)) (leaf 0x2023045c8b1)) (.fork (leaf 0x1de1bc35867) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1822844f899) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1121d1)) (.fork (leaf 0x14224446889) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x160eba296)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d21a433829) (leaf 0x12222408809))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x19a2744888d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622bc5382f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1568fc)) (leaf 0x1101c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ca2b452825) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x111195) (leaf 0x12781e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2cc52895) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 61 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15a6ad292)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xee1bc33847) (leaf 0x5702e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1b235464859)) (.fork (leaf 0x1422744a88d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de344678c7)) (.fork (leaf 0x13623445883) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17a2b45288d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x17a6ed2a4)) (leaf 0x1ca334628c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14e29451883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b635c69853)) (.fork (leaf 0x13a2644a893) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x165ec4298)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21b43584d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e2344678cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x121892))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x19e3346588b)) (.fork (leaf 0x1021e43b869) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1d239454869)) (.fork (leaf 0x1622a452889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1b22644b889) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10815f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 48 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1468dc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1021842f821) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1b22e44c889) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1d63346588b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63b47586b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x168eca592)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1a233c48851)) (.fork (leaf 0x19e27c4780f) (leaf 0x122814))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1622bc568a9) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15d6b3294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63746d85b)) (.fork (leaf 0x1422744681d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3446788f)) (.fork (leaf 0x19626c45883) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x154878)) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61dc39853) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e634c49853)) (.fork (leaf 0x16a2744c895) (leaf 0x12689c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762dc598a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 45 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x155ea4290)) (leaf 0x1101b9)) (.fork (leaf 0x10a163) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b899)) (.fork (leaf 0x1b62ec4d893) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ba3446684d)) (.fork (leaf 0x10ea1b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1736df2a0)) (leaf 0x19631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023846e8a1)) (.fork (leaf 0x1822844f821) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469893)) (.fork (leaf 0x340580a012223846010) (leaf 0x124898))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1e634c59873)) (.fork (leaf 0x1822c456891) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1626bd296)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2bc5588f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18c7112ae)) (leaf 0x1a232462889)) (.fork (leaf 0xf21d42a835) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31843) (leaf 0x2023f47d8bd))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1762744d88b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d636c6588b)) (.fork (leaf 0x20220438861) (leaf 0x11a804))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762b45588b) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14f86e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3384f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1c22844f89d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233448851)) (.fork (leaf 0x16224447889) (leaf 0x123896))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14b8e6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f636c6585b)) (.fork (leaf 0x17a2744681d) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0x19a2344580d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1da3945686d)) (.fork (leaf 0x1622bc5388f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x185703604)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3646a895)) (.fork (leaf 0x10e195) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 60 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x159eac292)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c23646a899)) (.fork (leaf 0x17a2744d81d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1922a444809) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17a2c45682d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x152874)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021c434851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e6394718c3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1656c3298)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ba3546685d)) (.fork (leaf 0x13e26c4781f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2bf)) (leaf 0x1b633c668cb)) (.fork (leaf 0x108177) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1722a453889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1b235c69897)) (.fork (leaf 0x1422644b889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10415f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac33863) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x17627c4e89b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1021fc3783f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14e8ec)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc35867) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c234466891)) (.fork (leaf 0x11518f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622bc56831) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x15e6b5294)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe21a433829) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2744a88d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e32c6384f)) (.fork (leaf 0x19a2444688b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1aa34c62895)) (.fork (leaf 0x1aa2744a815) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2cc51833) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x157ea8290)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0x5))) (.fork (.fork (leaf 0x105139) (leaf 0x1f23646b899)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15224444809) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17a2b45582d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x176ee62a2)) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c437831) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x105145) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1422744c821) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b635469893)) (.fork (leaf 0x1a625449883) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c456831) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1646c1298)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23746a89d)) (.fork (leaf 0x17e2844f88f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x13e2444788b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e29c4782f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2b7)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1111a7) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 56 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(start h 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153ea028e)) (leaf 0x1f22e45b899)) (.fork (leaf 0xe61ac31823) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1b627c4d893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba3346584d)) (.fork (leaf 0x18622c41803) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1706d929e)) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2782f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023846f8d1)) (.fork (leaf 0x14227c4c821) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1181d1)) (.fork (leaf 0x1a224446889) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1f63cc59873)) (.fork (leaf 0x1e22c457831) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1616bb296)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x104169) (leaf 0x15222414809))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c6384f)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1e23bc678af)) (.fork (leaf 0x1de2c45788f) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x188f0a2ac)) (leaf 0x19231c62889)) (.fork (leaf 0xf21d439835) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1131a5) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x115195) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722d452895) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 54 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15b6af292)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xee19c23827) (leaf 0x6a054))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23544c859)) (.fork (leaf 0x1ba2844e895) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x13623c45883) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2944682d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x153876)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x107147) (leaf 0x1e63ac71863)) (.fork (leaf 0x15629c51883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e635c69893)) (.fork (leaf 0x16a2744a893) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1762d459893) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x14d86a)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c66851)) (.fork (leaf 0x13e23c4580f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021e43b839) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1181e9)) (.fork (leaf 0x1d22a452889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1722644a889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14685c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1021842f859) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be35c69897)) (.fork (leaf 0x1b22844c889) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0x104a07) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1d22e454889) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1a233c64851)) (.fork (leaf 0x15e27c4780f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15ceb2294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x79072))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446784f)) (.fork (leaf 0x15626c45883) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da2f45682d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e6f52a6)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61d439853) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1c62cc51883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e636c69893)) (.fork (leaf 0x1aa25449815) (leaf 0x12681c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62d459893) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 45 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 1 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 58 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1488e0)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x107163) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ba3446688d)) (.fork (leaf 0x18628c41803) (leaf 0x11b806))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x172ede2a0)) (leaf 0x1a631461883)) (.fork (leaf 0xde19c2782f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023846e8d1)) (.fork (leaf 0x14227c48821) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x124818))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1e638c59873)) (.fork (leaf 0x1622b454831) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x161ebc576)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xde1b43584b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de37c6784f)) (.fork (leaf 0x19a2b44680d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x18bf102ae)) (leaf 0x1d232463889)) (.fork (leaf 0x1ea1d439835) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e2a4538a3) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16e27c4c897) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x112a23)) (.fork (leaf 0x16a2944a835) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1b62744d893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x2022043e861) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x16ced229c)) (leaf 0x2023045e8b9)) (.fork (leaf 0xfe1bc35867) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be35c6785f)) (.fork (leaf 0x1822844f89d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e234466851)) (.fork (leaf 0x14224447889) (leaf 0x123816))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15eeb656a)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xf21a433829) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ba2744a81d) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de33c6584f)) (.fork (leaf 0x19a2b44688b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3946686d)) (.fork (leaf 0x1622bc558a7) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1857032aa)) (leaf 0x1ae33c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 53 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 60 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1596ab292)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd219c23827) (leaf 0x87))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x19226444809) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1776e75cc)) (leaf 0x19a324628c3)) (.fork (leaf 0x1021c436831) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d639471863)) (.fork (leaf 0x1c22844e821) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b635c698c3)) (.fork (leaf 0x1a626c49883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x164ec2582)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15e27c4888f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1de2fc5782f) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2bd)) (leaf 0x19e334658c3)) (.fork (leaf 0x106a0b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1622a453889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c698c7)) (.fork (leaf 0x13225c4a889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10115f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x17e2dc598a7) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69752c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13e2744d88b) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x14e86c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10c16d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c6789f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233464851)) (.fork (leaf 0x11218f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e22c4578ad) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x15deb4566)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe21a433849) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x15a2444688b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x181efc2a8)) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba35469895)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1576a7290)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c64859)) (.fork (leaf 0x17a2744d895) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x13224444809) (leaf 0xb956b236))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2c4568ab) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1518f2)) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c43786d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x103145) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1c22844e899) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x16625449883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622b448831) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14c8e8)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1ac2582b) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1be2844f89b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x11718d) (leaf 0x120890))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c4778e9)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x2b5)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc39867) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x128820))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(start h 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15369f28e)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31843) (leaf 0x2023f46e8bd))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x17627c4d893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x14622c41803) (leaf 0xb5563234))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1762bc558a3) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x16fed829e)) (leaf 0x2023045c8a1)) (.fork (leaf 0xfe1bc3584f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x116a2b)) (.fork (leaf 0x1c22844f899) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131d1)) (.fork (leaf 0x16224446889) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc48831) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x160eba572)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de33c6388f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1de2fc588af) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1887092ac)) (leaf 0x1181c7)) (.fork (leaf 0xf21d439855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea394628a5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x114195) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 54 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15aeae292)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xee1bc33827) (leaf 0x6704e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23646a899)) (.fork (leaf 0x17a2844e895) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x15623445883) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17a2b45282d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17aeee2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1d439853) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16629451883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1aa2644a893) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x165ec4586)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21b43582d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1a233c66891)) (.fork (leaf 0x19e27c4788b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e3346584b)) (.fork (leaf 0x1021e43b859) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1722a452889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1422644a889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10915f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 48 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14ee9628c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1021842e851) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ae34c63897)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1d63346584b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb29a)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122894))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822c4578ad) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15d6b3564)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ba2f45089d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1548f8)) (leaf 0x1ca35462845)) (.fork (leaf 0x1e61dc39833) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d2394718a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba354698c5)) (.fork (leaf 0x1aa2744c895) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762dc59893) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 45 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 49 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1566a5290)) (leaf 0x1161b9)) (.fork (leaf 0xde1a433863) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23646b859)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x110a1f) (leaf 0xb8569236))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x173ee02a0)) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3382f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023846c8d1)) (.fork (leaf 0x1c22844f821) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0x12e25449883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x102159) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822c456831) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1626bd578)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de33c4784f)) (.fork (leaf 0x11218d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x18ff1862e)) (leaf 0x1b232462889)) (.fork (leaf 0xfa1d42a835) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e2bc538a3) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 47 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15269d28e)) (leaf 0x1822e45b839)) (.fork (leaf 0xe619c31823) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1b62744d88b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1a23346584d)) (.fork (leaf 0x20220430841) (leaf 0xb4561234))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x14f8ee)) (leaf 0x2023045e8a1)) (.fork (leaf 0xde1ac3382f) (leaf 0xba15426845))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14227c4e821) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1a224447889) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822c457831) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1606b9296)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d21a433849) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ba2744681d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6388f)) (.fork (leaf 0x15a2744888d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15687c)) (leaf 0x10d1c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba3646a855)) (.fork (leaf 0x10f195) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 50 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x159eac556)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xce18c23827) (leaf 0x5602c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ba2744d81d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be344678c7)) (.fork (leaf 0x11e23445883) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1da2c45688d) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1528f4)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c428831) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e1a1) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b635c69893)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e2d459893) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1656c3584)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3746a89d)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c2344678cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121812))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023c4688b1)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x63e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1021e43b875) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1d239464869)) (.fork (leaf 0x1d22a453889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1722644b889) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10615f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(finish h)⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31843) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63bc758cb)) (.fork (leaf 0x15e2b45582b) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x16bed029c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x14227c4e899) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c234466851)) (.fork (leaf 0x11718f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x15e6b5568)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d21c434867) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a2544681d) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6588f)) (.fork (leaf 0x15a2744688b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1558fa)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea35469855)) (.fork (leaf 0x1aa2d44a815) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x149862)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xee1a433847) (leaf 0x85))) (.fork (.fork (leaf 0x10a139) (leaf 0x1f23646b859)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19224444809) (leaf 0xba56d236))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x176ee65ca)) (leaf 0x1c634c61883)) (.fork (leaf 0x1021c436869) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x107145) (leaf 0x1d6394718c3)) (.fork (leaf 0x14227448821) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6354698c3)) (.fork (leaf 0x13625c49883) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1646c1580)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1c23746689d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x15e2444788b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023c4778b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2b9)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1e23a472869)) (.fork (leaf 0x1171a7) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2e45b897) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(start h 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1546a128e)) (leaf 0x1722dc4c839)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x2023fc7d8df))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c6a899)) (.fork (leaf 0x17627c4d88b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba344668c5)) (.fork (leaf 0x14624c41803) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762bc5588b) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x150870)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023846f8a1)) (.fork (leaf 0x1822844f891) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16228448889) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1616bb574)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x107169) (leaf 0x19222424809))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x19e31c4784f)) (.fork (leaf 0x15a2744680d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622bc4782f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15787e)) (leaf 0x1a232463889)) (.fork (leaf 0xfa1d439835) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1161a5) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1b23544a855)) (.fork (leaf 0x16e2644b893) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722d452835) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x72064))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be3746d85b)) (.fork (leaf 0x1422744a81d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x15623c45883) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1da2f45688d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1538f6)) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1cc31853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x1c629c51883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e635c69853)) (.fork (leaf 0x1aa2744a893) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1686c929a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xfa1b43582d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c2344678c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0xce595242))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021e42c839) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1722c454889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be35c698c7)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c82207c3951e3d10261ca8f1c880f0e5478d4343868638e2202c3431c6d100e1a18e3488030d0c71943ff868638c21b2c3651c550fee1b28e2887f30d9471343f786ca38921fac3651c450dbe1b78e0c87e70dbc70543f186de38221f6c36f1c0d0f7e1b78e0487bb002c6fe438d871a36b21e7c38d1b550f361c68da8878f0e346d3436b86d636321bfc37f1af90f061bf8d7a87070e0c6b74363870635b21afcd5f06be0d8c6a843ab86be35321d3cc3311a90e9661986ea874730bc36d43a1985e174a1cfcc2f0ac90a9e61682a6824330b4090439d879a0eea1cdc7850da21d321ccc69f0d42313a031c06300ba0184340888718710e5e04482f0872b3c540008f1687272024405880d101e0bec1c8c98d1322313a0d8c1b118710e3e040807a870b30dc3a68cb30e950dde6c28d870b990dbe70083031c050d9670f8e2102631ba461c813118810d867078c7f1c21058e71d8e3d02af055c0b18c370e1e30e21a1ce2d064638ba19acded1bd6370c63c8dc4801736c40058387071a379c19a8d9d1b5a36f4005838d06d6379c19a8de91ba2374c6e18dc51b7236ac1c78d9a866b37646c98c771b29002e1c88393071a36bc1c38da1070a36441bf8d8306ee0d0c1b0836506de0cd400590f521e6344a005c00b1a410cd619a8d2e86df0dbc69c436586ca351a1b0c3611aad0d0e1a18d6686ef0ddc6ba43939b6237021c8c38d070e0dac6ea8dd71b8637146d88dbd1b5a367c1c7cd8d1b0a31cc6c3435f86be34ec17e8d3c86bf0d7c69f438d9b460c446d2438786d60e146c7436b870e0e341b5836306be35846b18d5b1a9e35446a58d3f02d634f21c6c3831ae10e1e1bf8d7e870b0e141c183771ae50e161bf8d80870735a40018d6a86ff35dc1808d7886ef0d0c1b58d6486870d841a18d5486c30d941b08d4486cb0dbc1b28d3686df0dbc1bb90f321e234421bbc00b1a3d0dbe19a8d2c86d70d0c1b18d5286870d841a18d4286c30d941b08d3486cb0d941b590f121de343a1b5c00b1a390d9619a8d2a86c70d0c1af8d4086870d841a18d3286c30d841b190ef21da34321b1c00b1a350d8619a8d2886bf0d0c698835f06c243ac8748d0886c3002c68b435f866a34921a1c34306be43b48758d0a86bf002c68c43439a4e0cd66188d22801730b468a4009801232c40054333801232bc0054331801232b4005432b801232ac0054329801232940054007801232540054005800a317c0034323800a31740034311800a316c0034003800a316400340018002315c00143038002315400143018002314c00142fd8002314400142fb986630bc62542f9986230b462442f7985e30cc62342f1985a30c462242e9983e002a172cc1b00150b8e60a800a85a32f9c00542cf97ca002a166cb7700150b2e5ba800a85932dcc00542c796e2002a162cb6f00150b0e5b6800a85832dac00542bf9552002a15ecaa700150aee552800a85672a8c00542af953a002a154c8ef000d0a8e4768006854323ac003429d91d2001a14bc8e7000d0a56471800685272384003429191be001a147c8dd000d0a364568002851722ac00142899152000a143c8a500050a164518002850722840014281913a002a13fc89b001509f644c800a84f7225c00542798e06001a139c701000d09a637f800684c71bf400342438df6001a11ec6f9000d08de37b800684671bd400342318de6001a117c6f1000d08b6361800284571afc00142298d76000a106c6b90005082e3028006840b180c00341ff8c02001a0fdc5ff000d07e62fe800683ef17ec00341f58bf2001a0f9c5f7000d07c62fa800683df17cc00341cf8b6a000a0e6c5b3000507262d68002837316ac00141b38b52000a0d4c5a7000506962d1800683471684003419f8b3e001a0cec59d000d06662cd8006832f166400341898b2e001a0c3c595000d06162c9800682f7164400341738a82000a0b7c539000505ae29b80028287001c29a80048283001c2998004827f001c2988004827b001c29780048277001c29680048273001c2958004826f000c2918000826b000c29080008267000c28f8000825b000c28e8000824f000c28d8000824b000c28c80008247002428b800a823b002428a800a82270024289800a8223143c004410f8a1a0022086c50b0011042e27e8008821312dc0044107896a0022082c4b1001103ee257800881cf102400440e5880a0022070c2cf0009037e165800481b30b1c00240b1858a0012057c2bf000902b614b800081570a3c00040a9851a0002053c27f0011029613e8008814709ec00440a184f2002204fc1410009027609e8004813304ec0024097826e0012048c1350009023e0998004811304440004083821e000203cc10d000101de085800080eb0424000407381560012038c0a7000901be052800480db028c002406b80ea0012034c0730009017e038800480ab01bc002402d805a0002015c02b000100a60148000804f009c0004025804a0002011c0050046001a010c0050042001a00fc005003e001a00ec005003a001a00dc0050036001a00cc0050032001a00bc001002e000a00ac001002a000a009c0010026000a008c0010022000a007c001001e000a006c001001a000a027cc4303c6310461e804d988601060258ca906da0102025cc4306da0126270804389a2310a020c4e109a5) (q (ReplayFast.packedGroup 6 0x64c61b45f387b2297c1de45df8f56119a2ebce710f1a39ca2eacb3119e62ca22c8c5911ab916162c290ba8ba7161485c45938b26378a1bbc3771b1115fe2bf8d968ba3230c53a89e48b8b425484b84a5188116e661d82b9094614822dac49f091e31322d9c3d9118627b22d8cf87069a3e222d7cebf10223b022d6cfd914423f6a2d5cebf102e3b022d4c79b03b60bec00282f88b4f3bec4468ef88187030c61a45a3877e326c1dc453598760b5c1f485348b43287450c8c4e8b3f30d40658c63018d167624e814b08ed166e482855312511666389871905ed165e128823a83db07b40f582f087d70fa41f585958bde1a0226bc4d71885151e08f8436894f065c0d189268887160c19ec33d18750f76393872905ed0e1e2218c4086df0bf42a3436b8e461c7417b411f823e129c61b4365935a26a417b4361967e2acc29c43439f0e0d747c4400b86c216541a1836506fe38741b7800b1b620dac6dc83dd066a3732005c3dd066a0e1c6e88de5001637fa2cac1631c8d0d8672d8e590b2a39241b08e4a8b2b0dfc70c83fb080a0fce0b18e4486ff0fcc2ca85931bca0dfc1c38dd28b2b37ec2c98de11bb237e46f68c7b1bd5164e1bf8dcf079b36c41c1c35f1b690dfe1af836b1b750d7e1e685930b2a0dfc1c1859106bd16561bb8d8a8b2715fc6cc4591987616446ad85831ab1164661c8d5b00ce35622c7cf07000e3c222c6cf41000a3d0a2c5cc3b1e9e0bbc7a84589a0262a5c80a4587987e42345a9908a8b0b42dc27190b4879f435c19990d8871b437c00490e0870f0dac6df838d0afe0e1c6ce436b879e16141bb836a8b0b15fc6cd43779b0a0ddc61a808d1b0d160661d8f351e660ae462042279d7e089c760457f9b2617c46ca457b9bd637b435786ad05f515de2a7865c8aeb240c5328551125115c62ab874e8ad730fc14a828f15b915965388a6b189d157e15182fa8aab2d0459745498c12182c17b4545967e2cba2a1d069089e41aa2a0cc390ef608c40d282fa8a7f30fc5718ced15c914f60ee8c4c846330e419d82310ef514ee61c88870dce0cea29ccb2b19ba2cca269c4d3188514de44286808a6b30ec20d82f900ae12aa299caaf15620bda298c749186d138e2718c428a5f1a140f8852d8d220bea295c3e9077914a623c847d1899149e3318c348a4b031c066885f008a30da172c65904ba031a15dc2bb04f60b94627452388f611fc626452198762a5c1a0451f9316265417d451393d233b44f541f18d0a07c434040919882024404f844489ef08ec1228c9310a113c656f8c3e89b728542898a0a89b328e451e82fa89970bec2dd84b388ce27aa257cb3f11fe2caa21bc21118de085219dc77718710a162248c8108850a0e2df865c83931ea43d28c4e83771e9c3d68c4e836b30ec034c3e9095500c640c8813189d00a63bf8cb90ef900960348029004a00c402fc4ab188100de19d8c3a806b39dc7464033942a331c5074031806630dc01a8031186a00dc001802705fa310c5a384bd00be06d438684e6836b30dc6218b47186a29cc25984af110e2a5c25e84b10bde0a0c11484a909e220140dd82fb09ee284c0e482f70d9a30fa02fc027006200cc014803500d2017c01b8003004a0bf421b8c3718862d1c61a84bd09b2132c53984db096617bc62081b5111a20140dc82f711fe1282141c4af050a23fc49488b305060bec0f78a12845306e411482f6886f30d461b8c4314e612cc61b8c43168e12bc54b8c390bde30ec62084a3036e0cf415c8437087a284c0f189a7099d0a16142828b1251147650a8cc9142506ee61a81ff03f2196a0dacc39037632040da44d989b230da28dc6cd0d89143e4c3850e8a3307bc0fb86868a2f427c19590a08a2b1b3417b451383ea12b2287c695155512f642f84bc8a1b0bec45e89ec8a173eac7e04509a0420ca481144ffa18213fa283cca309a9140661d849d06750cc619890ca89ff0cc486444fd8c1e197a27cc9011251135e26b8c91099d13d627a868689e3132427884f889f70a74151892689f330dc3aa87630e9113de1478291124d13d665c868889df30dc42f84ee89e318ac31d868689df1c5c27344ed918a30fa273cc370e9208f43a344e583f20bea26dcc370e261b1c3a344af83f612ba26cc26904861d12257c4af05f5132e2658c3689a330ec24a833c896712cc61a44c58c1216da259ca73098a12f425944af895e0a8449344af83f612ba266c7870f16313a198d0c50662431a265c22f04621d12264c68119961a0a263c20b05f512ce2598c34898b30d442f860d0cb9130e114820d1009130637382f6837706ec61c44bd90e612de0f1823a896b07fc12182fa89671974665865a840b081417d44b1986e1d1c66b8744895f0a5c17d44ad85520bea255cc3b067e326419d433f867e30ea254c3e91875129e36c8c3e893730dc42f87170935128645b8928893730dc2ae8b470e8d126616d82d505e111d65058293142111ce61a824d00fe031a238c24d03c608fa0dac1b5187111be3308c3488db29f45438c4e88cf286c233446b87aa0eec234c37906f60bc2211c42313d2119e50f82fa88cb199461a446398722bfc3bd445f89da200221ac0ed01de0be2212c9a1134a0bda211c9e5052e27a2210cc3507b6107e04080c286eb0dd41b982f088370d141a582f88827439c87b4395872a) (ReplayFast.packedGroup 6 0x1cf239fcbd10ba11c6e490891f0bf10b1e17b871b06dd0ace1598c4f05870b0c1638b2c8e7b1c24428473b8206040462647378aa20dba38dc71f0e360bda38ac73f0e7214fa388c7150e220bda39ac55306dd1066621841918811cce08d8731825e18f2397c11b028a18f2396c5c117a21caa0f9c1f303fe1a1a395c8c30df11c4e61a85c70d1e11ba387cc3f0bf2180445f86d505f50a76300829d09e11c1e45c86568e0b216438b88508b9b173461a47038e2e2d0459a46fb85be1bea248c039029218ba214cc39038a124425c8429036d1c0661a825500fe030a37fc417082a0bc20e1c1911906064a0dfc1bf03860be2142c28518811bf661b82550236064a37dc03b02ca18ba17ac61b0a210bce17982f505e11be652f89e48def30d40658c7101891bbe8229058880f40d480484068dbb3f7c7f946b79f6a3f22354cf8d1f4519fe7b08f7687ef3d847be43c187820fda33bcec51db117767628ede87ff0ffc75745d99d363aba2d3ce9b1d690fd61fa8e8c82c7058c73445919c9e39a22c7c1631cc516367278e628b17143c2d38eda8a1f143c2c88ec68a1f0ffc2c78eb087ff0ffc2c68e9c87ff0fd42c58e8e87eb0e3c1ff8e78871f058c1fa8e6486eb0c040098375071d058e1ef81631ca100be007800d05fa017424c802e865329bc194850e8b531e4c0eb85a88b0f2244377456995361772281cb690db913ce5b4856888bb2f8c2ec43fd981e236213bcc0d0d6d04a613b812885630ff4158409b87fa026a156c4f30559104e281845c86d3140c1b442718a0609c21afc35f0d510dde1af8ddd06ee161c6f943df86be0f7c2098dde8b0b19dc2c245178a2e19fa37ac6770cfd1bce833907a8de3419483d46eda0ce41e2375d06520f11ba681e90528dc340f482846db9ffe103a36ccfd51fd91b167eb8fea8d873f547f546c19f563f0a35fcfad1f811af67c18f988d773e147cc46b99f0a3e6a359c4031ed90e5677283948d633b9c1ca46af9d7a3b4a356ce951d4d002e0058e848d57002c74146a99bba0f7a1afc6a906be36da354cdb31b950e36867838c880b43341c643fba19e434a1f9d0cd21a50dfe1bf8e6c87570dfc735400b86fe002c73743838756394a1bfc6a907e610141fd838306fe386a354c3ab1cad1a861d58e54871b43441c64331a1860cc22c2d0b30b0919fe85885848ba742bc2e9467ba15a174a28bd0890a2d19de84385168b0342142c04589a10616022bfd07f0afd103e808840e8813403c2044509a01a14242c4901a8a13142481444039e62100a200cf2f08010fe679683f887ef3ca41fb43959dee0e521f6cef507d90f1e77983c687833bbc1e045a79d861646756858f9d321636745858b9cea0ffe73083f582c639321efcdf106ed058e2c3816307fe0fd47098def07bd058e0b18e3e8b0f376c209cdb31b8d0d8e6a58362879f35241b1438d88260e341e790dc871b0e3487244138826161c1e790da8b0f0e3487145178a2e42742c390928a2f145c85345818b02426c2c390908b03145c852457f8afe42642c3908e8aff145c851440f881e162480f440f8a1240b2204c4090b124072204c5092055101e20385892031101e28490268807100c20385811e7d101e2c68f4c8807162c7ad44018802100c2c08f3c880716347a544018b163d621fcc3f90802160479d44018b1a3d221fcc58b1ead0fde1fb83f90b023ce21fcc58d1e8d0fde2c58f54872b0e541fb85a71e090fde2c78f1287db103c1f685a71e050fb62c78f10878f10241e385a71e010f1e2c78f0e8783101c1e085a71dfd0f062c78f0c87570eac20183831c2e0fe21d5c1631c850dde1bb840107ee0fb470a437782c639021b1c3c70afe0ddc1e083630756164233ac901120e12a41dc467382aa165a2d9c3d10b6516de18085bb0b6d170e18085c30b6d01ee180807f00f519c654b8a3f077d15c661b87890ae119b661b8b410db21d3228dc3030a350456181815b025e0452141cc350c220a0a262c30109890e6e1cd8c3684df2234137465f8f26075c6f68deb0d3a1a5c2d480f91869119661a865f19821192332c23b191208fa331c77b187119863c08c3889ab135462144cf899e310a21fc43f18811976003889e8cb71dfc61c46598e9e30da32bc001116119561958b788c8f2b8461f4505800a23c2199c3330a09031e0638c348c83197461a46078622181a1d2c131074902562f88c3101290a6600082988b4b000c2d2463d86060452205c329081518ee19187048c670c0403d40c1818230d2065c0cb186903160628c348193032461a462f85fa00ba0dbc1b718710b4e00282d288831104620444988923102223c447188111162228c4089730cac25c419b833630da0cac195186d06460c88c368c0b0c0c3624339867230ea301cae3187d18065728c3e8bff1d2c61b45fd8e9a30da2fdc747186d17e65738c3e8bef0ccc60e4341868230ea19bc337187500260048c208beb2b7461f4511860216da228c0090a21112e225845118990fc661b870d168e1d2a1e6cc3f16a2138c2784047808e158c61b438387e20e0c6fa8df71bda37ac19a83cd070637d42c9cdeb0d2e37b21e6cc3501ea37646ee83cc8707164c2fa85f70b2636c41c18dcb1b660f1c2bf837707820d8c2c883ab1a9231946a545f78b2637141e645f59b860f366e483cc8327))) (q (q (ReplayFast.packedGroup 6 0x283a4a8c91f209902fe05f80b9041d253e2e382fa929b310424b843e9297310424b844688af115c62046278c4e189417b49498116023437c494782ba1cc24a2c11f0be9250e098863c928316fc45d82f6927f22043fd493d80ca140249cc939187d173642d85cb0c81023604685cc927722c400182f89273191c66885f8926f046c12a820e91a3234421f493586b23132495c25d041d23a659f870e91572344224437187a20dc43b8487d9262067415082fa86ef29d44708a7283b730e443e837683af39c473981d703b60be2296c68f0a5902661078099042521b607880f31899206608c812b0c791f3661b86d7168217ea033c06718751dfe01e815303250ae615c8c3a8de70cd41ef88ab1bb11b6e43689e6879f0f3c83186f311d21dfa350c3cf0efd16161e785848b8b1f3436d440790321f34203457f879e15fa284c7cd0a11143e2e286a087831f3c1e043f98f9e0fe21b1c5c506c6143c76f44018f9e1002359c7cf0d650eae2e283aa870717141c1416386c617140b1437f8b8a0dfa1ffc5c506c60ffa2c7c3630b8a163a2c5c5c506c6162a492c3630b8a143c76c43f58b8a0d8c1fa438f8b8a0d8c1c743df8b8a0d8c1ef43358b8a0d8c19a46ad80161ab237ac3cf0de9145e1e785168b030f3c2c04589879e1622374c8190dd11b8640c86e088131f34204440f8f9a40042074921903240e248fc81920752446308861505ed243e61a83cb018d24360ad815f05e1242e61a83d500a91c8e30587230e6d24260b3816905e1241e59b8b3d189d23e609e85730a5d15c661b85710aae1e2447c440b868e102c62640c98192318406348fd93ce33a44f448fb892e04bc0d84659986e196447cccd10a6123de61a83d50076030a437ca6110dd23d675f82251d8123ce61a824d0b3d0b7616e82e105e123c62f38a0e91df053c2cb48ed823e1b5c10b48eb9872221433044db85f6232c26d48e9a0ee415482e48e7a0d222c4835434986c617141c7803507ea175c72f4347868e0d2462648e588360ad41a048e3811602344f248e1986a031463780c88a9715b42a5836e91bf3dcc61d8f951f2e23762d88f7b1eba3d9246ccf911f2616c47ae867e91ab093433248d388b23102031c0630c5d23262dc8c408d5722ec278400b8b8a1aac4698e5d119e232400548d38756002a467c8111c912066817841920611716707811f1c210f3e2e28c3a86c70d8c40c8c350ac20f3a466ca7b186923261c1837e918f054c44d48c582aa22e624a84768c4318842bc8734916f147c25548b5986a094401c80c29167175c725405382a62262012c053004a18ba458caf915ee0bea457ca5f0ea522b617b836b0c4215e41b748ab9bda03d46f548a9987e22fc49882a30be9229e1e883c4914b30fc36a88b909e1228e0d9816f05ed228630e862105ed227e150829114191df6600877c913b30dc3c483f18e1a0fc244dc05d11311b2e61b82f70b321b2c3d04899807218ba44bc995095522560c3819f0d05224e0b7816b0d01224634381850d010aa614a82a88e1f30fc17d870f117e220e151893090f31a4c34a8c4e90df172c4f2486d998227b2435c68f0bc61a1a028c02500a218ba42ec49708ed13162f484c490af2d4c61f484d8ac215743178153186d1b4661b870d0da1212615b8298907b0a841488a0e907700f4317469b8bde132234cc69b0d32313a41ccc390f0a1b94330483784e619823e5c7cb126120be1a982f88da330dc3c286d1073632dc32c48278f0a0bea1bbc7870cc5074673881d11ce50d7e75f881b1d810cd61af833506ed20961648c4e9047011c2ae80c290330f3c0238362902b3d947bd47a39ce21e8c7394813a0d22be48354055818e015406148119ce2071c739479f8f3e14c2407c4670065201e098838798820e1c64c84468eb7156c3ad876c8ff3287c2f28a108fef412482e47f5903e0bea3cbc7970bfd1fce738879b1ce51fc654a8a83189d1fbe74b8e9e8fdb30e4372865b04d220123f4cc390dca200c134865a8d8f166436347e79d7e207c76044d99fb213647ed4233900208cc3fd47df968e2caa3eac9ed03f627923e9c8c3167e098a0f0c2ed05ce0bc20efc1df03c20bc23e8ce710f2639ca3e7cf2309da3c923e6d00314ea4012363c6c70c091f0640487c08f9732dc49747c98b820bda171c27b05c6313a2e7c5cf0b96030a3e1cded1bd603e407f82f88f83203c62747bf9f7a1ee67e88fe68f6306940c486608a8304f409c81890a811ebe03084908f5b065c0bd86828f4f119c50847a587a20eea3d0c5fb033217f23cfcb3b168a313a1f8c3f10f2f333c2984795a09a1e0e83090748f030fa41dc477f8dea1624198867b07e613fc202477d96c200223bdc18903461a0a3bcc80d05f51dde1338c4c8ee70bb417381ec8ee30efc64e83ba8edf3a7c759476d8ab62d1c3b4c92b19d224b23b2c5c10a210aa61548a12840b17bc5088475040a1a1a3b1c55305ed1d861e883be84c713c413185f88ebf08e4642823e8eb7069429842d385a60be22a6c54d06dd1d66372880b10051d5e13c823710051d563458cc70d091d4e59f874f91860676494819d1261143621184670b9214323a6c46705f622f44f5474b8d1e179434340499886078c024474991862f444f247478aba2d4449447458bd614423a1c70d0e4a165c61b474190be) (ReplayFast.packedGroup 6 0x3aa2198cafb066113fe57d84fe969b2b9c7d34b4b95be3a4a5a4cadf1d212d0e5738fa8967729cc3a44b27964e2c8c42846678c1a14b43334b39987222142bc836a8ef3202c3bc403d807a00ba59ac03d00b52c96605861910a12c8654e831111612c5e61c85730f362a7a323c11f0c8e340c4a24b139d963a5c2ec4b1196821c5c595419590ae0652583c21d189915b62b6854c8bbb17741e34b03823e1042580cb4115652bf627188c30bf11c1644087b30e092ae62ad82fa8257230c55c41178256045c31e4afba17a2f8485f4ae79f3a269c7cf4ae59d72256a571c13117c20e1a49ec93d18752b8625381a319e624ba110c22504420be20a6c725029a30e256fce8703ca3a220e7c1cf0372279a56ec3d50775299e82e8fe314cd2b6e4a890608cef19dc1e04a8d9bda37ac35386a5189d1df6546877c95b30df41dc4ad39876127416c833695a330ec24e82eb066d1bce6d88dd90b260e3a1efcdb107be1bca567c4a51efd2b3653985cb13c52b2e4238ed4958723fc48282f6957b02341074abb987e2cfc2fc421b8836086c1a343df8b260f7a55cca5f13d918864818620956f023404589e6956b119c4fc89fd11212ace5988cf7165d250636d89410a252ab601e8c370ac6196208ac6ff0229246648c891b0c812aae39386049553047c2784aa782ba05942344aa587c60f2c1de4aa382b2054423449bf879226fa46fcc3501de237a39bc6170e6d2a861e38ec91db9299e28490488f9f30d447080cb14ce238a1e3c7cf078d0f063e783c087db1f3c1f646b18f9e1ac21cac7cf07292a7e39088850cc5016e02d862e91bf30d401f86f68f2b30d4539855d0c811afe7b28f8111be1ae47d486bf1f7a1b0c7e885c51fce1bac4eb87950d41237e7c088de93b7183442d885093772ac44dd47ef9d9a256c2d787ee83f707ec4ed89d510f92a7622b88d305f11fb642b853e8fd31fb466487e88f5739c43d58e72930340fc824493b91a624ea2fec7a1130217f2314c62b0c52196254dc4df06652a664138384952727744ed84f095233e1c7c48343105d2a3e09e81410e992a2e42a8861189d2a162a782f69503001417d493b88ae24ea037c06f132d29fe04280cc812f025c2244a79929e108a4e0ca1b138129be098894c94db1c94386823b049630da2f0c5e10b6d298e61d834118d60cf252ecf870a3e3e2252acc3b0946019419b4a4f911a21fc2384a3d986a03b44cb4a3b894630ea51ccc350a4e32cc38947cf9dd60964774437f8f9e0dfc51b8e6686ff0dfc73f4a379ce239cc72f8c8d1cb9097612e8c40946b185439b4a3386da1e92518c69d0d460bea517cc37008e09540cd4a2d94be24c2515c5ef112128a61e283d70796313220fcc35083e0bc2513cc3710b21f32512c61b0c3e0bda0e2cc3b00ca0fa419b41c1838a07046264a238b7e144250bca0b19f2283250aca5505de0eea503c16104890dae61c836b06752816440860d0d0d280e306885093ff30dc3c286d30bf927d654489f3952e0ef24f8c87b0d261a2a4f7c08b041d270646086da8afb15f401b49bf87a631324bcc24d0475149e61a85c70d1e149a48fcebf04423b02357c6af1d563ada374c24d0dc3078c12242d189e20b44301440f881e1ba21fcc40f0dc10f1e1e383f887570eac73f47cf86fe3a02374c91f0dd1100e48f904e880310043e784031edd21ce2008f6a894b10047b444099ffa102212ec4a51875096612c8c3704ba21cc61a49558a6627024a3c015137d1c2e09a89788c431c2c31048f9827623e247dc15d11f51d0e39087428f7b1ef42e082f48e6705143994375801a0dd2391c9050e450b5620a82d48a8741a4835854312a91046208894693d3138c26943a1811a0e82153c4ed054d0a962768c2d0549164628785908917245448982f6825304a424549df91862cfc49449d9986e15745a384b093af3fec20449cf82be2716030862e9387093c1238c4c93830bdc1b586e70f6a26ea4dfc6ff109126f661b854f0f9926ee36786048e4715e439149b9833e061433049b583c626c6126821292df30dc61f896f0f9a1c6429949af92de30fa4d5c3e90789268e2b185fa933b230c3a3499b8a6614e22e2c5c50dc1266602380ca92ef25dc4bd8c4c8b070e3c1fa803510223972033c0670b0630e24cbcc35010a167a4c8c9151226260a490cfe30a1324847fb8508931b2bbc83541d39ce2074c739406f80de01cc10948278f12209a4c2c71710be260c42845df9ce239cc3d185de93071f1c3e282f6930309cc17d497f8042007c3e18593186925f65e585f692f73e1c36e8f8892f314cc45d865692ef3e247c3835718750d6e1ab835b18991b761ad8c3a880f1b74203497594c2296a4b9c5e7103e1ffe4008cd50ffd16f630985bd0f6e257a4b8c14f02a60bc2064c0c9186925be36b8b4109e10bbe1778c3a842b30dc2ae88730bf501c61078071042925b675585af1d663b22379cc351b8a1bca3cac91f0f2902c621f80b1088d25ae61f86d309e125a661c878512cf1b9432d496596b62d842d04963912208cc1024961936626dc17b495f936e25762f6851086e73afc76085ab1042313a16ac373053e0b54424444b81e203cc225843492b73b3c7558eb292b318bc178495786be1f9c17d495588aa31324a9cc3704a2065215cc2b91881131e1198801098e)) (q (ReplayFast.packedGroup 6 0x276e3d989da848339740d7814704812ed60a38bb4879f3dec57e8be31fa20f3a5a6cf5d16991cfe27186f88def032c06286f7011a1cfa616cbdf16bd076673881d91ce52d361fb867f969a3dcc33f4bed9d2e0f0675583c0851b2cfc2ea8b2d051a24145ba8bec9857330c4f54c0d82e6260a5d0c4e91741086e27186da8433086c10c834697cb04fc09c8a7896eb18445ba4b079d7e3b041138b06973f106c2554b9d9c9630dc33b83c10fce2e465f28e7094cf299c838493ba0d224ec835442185aa10841784b4b9ce21e4c7394b49807a0fa423485a2968715cc3314b39849608ea424c37910912cd617d84670c0d07ae2d0851c822b07ac009811492f304b40928b388d63078c4bc44018d6210021cac39508011ace35886b287f70e54359433186620fea1f9c33107e51b065a186c095fb2d0c7de43ab87562d2a1bfc37f16950fb677183ec957f39f45a448ad891622b2292c2590a492a7e5c88c34951f2e7c61b40ff986a00fc07f80ca928f215c57e490382862a3a447ca9f18711c2e096870a8f6b00444a3448588322afa12bc48504ad1c763da871c8efb223c3be46478c8e30fa39bc9030e6d2b860cb8ae091f723ec61c4121823e04821d3c2b9074d0e8e08f83a2807b054c01e491b83d201fc107456f8ade1532190c321064e0ee23e1cded1bd630343e14667823e24ba2e8c4e30ba230fa2accb9d0d7d12ce5398a8f0cce156448d84b294ef0db41e88770927f17bc49f4919923227aa170c2e116691d964408890812717b43b2407d812601f24beca7712f924960a4814505e10f0649283c098530b5c1ea852a966b052459a4c278f66214247ccec90bb90f1e09e88f8873b0db41ce436386c60f1a2e6c5cd186924be61f8b3f118613c230bc92f19e6249a309c6130c2e0bda120c24b03c60902612ca8917612d562f286068a5f14b45aa852e9847287c4f54c21806a169a60fc2d70a5530762bc833a95f729843078afa983717ac27a47bf96861efc4eb4b4d9f262d325facb3f0e4e1ca45618bf48c4b18942454c1985ba20ea60bc0a70195305627188fc97e700d45f98e7297bb37b46f58bdd0f85244e48a891312a9304e51182f698230c8c5484bf39c962fcc61b4c0f98122f4461f4c0d800a28c2604c19b1551301e4b8823a980b370c61a8e4b186e37642c985828807100c8304249849209125becb7d0c812ffe16b8c3a97fb3dec5f141df84c2077c1224bf7848a028c10b4bf58a662cca0d7ce5f035e3972463c2ed118d2fce01a85830cbe39c21e7cfe71f72275c7e6840f12420f3a5f8cee107d92fbe1a3833e87a741a454e906a84af0f4c12b4a3b947630e25f6c3dd0a662cc25f5ce7b16912ca65968d0316512fa63f9895697cf077c5734be58b5239ca5f1cf9116992f761918a30979f3b245e74bdb8b1a00d25ecc1e703d20bc25eac047008a24a25e9cfb91f992f3e7bd8edd078e3d92262c7c709892cce5978cdf16652f362ee86be978f084463e8212978b00d475045d3806a17622bfc96d1d9200d447a81d689ff15fc2e984fe97870c6c7ae4bc1920e2cc25dfcf671ef52ef62848f651fc62eee7bd8bb99f9a2ede7c88b4d1f710d4e7c383531f11236646c8b4c9577230c55d4b1396ae00144ab4a9b9ce239cc0eb83110f2525b6750896c8eff1dfc61b496d9d5625b47598b128f073b741e3407d80fa18ca1ffcdc3186a37642c983fe84af095c54d458b8b160f02350c6eb12a21e0c3504bb58496078c5b944b7849612da5d9d069164241aa5cfc7850da617fa35bc8c3167e2e7a1f0c03b005d096e12d83e115351aa635486b69763297c4808a5a975f11a41dc432f87760ef4234832f11312eb61ea8b3f17a21cfc2d985c1158607ea5d5c4e311c52ea617b87bd8bd61ef25d3c4e30b652e962d88f5c97470f5c6264ba189ba13525cfc6d515d11aa633f86a885270a4c14789ec973b0f547ae4b9b8aa617ea5ccc7b50f6e0bda5cbca1f11f92e5626f8c4c84f709ec41240a18472028411d479f986e13343cf4b93823e17ea5c8c5570d2211925c7c5bf0b3118163738604971b30dc3868b4113fd2e2e54b8a8907712e2612f824704812e1e2968464970b230c4f148f1943e23c25bac7c716e92e0e61b87890aae14c25c0c4e309a92d8e72e8b6318712dfe08f853e96fb065c2374b7b87ca0f241de4b79811a084a53dc467142526ee53d8a6107751c7638e86e713752dde0f684ce96eb17b45114b7384ca09125b1c58f16c52dc623385c70a2506e60dc82f696df29ec53083bc9677172c59d4b6d8ac22dae5398b69918624a25b3c08d042d2d960f38ae696c700d4459858291b33dcc61d8f671ef623625afca95001113162df84c496bb270453c4b59917627923c9c7930f360bea5abcebf04423b0247cc52d11f215cc5aaccc70d152bee2458a8914b52b9e08d863c830b06140cf866295bf0c4417d498199f2278a437c8bb10dd209615f88248cf719ec27f46bf95ce2bec35f43cf95f6100c4c083ce8b072b7c6d8858296a72bec1e7434995be36c41a446a195f61a82354cae70d510d8e6d88adf06c51b0657386c08a172b9c28541639b62058a1ffcdb115be0ffa2c7cdb10b1d162e6d88adf0b1524966d88adf12490fd66d88adf07e90e3e6d8838e866b36c419a403595be00d2356cadf0d59002e56f800b1d2a) (ReplayFast.packedGroup 6 0x78c02582fd167e097411d837906f611a44bc8971053101061468049107e213c4238c411816337c59f825d20fa30dc0738c0b03c60104725838306fe002c74b8ea30d5e30dc125883f109e211c41a8cdf11862cfc12e890511fe2c6461d8f73094630e472e8e67035e053461c88ff0496078c5398b7515861b9c555836b0cb6047c36481870966043c5ae414d9b8a0f7c2c68abf1d3e3ae44ad814d05de30ec552824b03c62ce429588c7002e105c0a783d71742077c2da414d9bb22fcc4b683ed080217bc1778fc5154a128c247849f03c601047d7824b1d2e42ac2d68eab0fd2176482a814d06f20dec4b8824502ea3f14552848f093e3fbc2138417207e41a419783d507ae3d74583817682eb2e840ba84e309be2aa42da8bf711c62adc2f98467152e22420a6c2ef154a3fbc56e8321142a3d747c383d7094a1af4583814c835f30e447f88c3186a29cc5ba8ac30dce2aac1b5865b023e1b240c38467186a1b6c087891881cf2ccc19381af1876128c61c85ef03c610645d08aaf0082092c4618b3f04ba1fa411d837906f625c4122839d09c607ec0738ab70b86119c29985730a99039e1bc837b12e2123c64c849f0496078c62480c3116a032402a804708d21da408b8b65172a10b41ab80f701ce0b4a1cec37b06f2135421d8b6508d2078417e8174864f30d40d7429982622d92120cc3514e615442e6423b8ee2010c0fdc3d50ba2138c0fd85b2835f2dd42998723147505de2528bcc82eb2a942518c39174213545f0843b0ff62d9437382f1065e0bdc01c83d70b86305a0a6c3cf0bba3d92087c4e31579036e033834d095501260f18e4b070630dc120875f035e399c1288665187222343608597029a3b5459f828d0b5a0974620907d06fe002c0ba8e4b070630dc120875f035e399c128866518721b042cb814d1daa2cfc14685ad04ba310483e837f001619d47558b2f20aa42ac20c8fc50092133c7d7842b087241a481f810f1b8a0f7c2c68abf1d4a1abc75b87ef17e2100406d8b3f0b2e053412886c10cea2cbc20c804309c601243af888d0cca230c522894902561be45ea80c3189207ec1d88929046205ac14c40db9fde05dc02283d50b46036c47041779eba129435f87830afe25b475980351d3e39c40bb8e9682eb376419a858d157e3a9435783270bde09443328c390ebe223436085971daa2cfc12e907d14e61c8c61d8f730e7e08ec53b83210ee20bbc59d8f8707aa0ee43da8e971eba2a5c4b88e9f07f6132475c895b0d7a15cc5f884a5122e00d473887d102ea15d45ae43279b8a2fcc7508eb912b62fc420083270bde30e452c8a4d0d0230ec2bc873e864f3fbc2ac8fef04a21b0476a82ef15ba0ee461d8f731f8a3d7419384a51f0e1aec1ce4559965e415485584191f8a01242678faf085625b461d9069207e1e0c3b888730ab12ce633a8c3b118e11a248dc5c90bce181a2bac4e3123505de0bb80dd0ded043e12e810f167109060f18e4b07060dfc6e183df0b2230d461b8c4104ba15d459c86f3157e3a946028ea11d72256c00586af1daa2fc42008a7311862cfc83e82411eba12945a489290aa208ea5a9c90511fe255451d423b84962cfc11d814d165e1b0461d84190a661dc402180490b7e17425a4cf731efe1ae448bcc3b1ee60bbc1258fef1daa16b47e286c107720c9c7c3839d92da1e0c7b290ab079e3ebc0204241986e092c61a8c4104ba2d246208c3b094630dc120825d186a15d459c8c051b8641f4855903f1872245c7c48e4b07060dfc1ef85910de62afc7528ea11d72256c00586af1daa2fc42008f730d7a0bbc2c98dd91fde16b41ce8fc51f5e2cec2858e9712da1b0c3c185c510e63dfc7ca8afd1fa23f9c4eb895116a641242848fe31f9a3ee45f18f7b1ece3aac5ce4b49967e199411d8c39029a1c8c5978c3b083214cc16b8c3c9673078c53988c3167e092c25b814d029e1b0433a8b2f0832012c02184e313ca16fc299855112522d2461d45ed9952010a2bacc3511862cfc0f185750bda092c59f825d18721c8c61d8c9905ae0a6459c45758aea30ec39fc24b04ba326459c814d029e0a6455981e1060214ca14cc14d15661b0420c853305320c044b8410f91862cfc12e873f0ebe09840878a7311862cfc12e8257049612dc0a68ab30d82106426b804300922e8421c84e313ca16fc29987371876019c16b83e917dd1cfe2ba88c3167e092c25b814d15661b0420c85330092010c2df873e988b0b5c4d54c3191960bea5cec5d90cee23d45ce4b7384a2051c5b94c07866a16325f4cf9515f91b061bc837b180d17b60a38b388aff25b42bf8ec9006a00145f443cf9efe3e5436086c3079d0a3661d8c47188209742518c390e4217545948ab115861ef462084a3188e0a34618825d18721c8459485d515622b0c61b87c70bda09742518c390e422ca448082ef154a09542ea8ab115860c0420c8849155e123c24f8c4503c61ba45d08a250b862e5419782f107ae00e460bcc170b692e560f18255023624dc5fb8b94989301141ea80c2988f30dc620825d18621ac4622c14d0baa2ca420c8ab105de2b0c61d8c3d860221244b84c3389ba21b2618cc41186e30d41468c3b03c630c40a68b389863078c12e85d51652106455882ef10922b0c1808bf592e22ce2146c25d051a2dd45fa4c2f95621f1436486e31555)))) (q (q (ReplayFast.packedGroup 6 0x2ea2111c1651475087e111821f05f111862068ba088b7027c21a441383ce1cca1c0c993189d07260e4853086d32634834407b83d201ea1b3c4eb09d214a2182c08501950a161758780815f310414285ef06fa02bc61a84c5110230fc5538b4105d6183442f8a9f09da103438b885d03c60aac58c830506ce14cc1b48a97152a12ac49e806700c21a2c2348411023e19b4168860309e20b2c5e5887886d317bc592806905610d9e17e854f062711a458185fa80d321ac03442b1987e0ab449c853f09c61b4c26a82fb17c211d2156c2a905f61b4c2fe42ab90be29cc3a389790f8a2c9a153cc0b0916296a142c0af050a267c61a8a610c1a217c54f88810bde310461f84ed081a2d0426b81e317c20e0411d811316b90a1614282a5881a3102142c4d7187e2d040578c350c1a217c54f84ed17c222042f781e30476044c14282eb093a058423b831307750a1661f8b41186a13b43ca8a730aba171c49482fb09f62c7449c4113903a30fa06fc3e7077902be26482eb09da127444085ef11ae0db41bc80df152e2a0c0578a95054e0aac15683690826122408983d50779044e54b849d188210341758aa708ee0df461f8b410e2e2eec0f3812f0e66104440c8ba1023e0a1454b8c41187e0ae42dc8445066e041c02c848708b60be40898af906220d9a142cb7317c21ea206fc49d1882103426482eb11ae2a9c23b837d06f20db461f8b410e2e17bc44084ed050a1bec6148b1908f211a40f3812f082220645d0811f172e2e745f08a1714220ae423384451692037c22d82a705621182142c8d706f20db427682a5055a12240f18933188210341be8c3f16821c5c2f7888111b62f845ef8bd709aa138c26f82850572147450c89d315622abc5128ab50da617d4576827304f208dc5458805172a1d42142c49d188210341758aa708ee2534142812f01f611a43d7848696e7310420684d51296137c07d84868f53283c50e8b730ab61e842ff87a915152dce5078a1b187e131c23387c716e50d9e28f8366977711a4030862f0922158c5374b9d987e13544a6894b09c60ae44a2851d143e22c25cbc7ad112a17fa5cac5531305274e2718c3f079a25ac3668467156a1dec3b688ff1449236e620840d0bde285c50888db0bde220461f87c50f8e1ad423386d316e5236e4e988da96e72d2429f80d916bf166c29949d38bde284450b8881187e117c4b182330c36187c23385330ab61dec35a8927026e274c0904a6f877a17cc1eb8927090e1b7401b48db942e24fc15c8a6e91af13241758add09920bac620840d09ae2f842f783b9152e285c1f48c3f1682220427688d703c6132417589a11882103426b8be10bde0ee454b8a1707c60fa427484eb187e2d0427680430476137c5a988db0c3e28944c1822b127d236e2f78a170572127461f8b41110213b44488abd0d0e2c9413b833c91af28442c381e50f8a08ec35a8467103b1b4c5a485f48d6b156c3bd88910ed20a1c5124587942208cc23387710ab61dec1ec892683e722440f988b0874b26842f78881084a28942a98abd164a07cc0b9833d0a3e1da2090cc3f09e224e43668295144a22440904277934a26842f78a1716362ac458e8b0d0a662d7c2a985790b361da45398a6b14e2227c36e8993074e1cec62688d711b6001c13b8587189e1ad409f881d074a1ff25a9c9a10bde220461f83cd127225ac3668295084a28944488abd0d0e0e9c2bc84b511b61ff42c383a4824307cc17d40bb80c2124431780b701760482264c99f09912d2611b82790ff92ce65f0803282430264090820e964b019c0328680873b12941ce438187120e0402140d9987e274c23386d30be902be05780d90a412c66240859c84b711f412d4acd8d9a13c255ec8810b292aa661f813f02861b4c2fe85f494f31b6c4b584669477057417849798aba2d1c56189288df7018437d495b882211a2499c16104ca1ba248cca8b0cb1245e76483ec917b206c5408220916b083427842ff85fe0c641dd439d9efe0e72444c2430a7d20fe09d86d5048107361ef883e82df07340b7853290fb01141ea80c4909333e456643ff9b8630d46ec83ff0b2619dc2d78bec907f16445f5428b851630323f2c8c312651efe3f3879991ea2e423c8c8c314e62cfc59789290aa214ca3c7c08d01951d661e583e5077d1cfe548831114b91afe446875e8d7717bc50845758aea29e232dcc3b1ee616c45fe4545958615122eec4670f3216822e6c87f0e421532004ca8717be2224004457f85ce21222bac8bd0db50e367b28bba86630cc41c645599202302c596454d90b62c92264cc0b0c463092259c1ed16e5061e43f87b3030d10e612f8a06885b2f442e48b9688571f5443e89ec884f287c2dd88fc878f04ec1e3440990320be2202cfe308110fce61c888518390f3e4398f7e873b3e543df4041808231021b5cc1114b9010602084951875061e372880b030d0d5e0aa86b0865f137c619432799922012190c6e510050b4e2e38c22851b1b3c27842418f661de43f2423b89c6010a0fdc3f3080906be2df89e4830f2014664875882ef09cc2fa41758b86030a0a6cded146237aa073ca7316ea24a42a882f680931e3c3c88c4e80830a340248c41167e097461b8847109e01040498b531666213c42380930a66090420c8b53187620fc4238cdf04ba128c3f484a31816) (q (ReplayFast.packedGroup 6 0x2c0c1e64409910217bc6208717081a30fc5a888c3093a236c54b8a9515060ee4234812f0822047c29f82d10f520ae4568844500b21022094cb21089102ee6208717187e0594030862f0ac6289c24e840d08ee003c5a888c317c2236c54b83b9077a29bc25d8129017510265908aef15161e820c7c0af188210342bf8c3f16a2230c2ce818f0f5e2f642088469074b135c1dc8be1152e236a1a9cc41081a0df426b83b917c22a5c0f18c3f16a208ec02185ef187e230c5a98a1686871e8c3d582fa843f097c3bb4219843e0862189c5c904810ac615c8520855b2f8c46c835306862d5c33b427d933e2f2450e812a83e7204c5b888e6839337b43528dea838b1e242ff40639886302c0314121943a0722060ca731339018e03182a480d30bac37d846a80c70304031812116462c6c24e82eb187e2d0461a885f0c1a2a7c58c871703c6012c1898aa708ee071423482b100d22a5c0f9827c80d317bc4408c3f0c1a217c175849d164a0ab4620827d069601a2189cc350c1a217c44081e3009617bc61f8a9f09ae08ec5f08a79138222ec07c854f130614341dc430d930624fa0f9c059069614020e2c49d05d62a9c23b8b750bde220461f8b410c1a217c58c871705fa01840e28a9715a6140415c830d0e160bdc181862f08d1071617e8c3f038a1b4c366846705ee284445d8be1170229e20e2cc3f0bf614fc2b182ad00b621aa07ccc350c1a217c27389928183071455380630df611a41bc8bd9093a0bac58d8b05164611dc6148b19024209ec37d8aa706f22c145918bd908d2096442f8831105617bc4408c3f06061274175847707aa1c5c461831d061e07cc54b88c90a4200dc385806700b21cd434582f70b86030407c81ff18810ac629f811f0822310213ecc41082204bc08f866d0fda1e841398b2108ce111422382b9167109ee38b83d5187e088c461830f04fa09ec54b88c9006e1c2c0338735130509f64f981f284f717bc4408717112231041588411025e13943fc4223860628941de870b152e0ae46208411025e047c46884450fda1e845f087f9116107fe40c82b505f107ce2f788811122258c2c38c40838b0bac0318adc81cf0ae42244063987e230c0318c3514e62c8c3a3406385d612741118b1b164630fc4618b4702421c5c13e8063026e1c1c15c8c41038a039c0f2882b03e62a5c568805900c211a4208812f0e66047c22286010c0507ce62085ef110212741758aa708ee0db461f88c3168e1c5c59286b511b611bc1588be113f6146460a84d481cf30fc38382b9038a232c2f7888101ce2a5c4648a0915a208cc40080670d1607fc17d851f0ed9039e46581370bde220461f88c30d6a258c3438be1115623440988805096a07cc301406398820484111827d0bde220458d8b23187e2d1c38b80e704fa22041758c0316362fec5918b470e2e21544158063152e2a0c2f985fc80c70bac24e8b47154e17bc592827b187e230c18186cd08d20b4424880630ac61da449485ff059a159213dc379187e230c18985ef187e230c3a285c304f60fa42f98929038a1ce415c8a930a3909ee12c8c3f1186258c3438bd7074a1c54411827b07b21f2a1d2cc3f11861da4494882513c21c6a189c2f705fa152c2cd8bd908d217cc208812f09ca1432073c1e317420c4c54b80e713060bf42a9846908221ccc5c940e7893a0bac38b81e3154e11dc4618b47154a1ba41d285f3077a24cc126826704be039c2cd892907ae0bdc2b18c4d0b86041406584ab0682019c02c8061056a1a2c23480f908110c4e24e82eb0e2e078c553847706da2d1c592846f0e26260c17e855306251c4e0f18c3f118624cc4b1889117c20ac426a8a1f0a323052300c7a1164117f661f88c3125224c438a873905920b446274587882204bc272cbe1173911be1bc8491031e2f644ad427d8bde2204175849d154e300c58d8b2306da30fc5a38717108620c41d28a250e0e0ae446581c508de31044618be117ae2344098812f100a11a403084910c5e158c3b4865912520b3413e856488df17bc4408c3f118608cc40088db152e27dc2f9819d09ca27aa1d2c3030d9a11a40308491134618ba111c2eb168e048414283b909ae2a5c5f088810bde30fc461858703ca210c11d889102260812090cb1b05d6048458c837d09ae2f844d289a1187e2d0438b8223186a217c30681e304760e9446089cd138e11bc389852d0da60a2a1d2cc350c1a217c2f78c3f127213c44b586cd05ee153c232865913261a4c34a82cb052a2bc450b82e917f6313a145c5fd0c01088e1758adc814b04bc47d80a5036d048658d812083d317bc4408801127e08ac1d2412186fa0a142f78881187e230c1be84d713420bac5a081211306210c2a981e9152e0ee20f4c681051624a453a83ba82432f842f788811882117c49f823302620df417580af18821ed42f78881187e230c4d0849d16820ee454b8a17057204841d284450476272436681e917b214fc111802516461d4c5904993986a217c5c346898d123334341479590be280a108c437042202343ca498d82c211da0e5c1cb05f1115602c8036889f11542278c4c83932864233855b0391235e46b8c3e929b14245dc8fe291af1b4c2fa82730ea1207642c86d71736121a057c0af1885203e00182208b730ae4407450d952e0fa44b144898a1a119c6154487884a) (ReplayFast.packedGroup 6 0x15745a887e4838f071c32e4711986e1c442fd46e184961b82401c059186d11261b68448810f30d421a808705f11bee37d89308fe30144178459d829621722c1c3df0b390d261a48583186d1fbe0a0813f02991b1e3078a8909e90b1e17b8579058d0eae1d58e7106fe0e0c7258e49191639ca0b6c15702d90e7e61a8047073d102e1ea840a8243048461b427b84f630ea07cc0f9186d15d6539857481b3274406c44e7933e2bea0efc24703bd124609986c687eb0fd424840118022139a2b1c3f50ac50ab61568c3a8fdb340c5af47df955230da3e6c143107d1f264cf8c248d6f2f4435b46b5824a1ad205dc2370175089e306822688c3118462147c190fa30d23dec2d916311ebe6248c348127269404945cd8f6617323d4c88113b51dde5d08c428edb05045f245d189c21742283cc430a0e133a10cc2ef04310c9e19388028e8f2a5c10c474585da1eba031c87100c51d0640f88bc8e73222c616457f882a15fa39ac9a516e91cb64d287bc822b003c08a467183ae19c238dc01d0032072a37ec023003e072a2aac70d0aa90e5e02286fc815b011c061402d815a00b41cb41c3838630da14fc4ed053e27940f1823a8c03217c30041e583ca15f238ac6d307091c4e5e48bcb189d16765b1859c867f30ec19f8c6d06811c2e08f811b096108b643885f6837308b40dc470784b2217c11f45378af2187c29b470585d630ea381cc3710d21f32371c28f052224b2363c6e30d8d1bee65a892c8d6b24141ee8a3481eb1a0407a868c8d4b23dc178466b986e217c38485708c0330dc38489fe895b25ac25685f88bfb1c5c3ef45c3967e14e22cece5d187230dc72485d717b5025e04b843e8b0f093427081e313dd0ac650882b1141d15f65f084ce8ac712443c1454b85f2106c15a8a628193023404c4087810e0322290c32b189d140646184f9967e13e227bcc3f122a122c1c9c53315990b06160898707251266178849909cf24344e244e59d3e3ae43f744db82ae2c02268ca9715120efa25acabb187d12461ef850f1cce2fac4b6446f8aba2d443a8444987a226aa21ccb411655104643c8a04881729d41e8842a88131b3c3e44283986a29cc14143d9883224ba1d2c9ad0e59075e1ec88cc83a32a2435d41cb9ce239cc0eb8c370bae30e40e881ca806b0f7c2878e6717d6163401a896d1d2e0d8e755836287031204462435d8032006c00e853483d32f842f781e886a72a5c1f4874a86972b0c38582f6868b156c32c430f923e1f0a183c2330f4d0166175805885831f044c4839285572d445b4427b81da10d410e82b5067109de03f80ca84b7263c1c04227910a1d02111c55d0a610886583834f01c108761ae882e84330ae419b418f88d21e020bac881184d0596311870480b30164621415d986a095462440698a161b0a031cb4f12f901661528069186a183402c888102c901664408069186a1834031849d0e2e30fc0ae8a9702ea016424e830f131905d601b88c900ce217c42887c50f8e2b0c51a8985084a1c2a0b2c99f16ea217c031871710a21f1457d415d80b201a461a860d093a26340b28abd00ce016424e81e3131a11e423e830f006e0f8c1f3815c82cb0fa42958307127905766208ba1189a270c21c40af868a0d2c10c40a59442102a034c2a500b22c6424e816504b61bec1ea80af188215fc5ec84c900d202940ae84110bd611dc08f831d093605d2052cc41093a1c5c61f8b51118602946148b19093a1c5c61f8b510df60f5403184e317922f2c11d84d5154e11a45f0847706061044561811f043a17bc44083030c3e28941de8533152e088c3f687f9172e20a40c7421d844214cc13d8855043902960528c3f00d20c0c2088a25023e2abc49740a580d20c0c0ae812f082211dc08f894515860c3c49785330aa60dbc11080670af215f44a580a507c60f9c22741758c361f1c126817484430c3c24e855306de019c2bc857d014a0f8c1b3421d8bde220438187ed05822d243f881e9912208120c7c75709b5059602c83d506fa267c1dd405980b230d4539885f0aba0a0c61f860d1186220415541299bda053433586690551038675f8ec1044e2d5c10e8355126902ee13c83270ead01662648c43126631042068063187e02bc2bf812903c6012c5d08165031e22042f7871716a22c745868aaf156230b440e8a2502c208841bd80bb110231042068c3f16a2230c031849d025e2064208811f04ee22042f78c41081a30fc5a888c3093a2f8425d88db152e2a0c3d482b911922b44222806700b2038439a82f91306021412681e908bd09de26a844709c6191c57c8aef15ea10ac2b2885510a22e542fd40bb85e22a9417e80610c5e02ec4c1856309aa093427b8b6909be1ba42f9825f04ce2a5c2868c4d0d0e2f5c19582ba844331042068c3f16a2230c1d241e98442084a0b2c8810bde04a4620840d187e2d44461849d06fa33e44d084d707722f8427484eb152e0f8c50682b902ca07943e28043144a1ad426f8abd164a1a1c13b84d082cb22042f7823303d104a64998353031e078c620840d187e2d44461849d08120594030802508ee18bc2b180bb09aa138c4a3896b02522a5c1de85f30b66249c44b8466825330fc46183cd0d9a22042f78c41081a2d4446d89d30a3a0ae435a812888130d4c0c781e31882103461f88c308122f8426b84d508d2))) (q (q (ReplayFast.packedGroup 6 0x376432f88b2972b41a457a906a8903120453f4a91952230ea5c9c3351406392a314c8270c512e1e2eb8b85980e174a51dce5d14752dde4398f731ef52dd655b826308cd2dce19e8c9d06712db621c8c3e933b05541258244931b30d43068a38893b0bac24e898c91672f1445983de84ef30d41268276802f30dc5a888e8802b30ec00b801503c2267255fc3650a2528de17785fc866b0cd45f58abf146e16325b1c26504711a7634e868696bf174c47c4b5598422d4e56f87828a1314242d68fe2969f37642c9858e968b2fac46780aa8e3f174c467850e8bbb019419d4049943a01242ee43f398721c7c1f948c9986e2d4446445779222217c2bb4b3995122c9259bc297054224b2593c58d0ba523262a988c895fb230c5164adf9d56174a055c0ab17d62afc51b8c0694772c447338abf1406392c60341cd986e39242eb81cc9297154c299484987be2f1472585d715be3922356c8c317a2212459d43958d5a0e52317c83b0c5d058e588816290e73e5c57e46b990e61ae2468c8731f01129625286b887db3b2c1f647839d961e0a1d5c3ab1d4517661d58ea480170eac005437f86fe3a8a2d3c37f1d4916461bf800a86930d242d3450f869217621efc3491d410cd61ef8590853f0f7c28740ab866a1642054c0a901560a7a43bc3d1175920ae092894a87eb20ac61d42c7944a0b1a1b1c3f506c51a2e384887710aa21422f8c2eb1475127e16b849e883b054420e42db87d22342008c2db0021124609b84908bc326942f040e3911a17c4071868a845b2d145fc8a69045917a62f487c705e91ad609686b481271edc0494b1b9512258452d4b199436232c28e49ef8d2e0332464cc3710b223221cac6af13de0e52588c3350a1d05966058164960f20344724b058be21a5c3634b0387d60ef24e6c2510f5d272e4e589cd0b352c066f686a71bd52bee53a80c685bf0f5416f83bc9257027c21b41ef83de07e440047e1823e02343f0892a8ecb28943b24af997a22e1213cc23704f2201206fc2eb01bd2bce02380450bf5282e2f78a8914152bbe61c881b0dca17bc3fe4aed96ee310a573cc4303c61352442c579110a1d5238dd06920d62bdc22b8e711ce61c6c3cb8bb3186e1e6c56fc811187109ce11e82730a7d2b4e131842a893f0f544d543ef87de114624f845095a319dc55dc71b0f562c4a55cc7451c912aa60008908954f2a242ca4a93986a01fc0ae4a7f85be11da20ec41d15cd1c4661b812d024a2d442a9871094f330dc5a0838494df0df40214a559ee630ec35c86bd174a129251dc2ef0b8528d610e84aa944f277c61f4a2181de00fc066499d98760fa44ce4a0d81da29fa501cc391cba175c4e449ef89ca2fc2317c8990c5e2db461a449383ae1dc2124c2610491123624684931899279e3e28aaa8b070c0c56142838b06176212dcc350aba217c06082831585001e12d800706b5104e20b84128d731ae47b98f7e8f6b1ed462049db8dce0c322c6c3df0b191f3642d85cb17a21f3230ac1e10e8a2eba308c6150c2225524becbe112f9274e60589c292eb267c4ba49c99cce2faa49ec93d187d20c620c8b2b05491cf643f873c8f1b27b453a883089fb30d429684fc83bb07743c68c369227267c4f648ad9226266a412c12d110e22b45448824938f153c49a45a5910e17bc45a41bd8f1216920c1c183037927165768af3189d088e5a38222938724042e14595910e16524d1c5ef0d1b14b42b9868c8f2f1eac3cb49919622264447d491b9cbe30e461b8e4b1235070e32389390bf2215c0e1499d98760adc52a497d826224fa431cbfb10c625f2474c8e9186d11d62f78a8908e9264e08f811b0bf5263e32186390a25262644085ef0465261602b8338836330e409784a3036118063008c3692db1b4c23744559876106c2518455105525ae20d82b5067923962e388e48ccf084c10b84e30ccd256e42388411655252e61b8b410a9e1c424a3cb5b166e2aca4a2cc3b1ee62a4435e46958d2a2a0c343493d8bf2334c30149358dae1d4248dc811006923ee38b8794894329cc25048e98aba17ea472c68f143e2d5246dcbe109a923562a889de91a32a5c2f78a0488a72d442fa444b88961134229886c919b23a461f41f183e21a140d182fa91931b5c3884397872e30da45ec021004630ec16c841b056a125453148b5900a07943fe48ab986e092c0e142ab8aa60aaa2cecc371572167244bc77908ce246c17d403b85de24042958c3a802300ec008488b8bde2a2444086230d0d1e5e3d18adf03950cce0f188d484a7094c199459d986e1c34413879685e7120416c88b8810f0f44043422b98863104206822b06f6167420982f28b3b188c1158c41081a183461a825102aa167423d847f03c61b84209846104be099c2348c4d00720f2c06280e5077908ae6208c3f0c46183461a8b3f1186186c206888b108a078c11d88ab081a08ac206820d112d08ae278822b09ae2f8449f48ab944a2abc1318c3b0ee22b0c20548978afa24fa445cc41187e310c1be8b3f1186187c206884503c6135c11d8be1127e109411588b490fb0b7c56e486b988607b42f64843883a11a241fca5f16d10a7661f86d716820a72418c9e70db60234061482f986a0934063482b91ca0be2414c9710b2d1ef602c87bd186d20962f7889288930bac22445ed988617b4269481d94e6) (ReplayFast.packedGroup 6 0x2d5c54d8b5e8b732dc417d440792421b3c82486ef20ba1c3c2dc8447080d228e74b871b0ba623e43f388f5127521ee6ec8593050521d656f83ec90b330dc72485d7164d214e23385748fa31f4452e40178d9a005a415c91711ea245c1f687e71722174a1b1ce971cba30e447c879906c520965a0870d1661148e82a86f0891b148c24684768fb73aac7598aa10f7e2d523d5c29f172503d607a8c428f53011c5b547a3968e272a29ccb47158614e2227c8a10f9103de07b844e8f432a245154779888e253232ec87b0cb91d6e15c834a83df07bc17d439987320bea35bc6b70669139e2f184e68b1341f42c44727a0ea160237acc3f17a2230c37a46ab987e2abc35546ef8b021bba08ec11d07c628a2387cbb30b5a299a37ed03f0fed1bd661b89af129625ba377c4870d411bb64cf8c4f0b422f5c0e8449189220bea30ccfc504461ee44eb840f1f72186207ec3d301fa150a36cc41916d9186681f8fc520aa3f342c189d715b61bc4367861881eb03d419946cfa0aa41dc284d05d0a1103d607a8c3e8d6f233c4e446af88b20cc230cc4b30c311a8622c81fa8c4b18944af848a8d133f344588bb682c702ac46781628cf71b0c3dc85c50d4118660fd858908b116e637790728b23254437645839fa63fa22bbcfd10db1145e7e88fe88a231644357400b80161aba259d0ab0de9121e855851688b342ac33d441d811a14421dfc1d7148a0efa204c00f17cd00360068c188093286402443df825a20aa1e7c9010df90d26092812710490c4e2bb8c34858306241a441e783ce1072008c00d0021088e1e78c3a83130cd41ef4175844630da0b7cb470eb5058e0b18bea81eb03d462186ad18760c4c53b416584c61c3a07ac16501ea1cb40ba8c3b17a20624160816f120a2b0c29986cf125d05be26483d10b92075c2f788810e5a1ecc4618b3f17a2310c4ef87531262116467c89a115b2278c54b83eb1126228c0b78409185e157c57444598bde22044618b3f081626244618b3f0b66102c4fc89fb185e224c1a54165858203d4264872d02ea059461d87451886062451983bb08b217bc44084c90e5a1ecc59f8c43077a0eec2e48b03152e269c234861f05160c0c2438533095e21d41a544598b0611a2160cc3b188631040b28745002a12ca0bac7b311862cfc61d816517a2310c17781750e4e1ca4212872d0992220429986b708161d1462085b882eb03d40b28c3b0e8a310430c84c905ce0bbc4618b3f17a2075c1e883ad0ea624c42e4845910161de42058467054626844f187db0fba2ba455882c102e911663a985ef11021ecc4618b3f17a2310c22f84590e1e106457646198992059461d87451882310c2dcc771146d03d60b285b90c46094444085ef15121f040c480f48b7330ec16b8c4302ca1d14620841308d5153628586c48627186460588810f5215343948a64851717bc3444165986e21645a086d70e2e1e845e8831302ca0a2c5e88c371682216436b87170f4216e20b2cc43187630dc0b28a768eaf075c1ea82aa82eb28940ba45c9943e17242168af9134e124a257c1a30f5a1da222cc6d5017617d2189c141062509b6275826d07dd0b3e167856486d30da45ca839910a50e963ab85f4851b41a4835881308b21f0a0e5cc3f074a230c5e88a5f167e14cc1468ad2810f1e8c3d581ca80432abc257401f8042007c00c808718691fc60f087f0832b065460440238046008454848b1827204ec52e44818282050c52e44478032006c548427588ce12020c4c1891885026e04d827483972a040e5418983c6111a0bdc18902f6249a43ac8cb05f61ade05d86b685832fec60182c090a741a4835836911ce2bd434c46a193ae42ac35046fd967e297c3f244978dfa1f0a0a5c497081a052a3b3c7670eea2cc2223c4471881202652f89128e63214c43a88090cb91c460c48ba88b83106428345b98e2214cc2e0848114360902240c5c1134a23f2223cc35090230ec3988419155e2ac4251836d06fa10b41bc837b11862f443d988810e5a121c5128ac307ba0bf42b688c908d22494097863d0c8e22c4223844101762f842dc473195622abc264872d090e2b0c0b5877109260f544ef4481986a2f4459f88c304c624bc08f86cf135e30dc61d874509020dec1bc84690dfe2494398448198761cb456184c90ee2124c1ea88771636277a0a5c14b0901139e34c8686853b302c273428b987e30dc38b8b410dae0a741454b45986e39243d18b8486cb0d945d8467f8cfe3ee23ddce67168915363dd87270a992c6e0b5842494cb29944808b1a96ef2cfc2998b2a946f104c23443cf879e21ca2bdc7a30af523767b288dc935b2f1461046a985d628da203c6a9080d23764688b76851b30fc5e889ad06ca14cc1464577824e04b42bb465f9476397461c8dd9186a370c2c9858f0cbd1426284904890e72fa446e8872969b3a5c5aa489d8ab6227236fc4eb09d2313232dc65b16990d1661b8b5113fe209c1a282fa8ad315a436f4305986a03b4182459f986a167c0658afb008e2da25dccac313bd2ebe3938b2a8bbb019c2ee4bad98862f64026445388a630fa329c08d0ca62bea42ec16110b90fde7b383f6975305ec4964445911a220411c444198821104654844497432a243118b9d910228aa4e6c9cd18692e6e28785d312fe2e42459c4e30bd9197e5e28e731ce2)) (q (ReplayFast.packedGroup 6 0x2bd212dc5ed188108f659b86e30065067614b828f006505960ce8164838f0d0c1ff41af914a25520a4c5e7101a1ffa087c11f0229021e5588bae80b71ca44828b2a800f30ec57a8c35187e06bc6208087000e05241be837906f62cfc02d8413094611a449281e105fa01840e3862e80b73dcc00381af15ea13247f78c35187e415439a84a10bde16b47ae8dc3053e3a5c515837f010e096c57286b31d563acc440860d0b2637646208a7311863ebc59f8c391cba21ec1e3870f07da129456786cf0a161b1402d837d1f8a0b4c0f987b913ae103c375810f01821bec72583631eca3dec11e8f731eba3d947bd8fc50b5a230c7d78e97081a40fc5698adb09c6236c41e89571696162c3cb8bd3080d08f683e861917c61f443cb405b910218341e387230e6a12842f78a7311862cfc2f685ff09c623fc5618599096a098c373805a838f29cc46182d3110218342f786950e6a128459f88ff1586260c617824b0592119c42982fb0e9a043c2718bc9179602345e3820f023e14fc55582a915d613ec0988a95189e263c32681b7102e071a0a4c735094217bc440860d14e6230c59f85ed0bfe138c47f89051586166425a892f04c60834164805a821f29cc46182d30e461c8439a88ff1586260c617824b0c0a214c087874c80b7119c42982fb061a278c27d8a010c721a1a003cc35187e021c0d78c4115ea001c00a805a800f3d746e1829f1d2e28ac1bf87ab09ca1acc7558e9f1d6606bc61c887f0e4239747b98c35187e021c6208af514e63ebc39a85ad0942001c61a8c3f15ea06bc39a83e9188229cc46182ef12022b0c1818c2f0f022b6423482d300ba213411e400781821d4c725858d1056129456786cf0a16052459f8b6b0aa2230c37d8a730ea6128461c83e9081a0bac230852f06fa2a8c16988b915a611fc2718bc909aa13ac3158bcb16c2001c175849507d212ac531805d087a079c234462b98722cfc315827312cd18ae45b82fb0bba0a44373834a8a5f230c59f823b0a5d052683e89d31fde41542ff837d1f8a07cc81f867a80b7104c59f8735094205245b585ff0ac20dec23481e1124a016a0a4c73500ca0fa453988c305de2404561818f15b230bc0a4805b05a6158411e45ff91862cfc2f684e30a5f098c29784b4847b22dc30b4177847a05da2ccca1f15d1147e4f184e314dd0d8e47c87e706c511be40d87f487f71e14369870908dd0ab63c2896c821f047c08741af810e30fc61a824b167e1b04620804d0bda138c4618a73055a098c0d742ad9daa021c28f81471882013412586c102aa30d45398c3f118617b427182ad035f06bc25042ad8b5a3a5c6e187ab1d3e3aac759829f14563d741fd837f09ca2fc42528faf0a1630fc46185ed09c641f461d8e5d18722cfc61a85f91ee62b3c46486c50a5e0bbc48087811fde1c3c43d87db055906be4d281ae8a5f29cc4618b3f0ea624c423382a3129e278a28fc4b7010d12865398aaf15620bdc56188d4859304f40bd852e84b730d42c98dd91b863a7c0b1865e842b392c0c48e970fb6246a0d2ca890e95021e61b8c3f186a021c24d86cd04b5021e61a8087188230fc61b8b510aba2bd44618a730942249c30485490b321b3447482150bfe18ac33281a518722a3c23389e30a26138c1be85ec810f30dc61f8c35010e217c32040879eba370c14f8e9714560dfc724833509ca1acc61f8c3716a230d42ae8ed517e2129457a8faf14e614042858f731fde3f142d686c3010e30d461b8c3f1876310406082ef14e61574320886710e22d444618927120a103424a8b1d16462c5429382c906f60de448484bc8593230c5a885ed099e08ec1e68be104c617e436685ef0e72147c16484250b420ac2043d07d1636376437985930a4e021c7b28f7b0c32196c576870d1cbd2c6e61a8c37187e30ec06082ef14e615742808fc51eba370c14f8e9714560dfc724833509ca1acc76a8bf1094a3ebc28585ad0d863fbc7b98e9f0f022b7c61c8e5d0bae16347558c2116aa174c156c2ad0c312bd6620804c95db392461b865b17c6397c5478a5c8c8330d461b855d16a212845398641171e30d453988c3186e2d442ae864111d216fc366897895d3171c4f14ad19d2e3924755850f186e2b445f6495185d6254256fc37906f624345b1457b986a183442f8a9e810f370c3e4897f1d2e370c72483351d3e30dc5aa857b0282021a2bdce971b86392419a8e9f186e30d43e4857b16a9115600c801b08a9093e123824e95370bdc4c186e7064d2a0682a8ada94cf092c0a3819a92d730ec4b582f88a97152c61d4a65828e0b5c030883a8f933a5c72483351d3e30dc160838f0f91263616b82e1031d252e61a860d129626323e4caa111ea3a5c5aa8aa10fce021a3cbce9717c623642238b130b151e0e30787c88cb72f8c32d802309021e5c5f644a191fe1282156cf730f06205415648219d7e3b042d5895710420e42519ce97184221d2515c37f0a2128a603386608d9f088c3678be880d701ac0c849cb83c601324d3c5e509e925be1f183bc92bf310c0f185ec92a3059c0b4818e929b3aac42c867692970d4c5b7424f849e0d1a467c70d10ce1e1c0ba48c997d221cc011844716ae2a8242cce5d10b230e243dcdc310f630d2387cdc3169e30d2377ce970f563a7c72e8c39186e392c2c687da8d9f3a5c01184470902) (ReplayFast.packedGroup 6 0x10ce61a87828847267c5448a610c1e222c39a82a7185e14b2204c38f058221d43cc891687f7245c3df8874879f22044c8439b8b8a275c1cd433188061bc414183310793116437e830882eb3a5c0ba87c887372b6c2c882e105a61aba1c8cadb06cf0b4c22c43659f9a160c4eb8adb0a460a0c0fd84590612142218bca3b16221eea184d0770b110bce83b858085c341d424342d3a0ea162215bcf6711a10a7683e84fe850741f4259426da0fa1612122c50b0aed06260c48ae4815b02b461a41ad911a06b4514417582ea1f6a10acb9b0c55077e10a8c3682df05bc61b415f97f2057a0eec87f0d7d07365338c36837b217c1fd41b1881a1b620c7c71f05050036007800c80133004004418396e630ea0bac163109100265b0800882bf29a459e85f6802b00540a2cc4301b731044e5403795621b9c4f3402f8b7a267c5308c3710d2172c5e88639168205444e085330eda2e6417b86cb0921005661f8c4318760fa400382d701b600f461a8b6f005e005461b8869188200dc61c870d0735036e0038c3b05ae0fa400a8c35005e310c5b7803d187e30dc38b85cb17a21f343818557084500f64cf8ad8802b001c6208c43007a00bc61a80071876310c06d83e905ae005461c8b6f15b230fc61a885b0b962f443e6815116ba18445be401581b630ec6218c41000e128c032801505c22634097814504ca07b408a8183048905465e88b5881b700bc61a85cd18722ed4621407d8b560e44589402f9b860a7c74b837f0b5a3f140038c3b0b623dcc7d78c4318820d741f482d701b601f47f7815f00fa001c61d82d707d231040178c3f188600f40a88cdf15b2063a0afcc371c92073438685d71d3e13940d88c3f186e2d043868c350aba2a3c539802f17f6300c39a866b10be14bc0af81210aea16e40ba8ac3179213344c3881c83633b5401b81e30f02307c1ca8bf11cba0dec18583190d7a1634255850b16aa017436186ff0362236430c907d092a254423b41b1986e30fc61a81b10ae203a438341b19d2e370c589894c831f30d439a800718760b5c1f48c4318820ef418584ab00ce017435a818f0a660c0c2a2834b04ba162a0afc0071876310c1be82d70f0101f606d8007188200bc61f8c43186a302c5fc8c0119ee29340f18a6d007a30dc5a0899f14c209f4467855d103a2a3c1c885b908ce0a4428e403d83c630ec16b8257096e1d7c01e814f04c209ac2348c450bda0f2426e8347137e16d45318483056e0ad45fa807d0a6a11340ea84b881b7001c61d82d707d200bc6218c411872019400a84ab006e302c0d8403783c60772017c00718760b5c1f48c3516de00dc0af8c370e1a310c0f18c3f1882036c3c08c1f0cbe2b641bc81bd081a12544a88477097a0c5c2b88b8d005e2d740ef84e306ce13520decc431876001c16b80db0f020fa460f8fef186a31041ae8dc3053e3a5c1bf803702be07342728e9f186e175c3868e4903c628ac61f85ad1f8a3dcc7d7907d00420c2c255806700ca017472e84690b1a0c0c519840114aa142c361826d1daa2d5430c88d91d56216433b8b130a9206f2136c7350d6a0bda06dc00718760b5c1f48c3516de30fc0af8c3700c62d0401b870d1886078c620899f01b6103424a88c31202233c2ae881d05a62a3c1a688b714c6017415b826d09c608ec26a837b08d210f4484863d097a047c4ec426d84fa267c095885312ca00241c840db800e30ec16b83e9187e30d40af8c3700c600dc3868c4104fa2404467881d0b86008406d82c31562184c236836483bb30ec16b83e904da01943328adf095617b426e824e82bf001c621825718760b5c1f48c41176a092c01b81e302be1e043628c1f0cbe0de41bd8417029e2fd439087770492220412284090b6a09ac09889bf068e120c2558a6300ce10cc33081dd0971036e61d8007186a154439b80db079d057e0038c3b05ae0fa461a8b6f1886095c01e803703c630fc62081590ebe12dc130826b01d2053c2558469068e13742f641598bde183c4438a89133e1cd414e8303185e11a42f684e313821a345ae415198760b5c20682f302b205440c740379882310c61c8bb504ca078c61d8065094609b400383e905ae005401b81b10f2a08e411f8adf02be093c26e886a83630b5c61c826500ca1e0460f837b061224340d884988f2b30dc61a874b8e2e1cd414e88810f8a1e5239cc40d0f791c6648a8a61091616fc55f43df98721c3436989690f0a1afc53c410f85fa0f7c08784688bff17fc17b470f881a0e02379cbd1135221ba371c46717a227044c788968d8b00f40c746b7884a2444609439b986e2d045e8839a8a7b18045ae41d99ce239cc0ec853c8cf730dc335885f0e120ab44294241938209021cdc5cb07362e0c211465f85ae0f244b7465b84463dca0decc350aae2a7c2b981bd0e0e193607484aa8c5f3a5c61c8dc3053e397c35b8e9f1bb21c3c31746418af2165231ccc3710d218e20b1c1630f550e0616c838089fb30d4834906b1026239c57b855709f918e638c89bc800f310c0f180068c5730e472f862a867f0ae419f450f9b8630d46ec85930a1d18be5a688110f9118ae4088b268bff1b9c28d458b8572298a003c007188514be61b86cd0935101e4658032847b08f417d41bd8d2226540de43ff83123aca164cb4308cd0a5e4088c36800f30fc61a80070d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x158c15b8bed00831c742e58955084a0542006cc35002a00bc44383c7186e310c0ba837d001a2f4458381e30496270417d87cd0d81003600a8c35188605d47e2837d06f20dec0068fef005e221c1e38dc3053e164c6ec81630b4e392c0c4838f186e3dcc0038c3b05ae16b47d785b10a2241546208e970582056476a8735049625c40e988e70812100452a8069207e1714375828303f611641698adb13ae1ee45f48223159e1c8c0208067107611a42098eab031e0d8a020c2d707d62c0c5e1830b062a0c640c98041023e0d0401b875a82b33a5c00a8c351f8a00347f7802f110e0f1c6e1829f0b2637640b185a71c9606241c78f730b5a3ebc0038c3b0b6241545f881df072a295411180690f720adc4eb815903cb103c375828303f61164169903f15b5074e09f814106a62dbc2dc4175986a05d459d8c35002a00bc44383c71876001c16b800d02ea074c4738fef1b860a7c2c98dd902c6169c7258189186e3dcc2d68faf0a22310c82a8c411d2e0b04204840114aa078c2f6903f1f8a138c03489c10b8a255c375828303f611641698adb13ae1ee411188f91d56143a0e9c13f02820d4c2dc81c794ea0f0a0dbca1b13ee27e426341838e6a14cc2f684e316ba30bc17b894111762874483826282eb00340178887000e30ec4d289a102ea25540c141759882310c0f185ed09c6005461a903f186e092c61d802f000e0b5c0068fc519f23fbc44383c71b860a7c2c98dd902c6169c7258189071e16b47d7851120aa3a5c0db84250606168c1a988e70812100452a80690b8a1bac14181fb08b20b4c56d89d70f72196c0ba8ed5006e0eec4dd88c305fe0c6c18a811f13c622ac2bf877f011a397417882170c6600d40368b90836f30ec0178007001a221c0c1c57907d6168a0acc00705ae30d400a85931bb231046e1871b11ce2ecc5f6835308aa3972006cc35002a00bc44383c714c2267c0d28349154e07cc0338183186a00bc7e28a61186e310c620800703c606dc1bd837912e200340ac8bf4836f16b47d78dc3053e30d400a85931bb2058c2d38e4b031214440178c371d2e10242008a5500d2310c0f1899f071e3dcc0038c3b0b62415462085ed207e138c4e0842316963b540ef82230f720fe4375828303f611641698adb080a3f345db8bbf17da1e0c2198e5c8307024c3798954805f00bc61f40f9959e2fa43dc83f90dd60a0c0fd845905a62b6c4eb84051fde3f346058bb71daa2f3a017ce5f18723ebc0038c3b0b62370c14f8c35002a164c6ec81630b4e14446219055036e30dc72481890b5a3f1407c8ed503c62fc4200802f1fde19941238f7314aa01a40e9837d1d56060c1ff85af17a22c1c55089c1038e0ada0e9cfef1b860a7c61a80150b2637640b185a703122fc472f8c39000e16c46219055188217b42d1877109ba081c1f389bf0c5e074c0ddcbed056d060e6e1829f186a00542c98dd902c6169c724818917e214442008a5500d23dcc72f90550c5e2b4415b402f9b860a7c61a80150b2637640b185a7036e39240c4851101f23b545f88401186e310c0f18fc50b5a079472f8c391f5e001c61d85b120aa183c5268a6117f230040178a391d2e18bc35c8069207e199412c84fd1ee6088c3dc83f90dd60a0c0fd845905a62b6c2028fcd176e2efc1e08e711ce6177c1a1827d065206ea087c1e305ae17bc1bd8379076a24343328239088a099c59c824f095503e661a85ef036e30dc5a081e5187230ec6218c41000e183466f8c0317f6217c2bd88470306106420b8ca9082a10441bd837d021e11a424c83c90ac22ab45e48ced09de11942fd80f910f2119c3668ad5059a0b1435b8505050e2cca208c0071876005461a82d7186e22044a58c4319be078c2bd8bfb1806302c2f78b4113d2168c54b844d118224e45788aeb0821113607c82fb0a9e30bc21283c8830707944238c35187606dc61b885f19be302c5a08c39188631040c1837d021e0f2461a8c43187206dc61b8b4103ca302c61d884703060df42bd860d0bde22040f1800705ae310425184e311b614344c483bd08ce0c2c15843c9986e15ec0038c3505ae17bc5a089c1079203e45b7864305b50f2639a853316ba30bc13188bb0d6d060e6208c351886183444081e30eee001c61d82d70bde128c26b823b12be26ec2d1857d09d6137c54b82db0a1a26245928a170a5a33e415c88c10ad6060c4f1811f0dae02bc1278b66836f30e462183c9000e30d46218c3903ca10cc2f78c3b188206da1e4c147096d0ade15b8be90f72275c2078bbf176e3f3449083c88867302c214c147096e310a1e4c4030de20a0c1e481fa83cb30fc61a842903ca3b5461d8433000e3f147f785b11ee61ab46e1829f186a00542c98dd902c6169c72481890a222fc420085ad1cbe3ebc82a862f0d7201a411187b913ae103c19889211f9a2edc5688bbe83cb30d42148c371882310c44087350e2e23ec3e281e5158606c20f2c433186a10a461b8c411876310c39a888111f61f1438b885f187217bc30681e5021e008417b41e59882001c61c84a30ee2168c0f28a97142e2c9415c830b030510c65db8364885310cc61c81470bde310c25b8c3b188631040038c35036f183461c8a65082611a40f185ed09ba095c0a384a31102168c32f86e1152e0f9c12f821f164a07041a38483097206dc2148431099d) (q (ReplayFast.packedGroup 6 0x2041ba8b0501990346040837501a2033212ccc390f122d0a050c4170141093e2e28faf04462efc218424b8832155461f42479872221c4b482c8848b3ebc46e8241048a0e6a120cfaf11ba20547d787b90a2e1a2426c4239980e071a0e2c1c5186d043e46e87b913ae2b6c378828303f6116416983090e361fdc49085d3021d08b6034876f0b8a2a8406fc8150cb61ee406f41c58ab6071208bc3c1022d081e44e8c3683e7163c0f941fd9bb239246038b4503e737642e98497031d043e33b810e80170eac00541df8bb2002a0e3c9ad16a5008e011844716ad018e5fc8062834b302c1e7418993ae06220cec4e30b3106262078330805300a461c41838d1e269a0acc3f70cfd045e490810f87ee19fc7e640df93ae2b6c378828303f61164169830917661de43fb400d9fde275c7e2800c8143053c08b4041943a28644b28bc08063286c0ce86da802b30dc413871505f5003656d8fcd05a6248413687f703f641c414e4007988631044e58c3f187600346208c43081a001c1c08c37186a2d04020801510d21b5c0c184b0802b30d46208031188600342068c3b000e0e0402081e30eee125400a860d0142059c0b48469186e1c344618a73081a078c021823b0ee205642cc85d1138218a2050c65f14fe028418c80df0a5100566208031188600342068c3b000e0e0461b8c350b5a3ebc7e280150082370c14f85931bb2058c2d38e49031214442eb8e9705820e3c43a840114aa01a47b9810f1cba00d411187b91fde275c2078887078e16c482a81a5008230ec0068c41188610340038381186e1c3461a8015110e00c41e381e316820b6439a86011296119c17d81c706fa08b44e0853309c6081c46d8406838f30d439a870d0bde001c11d85a313822a5c4d0853702a1069676a83c1177e2edc7e6892108061bc42ae8a730a4e239c17081fb08b21c9c83886fc830730dc2ab854f10d21c745c684250dc505462998206808331040188c43001a103461d800703c61ddc16c8c390081043e62180311882003420681e30eee001c61d82d90083217423c802f0f7a05845c4847d0cbe3132018cc411886272c61f8c4118760034621840d000e0e0461b8b41133e30d400a860f00822a9c0338887078e2a242f782d9092a00c4386837b06f20ed448484bd066e27fc15c8a7a812741c41794041951217bc006800718763104621840d187230d430782d90e72058442e847d08f200bc0f187771712043c1a38c4d0afa0f8c19f8a16801b310462189cb001900be13384eb07ce1142006cc3f005e310c61a800d0e1a2d04049860d03c601041bd837906fa2fd40a88bd10dae2c1c4e08a9882a316b461d80931f8a3ebc6e1829f186a00542c98dd902c6169c006860d1886078c020837906f62fd472481890a223b545f88401005e2954034838f0c1e3fbc38685d71ee6001c2d8905518823a5c3e482b717da39744868665097a3aac2b8818f0cee3afc58981fd022a1fc2020cc350126182c304800718760b5c01789bb008200bc00a8c35110e024c0038c3b05ae183c1dc8a970d3615cc621860d03c631042f684e3207e26ec7e28fef1daa3dcc2d68faf0b62071c0f989c112ae060a049c00d168230d4017870d002a221c62183c702a20df40d28bd1012621a458389c1104e24d42a789550a6622ec0ef41a584723b540d28fef002a30d40a88fc5005e221c1e38f730b5a3ebc0038c3b0b62370c14f85931bb2058c2d390551d2e13941ca8bf10d7a01a41208c3518860df400a8887078e001c61d82d703a5090647382411886054411c81e304961b02120c7c904461ee44eb81e48473310c0a8837d186a00540178887078e003442f82390b962f4436b8240847330d400a802f110e0f1c0038c3b05ae00344a58735188605441be870d045a14cc1038137037a30c41a5422d986a217c62181e306fa005444383c70bde1a545a0870d000e30ec16b8c4105fa15e42a7853708d20fac4f88a95132604545b7883906262d7404684e317922f2c107824b0f3d081e4c185fe83bf12b436d41a5988605441be8015186a0de41bd802f110e0f1c2f78695001a2d04386800718760b5c62081a50d8e002455383b503c61a4c03384ab069a077c605874a83bf2fd40ef8bc917961c4c2668b5b128e1954563838483bf00245308b41045a27045ae86ed104e27140c9cb5b0ca9054661a8015005e221c1e3800d16821c347b98007187616b47d785b1188631040188fef02a2239c0c981c7986a00bc0068c431882078c2f684e302b1064e0f185ed207e3f1427189c1104e255c17d86d30d56064c76a8183012621a44e3895483271b4c5a0873510be30bc54287508307370c14f8c35002a164c6ec81630b4e3a5c2729055072a2fc435e80690b8a1bac14181fb08b20b4c56d89d70f72088c55081759d561dba0acc9a516821c8c46183930849054600382d7186a28e41a981c6806330d400a8887078e17bc34a8b410e1a310c6208a61133e069436383490012078c34985ed0306138c11689c116ba271441386e50da618ec1c2803108522d6c1ef400d8b5a30ec0068fc51f5e370c14f8c35002a164c6ec81630b4e392c0c485110c1a3b545f88401005e2954034860f1fde001c32f860b0c1230dc7b982d70b62310c82a8c4104ae12dc0f1824b028e1b0472e83b9137617b41f384dd03b2) (ReplayFast.packedGroup 6 0x7b431e821d0262177419c41dd967e230c3b48931008e03741bb414f8ed21bec02388e0817b0b14491851280bb0dec02e81e11875017605e846906f60de40ee8c37029e2d1c61d83e900ba17cc4ac804716d230fa0eec469113630ea05ec2ef08d2007c74b86e904ca397400583ab1d5609ac130836d0b5a3f147d7837b06f2078c0a78f5d120233cc01d8c3b1ee63fbc5528a7507ae0ea4463805d186e39244ac8383008e02f45018dc509ca1dbc42c86b307da29540348c4120aa150c25580e111f2088c3dc89d7081e1bac61f903f11862b6c170892703f60d6c22c846105a5053e1f08c3a804b30fc0128153029e11a461d81e303ba0bbc11d828f08d2001c0f181dd04a20bbc1ea846b09a2290c52b87f901420bec233829300650a3e48088c309260ee44f68a9708ce15cc57081958bde1a0a012cc3b004a06542b980070d62078c0ee8a7507aa241447f8c3f11862b843aa82f2832b30fc00386b103c607743a1825105de132448288ff11860eec1de8a97051e33cc47f89050ae6001c35884e3032a06143428891161626e42f584f1041a2b0a147c28f05e7276c512428f83d22b9a012c2ef000e1ac401881e303ba119c019828705e6119c019800705de0c3c148828f000a007c0f1825114ea0f544f582930c2e02342718047126e26c404c80cb00e608ec17c802508d10c3e1878a57077a2a5c35d430f88ce00cc148828f000e0944177831308ce00cc14782ef011a27ac52183bd061d0c4e0ae80ad0c2e17cc187ca9704090bce17d87f9152e292c1de890514ea1ac461f85130b7607e454d41958ae6186c5128533060613c423486cd041a00e4475879b032900c60f181dd0c1a0f1c61f8c3b08ce00cc0e982fb0062230414884e315ce07a423a8a9716de0ef428983d50c9e185a110c4190c05042e051810b021a3132070c22106a2038211cc0ab187239742eb8238852f09b414b887485b3075c1e8825485ab297c12a429d9bb23a5c0e38aa10b1e0d7c187426d9d2e245c55d887484ab30fc4618ad2847f0cd43b7801f1d2d01ae61b8255007e01ac4704187808e30dc12a8187145d07260e48b01151a2714575814c840f13cc1cf41ed810a03b4063409d813a24aa049c92115b6164404941cb9cba09b461c4187990e0642049c2e10fee024a0c2cc390ae606143aa409381261a820b5c4051f8a3f320b2c6eb02b32b6c14182d30d41051637587b90506275c1c881fa81eb2efc0ac8ba5176d02063d88b3f118624b438881990cc1007e6208c43003e020426480f51872061c1be8c3b028a30fc5e8820702ca1c3c614816a82cb05141288c43003e0df41b680f5187202040c38c3f17a22cfc461842d040e1cb40d7893d0e3a2b0c11f84f1023e26bc1bc837b12e2072c390816514e20a740238039125a07b423486ff12861ec214ec13d0d5a230c59f8bd118721bdc3c68c0f14622c5c3cd873112c908fe23382fb11fa1e3415182c5008a1da20d7c8c30e422ac4557853315862894163856d05a905ae621801f06da230c59f80810e5a0df40e5814504a203d461c80450b9e1e343a48467123a0284427861f133502862b983c7035e1d5200fcc3b01421dc41ea801f187e2cfc5e8849301ea30e404085c9030e1c74103842519f2241457c874f05f61f8c454414980d20b62050c081003e072c07a8c390e4205ac0a2401f988230ec6218a771202020407a8c390b9a1ecc60583d10e4205141288c3f167e1c74418823f1482294c14e877305da0b9c2838be1030e258417981490ade007c46f82fb000a22fc17c8bd50142107a14ecc3b188629dc1e880f5187226ac179423f987630fc620823f05da0b9c5d6423f9876310c53b89010102302c07a8c390e422cfc41883d10396229c4d58a971742061c3118205053a15f20e5c0f5187221fc04041af8d461f02068c8931771020662181e31886051412886c10396310c0a282510d8208fc2cb8673187e2f4461d80f518720f4453b8a5f1202230c59f8bd5188217b41c58389018615fc2de882901a20d240d78080839730fc5e880f5187217bc62081cb0daa202c37283d90b49072e61d814501ea30e43a181dd02d61dc41ea8c3f0b92124c59f88c30e3a2f446218207134a33e456189e30ea6059417d84191152133c3ec87dd08bd05ae61f86ad167e230c5e8825101ea30e44cf8a5f12021cac5ea808d0b9e2734205883f03961b54372816b106e17d2185c2c90ea90a760f18c42835f30fc59f8533035d0206621836d187e22cc07a8c39028a07743a18b3f187629dc480800907a20d24179808109a20c2c0f487a1040a141c2e08bd706c2251c5228bf909ce2332103c0f518721c7443b4145986e051407a8c390f0a081c5a386d10aa60a74372880b110e0c9a14ecc3f0f6e1f5c5cc8533114909d612e85dc840f30dc5a383f0828b051407a8c39186e2d1c1038467053a310c61d8c3f0e3a1b5c2e488c317a224bc2ce85f504ea14cc2b58aeb15e20a8c56186f50aa61d5c3f288650ee215941be8bdf00650a760a280f5187230dc386899f053a30fa185c61d14b222b217fc4670d3e1682179c349136e26cc4aa8c3e85b3245c07c42d5808e119c3c642cd88960e1a164c69907310b16046864f01590a7636b8b5114be230c0e2848884db30dc7248b8681030b54022825107b6053c0a989710842))) (q (q (ReplayFast.packedGroup 6 0x9c506837b005a00ac62083e90956106c04c808d064630fc1ae83d3183e0de44b88157121a2424233801900b9003e28e8a3f0a250026620800306f20dec1b6837d0012003c1da83b700ea11c4446826104d630fc04084e309be137425d8971186e243461c8b4102ae30ec00d834714c2018c4e084ab0eda209c03380150cc62e0c328886712ca144a040c01f049a01d4238800f076e0ed400483d50006078c107809900ee11a406e8027019901d661f8075001e0de41bd8003076e0ed40048971186e055c00f81e3049a2d0461d8081001e0de41bd8003121a30e461d8971186e2d0411a800906da0df427184df09760fbc00d8a610cd614f2040c20f023e01dc052846901da00ac5cf4075801e0de41bd8003046a00244868c3912e20db41be801f03c609341918099187e138c26f84bb18760fbc00d8a610cd62d7200dc24d0d4a23cc04182cc801f30a461d4009803e0de41bd8003121a078c007801b010a30fc1e98971186e24245a08323011a0f540ab836d06fa30ec1f482d7183e017400c84670a26002451f825d0a3a0ae40488097066e12ec0158437023211a200ccc0b18720db41be801880bb0de41bd8003121225c461b890d18720f5461d8c1f20aa16c416b83e91ee6007c527891f06463a5c72e83ab1c920e0c2eb89c909ca055c1b685ad1f8a3ebc1be8ed5072a2fc475586bd0ede01a455082230f7217cc2898a1b08ce01d452c8a4d00ba19dc07a816b03c901d600c8c3880bb30e442c89a31b89006661b8b41038a1cac56489c2801f2ffc04283d506f20dec001890d12e230dc484801908e212a40468c3910fe055c1b6837d001d0066001837906f625c461b8157121224341b6837d111a03ac042808d07aa003e03a83bd187230ec1ae854b08360974255896900ce198c3c484670012144c61f4009948a290c596400386f6078c37486b104ca30e402e8303001e310437f8819000600641ea87210102002431e8c3f023e30ec1ae83e9183e302c06e80a5011a021429a854b117a0974594848b0f8e189206ecc3b01ae03b45cf40a587aa09342928af30199002600c83d500060dec02e800f18821bfc374826b04c20db41be81e3049a0294098805d18821ba41328c390d62006439083d50006078c126835d020e0934374826500ba31040f1837b001e1bfc40c8003003230e41ea836d06fa053c3c487850f0e1e2c0b78a97077a002451f8a7d187630fc38980dd083505be12686b10dd2099402e8c4103c60dec00786ff1032006461c83d506060db43c4878508ce30ec60f841b187e302c3118a3d0e3225d20a7cc390d621c841ea88191876106c61f808501da28342928047008a1962083c10706f6003c37f8819187222341b6837d152e0ef40048a3f14fa30ec61f84ab00ce17740d6883904ba2d6c3c4878707ea1c4c06e4107820e06b40da40a5986e0e5c0228257187e120c3bb886d189a238406683e516f629840468513014a30ea083c13118821ba41328c390d621c84001888d06fa1e243c284670a3a0ae402bcc3b14c60fa402b40dd96ba28f2040c857072e01d65a08c3e80330064001837b00ba003c62086ff0dd2099461c826b04c21ac41b6837d03c6093461d83e90e8617cc61f88c3167e1ddc040807509c6137c47189e5020e1ddc4618c3b03fe037430b835b0c99041e1a0833706b6035c0a7892680eb007c35886e904c231040018c3b04ca30e40f1874306f6017400786ff049a223400c83e9187e2cfc3bb808106fa236c573816f003e0dec02e800f18821bfc358800318760db412681e30dd2223400c83e904ca30e43a18c3f15ce236c1308b3f0eee020446185f3103209ac1be80d703520c94128808500e224dc08f8075093611040f6890f020e2e8a128c2f9043a0d441a78931189a0f5c01d41a9803e09340f18c3f118630ec1818c3914c60ae40ff843d11e202140388b65136a047c61b81c515de166c233874d069606a4158416f866e0ae40ff843d010a01c45b289b5023e07140198aef08cd053e02380e98c9e032a06ec0470c9e0c12040c25d092a1564552852b07ae16d202bc2750955006600181e300ba0dec0078c410dfe2064374826b04c200643bb8c3b07d2015c255821d06aa0d6462684df07ae094c1de803b10ae2bf461f400398760b5c37481e3188201741d983ad05de0dec00786ff10320934040825d187e000c15a80dd167e07744618c3b029e087407483388007093417783ad18760b5c61f8c41167e0774461808104ba0ecc0f1805d06f6003c37f8819086a053c17c816f188230ec16b8c3f167e230c3748265187202045b08b5b03c61d0c1d682ef06f6017400786ff0d620df4126800304a22d9401f8a21087a0ddc5d584d484a3230c61b80c1105e23840238a8f1252119c5388a6b156e2f24266891883bb28343d481ec82df30ec10e898505f1020661f8c3b05ae1ba41328c3903c631043a182eb0d6201741d983ad05de0dec00786ff103209ac446836d06fa093459488c3167e211c427883516661fa404088c310320ad421a814f118609342a08467017a2dac4c9882f0c7a2adc21e8b8081030774247825101020a640b7425188ce094421d84d509c60cbc47e86530855094659f8b650c7a30dc3858553058a257429941dd98762cfc1328c390e86223412681dd0a82119c05e8b6b1326) (ReplayFast.packedGroup 6 0x9ac0aa824900060f141f28033881a010c23084df091900b6001801b893e30ea007c7250e121ac2005ca7315f5002650d846f0642119a001cc3f06da0024461800f003e0de41bd8003121a30e45278f731d2e39741d589711c920e0c61b85d7139213940058f5d0d6624245a381570b5a3f147d7837d03c609346209055003600b42718bcb179240fc0198c3b07d23dcc74b8e5d075639241c18c39186e175c4e484e500163d743598b470276050c191881310722a3c00a8067008e3714182858d06d625144d6826d00d22b3c5f487b907f21bac14181fb08b20b4c56d89d71fde0edc4808a35145900ce52e86bd00d200cc09e81c50ab60d143668ac915aa1f84835805d1d2e39741d58e49070630e461b85d7139213945f88ed5106a17a429c405d959e2fa43dc83f90dd60a0c0fd845905a62b6c4eb80811fdd00ce1b68faf1f8a16b47b98e971cba0eac7248383187230dc2eb89c909ca002c7ae86b314ba1af40348c3b07d22d1c1be88e708ce00ec7f785c50dd60a0c0fd845905a62b6c4eb87b917d22b3c5f88ed50bde00cc50882b9150619bc33c867d152a1334447825d16b601745458c4f00ee197440b82108103240441f403b92020242016d05506da0024007837906f6000c4868c39149e30ec7b98971186e3d7448481571f8a0df412680eb1fde007c61c8e5d005a2b3c4618c37168e093481f80b114ba0374131402d9d2e0eac7248383186e175c4e484e50101006e82a800f003e0de41bd8003121a30e45278f73187600247ae8e971cba0eac4b88e49070630dc2eb89c909ca055c4848fc506da0df40f1824d207e006c20c88db09c603740758fef01620204567401b803e40fc82a836d0012003c7b9837906f6000c4848971186e2d1c7ae8e97121a39741d58e49070630e42eb89c909ca3f147d7837d0132310400f81e3207e41540078f7318763a5c1bc837b0006243472e83ab12e239241c18c39186e175c4e484e5001600247ae86b312120db42d68fc51f5e093427188db01121bfc17e802701de006c4e987351fde3714182858d06d624ec4d6826d0d7a2b3c0348be90b8a051200dc00306f6007c0f184e311b600b46208c3b07d21bfc01584ab004e00241b685f3179640fc5ef9055001e3dcc74b8379121a39741d589711c920e0c61c8c370bae2724272800b1eba1acc0ab89090b5a3f147d7824d1daa11c45f8826104d63aac52a876f00d2006c01d890107960f5c7f7854301c20064550813b116203e4122401b91862d1c7ae875301821f2c59588e7060a262c410801a81df30ec1f48f73186e2d1c7ae815706da16b47e28faf01de230c1be813711fe195c2a282b904ba0172077c2f702a21b9c3668ed50a3607145f88eab0fd6239c52a876f1d8201a400c8fef075e24044e181dd003502663e98a5d00ea3fbc04b8be9159e2fc476a867b1b8a163404c408197e203bc76a8081135903be74b83ab1c920e0c61b85d7139213945f8887501023b52075c8c3168e0ebc4808949104620fa06ecc37168e30e4458848106d6297400a808501da25a4585859e81633ebc5f48096810302042c64099935a09b204bcfaf0b5a007c74b8e5d075639241c18c39186e175c4e484e500161acc35e80690f720fe44eb836515b62edc3788815050607ec22c82d3127623d4755876f187223e45508ed510b2020633d8dc480eb240416a401b86d603e200ccf731daa2fc47558a550459003e00f837906f6000c4868c3918760fa47b98e971cba0eac4b88e49070630dc2eb89c909ca002c0048f5d0d66055c484836d0b5a3f147d7837d03c6093409f8139062205043f38a1f001e0bbc482803b11fe24042f98fef187e230c2dc85b30a26132c6e284e3011a2b0c29981510b1a02643738ed5135a09b44a28a910a362d4c7558069102a09045db89d720aa3f3403a400f86da287c188813f18760fa47b9801f1d2e0de41bd8003121a39741d589711c920e0c61c8c370bae2724272800b00123d743598909168e16b47e28faf06fa078c1268c4120aa003c12e808117c230fc81f80c11b8a16344d6826d14aa2b3c03480911fde171400c808d0b3e03bc1e986eb050607ec22c82d315b6275c3dc8be9119225ec39f8ed5013208d41f7832e803323f428984e30be600b446d400f8bce0db450f81411872293c5a3815706fa2cbc596824b001e011c2a98019142223c41748289074e0ff4560867d0cc60cec3c3878b0dce0bdc24285bb084e006c289400f98821ddc2f3836d143e050461c8a4f18762d1c0ab837d0ed2003c62083e906da0dec1be84e309be12ec51388fd0be6023432981e101e203cc04180770b6a0e1c10b80b108b5003e46d8a1111e20abc14483a707fa2b04174800f0cfa076a007ca1f187219e433e853b0cc60dbc242878b05ee230c389800e8123230c1d78a5f107e0b144f540818bce287c61d83e906fa284447882b900ba02240418077087e12ec1078437011a207c337860680eb103c4908c3f031240fc565810e80bb30ec1bd846903c200ac19b401b94d61c4a00cc8db09c630fc461878c801f073c2f040098012310461f83d5003e0934001808908d2009c506802b06f600b425f841906f225c461b890906fa0db40f18c3b07d2307c25584db0836097404c8337011a0ae4007801f03c6002425f824d18760f54001808908d2)) (q (ReplayFast.packedGroup 6 0x15e58a84ae806330e401985730006165461c402d8066000c61c8573027a04ec00b8c3b00ae198c2318c410e1e2c5402e8c3b002e30e42b9805718821c3c175840d118a11fc23d80070cc204c40f3866304ba0d5c0aa802d001609343118aa5006229d42f9849308d2226401c832d018a10fc05386de80bb1d540f881970ed1015e0198003187215cc0038357033e0a2a019c007152e2a2461d82df05d60ef40eb8031987215cc00b8c3f167e1d4c4618b150a82198c0cc8926805b30e400b800703c611c4374899d02ce05a40ab8c3708d209642f78031152e00b2018cc370f12000c00b88910f5a20cc57f8530805b2a2438283b8803322443d688330cb1005e00381e3049a22345278a071871002e61d800300161a4400382eb187e005c61c833305b6222c1dc80191005005e61f80030016001c52783c70c6a1834358835702ae15c2005cc3f000e002c61c83330e0a005c00c801b986e016461d40198032052c6204019800e0ccc1be84c5049a078c5038a73187601643a2884308d20c0c397811b177206840c34017800e0ccc61d8059186e09340b081e3140e099c12f84c9154a00cc620400b800e007c126800b186e05541ab801706da161c1e8808b0e0a229c61d82db0d2e03340c58c41081a22e200bc7050032001c0f182a50476005c0058c371186000c1ab860d1376006c17d80071376078c11d8c371186000c1ab860d188200b4327863f0bde13d461d8a970e1e13e41dc402d9436278a00dc5c7003607d44f1401b8d1e1f5427a8a9714922b6200bc019001630dc620800703c6103411d8357149e1c8c00b87d31562109200cc00b186e001c0f18357149e0df400c8c41081a005a00cc37d001630dc46184670db63104271837d000e0d5c0f18003081a13545f08c3b05d600c200bc723167e003c2628532801f1f4c27184d517c217bc3728b4911121ff2005c007149e310400780171396183461d82eb001606f417d40179882078c0268c3b05d6003c00c801705b62dba00bc0191182000c0038a4f1882103461d8b4105d605040a1800f0c1a005c327801b000e193c04680191182000c00f8c4118762d040a1800f10be18340f1824d0e1e12c42338885023e1b3410784250435006e493875500ce0b6c45b401783c6119c00b40199182001c620840d1682078c31f864b0c8a006c00386450c9618fc4608003003e293c6208c3b16820bac0a1800f10be18340f1870f0962119c08f86cd0a26267c00c401b924e0a8400bc5130a3d003e3828c4103c6013400781410286001c358816702d211a41ab8003188210340f18017047626ec23388c116ba278c01e863f152e00562f784f4801f001c358816702d211a41ab80031882103400781e318760bac5a080150d1e179436387a5092608ec461859880330df421289bb077615e405f875509c618fc4f14017800e003c31886350c5a18dc3058659104e286c28980170849002e0e983530079000e003802d001630fc0018019003500b60018675000630fc0058c3b093e124c3a940198cea22ba005c05d187e000c0f1824d003230e41998bb504ca30dc3748b410e2e056c01686751186021c6208003003230e41998c0b106a00b45da8c37187e19d446182650dd2056c38b8b4103c609342f689cb09c61f7c0328c3f11862d04180807f00f6002c21587ed0556015c497406580ca30ea043c0210bfa021c20c804b0476024457e883f133e189c52f827d0256252416188230816296c15e87df150e2a2a048cc3b09261e043f6830103c101960f0878080af1b34212401980ae078c61f8003049a119c33a8b3f118631044e585ed09c6202400c807f00f630ec24f849316d2278c023864f01aa032a02bc003187602c461d83e90006127c61f81e30e8619d462085ed09c61f4c52784dd09be272c4618b3f06462da44988057012203c40798b090b6a09ec03380650461024661f88c309c602443e9405780ba000c33a8c3f118630ec24f8b3f12622da40f187431882272c19183611652170c02184cf0476097426f84eb149e1b940488c3b07d2310400180ed086a09ec225821d056a033c06b8057088201ec374808303c102c652f8492812302c404680908163011c12680cb019a128432789a50ba102464c088e280170efc069800a8033119c61f88c303c6000c62089cb0bda138c40484dd09be006461d83e90006127c20c89cb187e230c59f867503c609343ac87710f02124c20581e105ce278c5b48931134a0234023864f0fda032c61b80f112e216d4374881901ae09ea00cc003187e017400f81e30cea31042f684e313963ebc82a88c3167e119c7e284d9207e093474b85c3125e12d461d811f093e0fa47ae83bf13c62b4c4898b691262023401e8fef0c9e0a8c33382ed03c2371417d86ff022a0a7c3d587e7099e39741bf84e503be2f844b986b3108e006202ecc3f0006078c1268933187200b402e800f16a21c14461809118760fa414285f30162000c33a40b181822bf441f874f008e310461d82851872103424a823b149e00f448984670f9e0c8c41c806704f5026661f86d3074902462248c3a80bb31040018c3700ba0a1461d408189be0f5c129405d881a078c0168c3f0006093402e83b1133e010c4e584e30e56297c162850080bb078c001899d04d60554124805d079600ca02ec1e3133a) (ReplayFast.packedGroup 6 0x3ebc61d8f73102a01ac7b98c3b1eba16b47e2837d1f5e1fbc50f83c1007603d47f7816b006501ae49d836b0dd62edc0b5815880bb3ebc7e285ad16220dfc51d84e517e20e5411c86b900d240fc7ae88dd0f720fe41be8e5d09c603ac7f7805c803b2ffc4fa400d9f8a2c441bf8a3b09ca2fc41ca82390d7201a47b982230f720fe461d8c390bae39740a1832310261e1420d80291882415412e84ab0dd625ac1da801d001a2f741e080f480b32e5c3d34031823e30dc5a08e4906fa17bc5cb86e5011a3ebc2338513168216b47e2805911820aa4110803080b341542eb8dd91462053427a83c1148e3fbc15b401b8bde07444f98a10800330fc00080db000e078c1998c390e8611c44468003167e230c00d8a5f12021d4c62085ed09c601644808a5f083220c4528825480b3133c5f083490bde2a244cf80750df2022c183401b800e007c7f780011eba371406d8faf00160ccc61c80031bb228ec72e8ed51d2e01ac2eb801b053a05d200dc003000e007c0f1800b1daa0ccc2388c3901b63ebc6e280011eba3fbc6ec806b207e3a5c588837f147613945f88395094a16b47e280690b8a397446e87b913ae31042f684e3002e133c086801b0b1e37b46f5897f051a040402c401b8122001c00f84710006078c0058ed5066630e406d8faf1b8a00047ae8fef1bb2093400d86b100d640fc74b8b1106fe28ec2728bf1072a12942d68fc500d2171446e87b913ae31042f684e3002e133c086817f1d7e23d43f380a3040624ec06580598b2201645404091800e007c001800b1daa0ccc06d8faf00023d747f78dd9207e3a5c588837f147613945f88395094a16b47e280690b8a3aac82a810e81172abc0dc406b9d2e392c377903f1bb22c441bf8a3b09ca2fc41ca84a50b5a3f1403485c51cba23743dc805d93ae310482a803395b6148c14181fb08b20b4c184871b051a045c3fb401b800230dc81f80db1f5e3d7476a8007003e3a5c0018dd916220dfc1998a3b09ca2fc4724823911ba39746038fef1186002c59f8395094a078c61c8471111a09347e285ad00d2171462085ed09c6005c2678be11d5617bc089801b1f8a40fc61b8fef11862cfc17788ff07763dcc0eb8033134a33e404389e280673d743ea8a5d20aa025a00dc4cf021a17b446e87b913ae41540878adb1d7e23d429180a3040601642cf401791862cfc20c83d90fa61b3461d87710926166c21289e505b216cc1778ac308ce2e2c0d98ae11835000600381e308e21ac412683d517fe0f14088801711de1ebc022870102a61f0412b8033187e000405380e500ba096a00bcc3f000e007c1ea8bff0776310400b81e30d62093400d841700ee085c04681e30476036c4cf872a8037001c19983d517fe0eec0058c41000611c41e280db03c61ac4126801b011a267c2f684e30e55006e08880c711ee029c00d405d810a011426e8209189a120c0c8806b03aa042417c829b063d0166021828309be07ec07e836680030234003833318720f541dd8c4116820f1454b8471111a078c00186ff05e208ec00080591562133c4508be1133e30ec2f781d10f6a1e8405481e91692036202cc00b1882001c0f18743187615fc276899f11c6290c5228438802f2ffc0038333187230fc1ea800b002e30dc6208b4108e20f1408880a303c61d0c358824d000617b410180c7015a23dc54780590026006e00d816c80b3001c1ea83c501ca078c2f684dd09be11c40888a970776028c44683331872000c37f84cf17c2267c61d8475141617bc05785b514620ae42218682806701143808970803709bc1388170802f001c0f1824d0f5e080c12d400b9876016400b8c4109d60f9c2288267187e103459f849505d6006c0058007003e078c126803d01160de41bd89090d6222e401980ce80b331040f18460802f30ec1758007002e048c552811d06f20dec48484c90d61005e61f8c3b1882103459f849505d6006c00b800b000e007c0f1824d00b20db41bc837d06f6242437486b1117213240488c39019e138c57385ef11b60174233800f0dca2abc58683f30619017650882b1152e04141de85f307ae144c0858b7880b3022c001800718760bac5c58c3f03c63104206823b167e230c4cf89a5134233e41b884cf10fa124c5f089e300b230e402e8357010e30da067cc3909920df41b68c3f11860bac0678467156e16cc3c68055077a02b418e8a9701a606bc58e84270bd624b417d82911425034e2fc84f11642047c10784bb0bde039c50940cf82ee098c58f8b0d005208dc11785f4812331042068058811730fc0f18c41081a08ec61d8b3f1186006c00b80590bde15f461c808b16921b942fa8243116901762f7805d0a6e1302045c5ef05d62e2c3d34087987e1fb43d1851509e1019638985b280bb17bc29b830c80b330ec1758007003e078c1268333140e016424e8c3708fe11ec3a284c9154a087c26e804309aa11a4085811b086d015e2d9803389c62b9a018cab7170100b62f1869c8037001c01683330036000c003802d06662e8400b822b173a2a5c16f8c3b05d60ef461f81d711862cfc0bd8ae10ea900b600381e318721d0c0018c390ae6005c0198195187200b461b8789002e000c2b9846300621984003800b027604f412c80330cd2065c5188b970a62083441986b102ce05a4234805707aa21f42398aa91141)))) (q (q (q (ReplayFast.packedGroup 6 0x16b461d8b3f002a22c43f983c7038e183c35c8fef0ee20f5432d8f5d0a9a3dcc81f85c51f8a205482a8430802b000c00381e3066611c44468001001a30dc12686c1002e036c61c8743002a267c01384190476133c5ae8be103a217bc37286c70ffa1924349826902be25940144027800e078c00a8c410002003461b824d0d82005c06d899f0bda138c3e98b5c802b001c00f8471001a30dc12681e311de1b04001800b0666000461d877107aa02e461c8723004e199c74b8ed51bb228ec3a18b1106fe13945f880db1f5e39747258c071f8a3fbc81f85ad072a3d7425280690b8a00547ae85ad17163dcc17781e116d60c0403d90550c6219143c880e301be1d7473981c6802b230c00b86b102a600ac00380030666000461c86310c8a0052015cb6b124e0bbc1dc8111005601ec620803b033a17b201dc88d188217b437f84e3001e157c25a402b814601b404a809b04dd009e20c8ab10a66010c21285bf0ba1005e53a8a610ee230ea006c00d1c9240fc013400d800e0ccc0f18c390e86036c000802b001a093436089bb002e31044cf88c30bda138c37c8b5d0ca20ab200bc003000e000400f8333187211c40f180db001a1ac40be824d0d822e2c61d8017000e26ec5a0801f03c618c4304860f0c1614cc3b88add017e2ee427188c31599005e4dd8181010205e45a0877115ba0ee455280b9017e044410b84e309ba157446180a3189a249c62086dd091e005c25c84cf085e110c2ca400d801a30ea013d055000229cc2d68ed5000e007c74b80031bb22c441bf8333147613945f8839504721ae406d8faf0016078c61c800100563dcc111854d049a009c7e287b907f21bac14181fb08b20b4c56d89d71fde018c4cf85ef0d8e18fc349851312ca0f7c233402b9682000400381e3066630e43a18471111a1ac40018557078e1e2461d86350c6e182430787510cb2003436688ef02a611ac5dc4027866630e43a18471111a41a4835881315ee30ec0138a97151200345c58ad916de0de41bd85b910520f1c31a8570804f204c835906915ee14b434d85730af2239c2f288e503061b1c23786370c1216e4299837d0ee202e4333400d85de0b5c060400181b63b54003801f00063764199800b03c60934000837906f620a461b8e49187e40fc00680270da600ac7d78fc50b5a3a5c588837f147613945f8839504721ae40348c390bae371472e8139027a22c40a68c3b1ee641541e08223177e1ee41fc855b049e3fbc52f806b0a0201cc4cb402b8da6119c366903f1f5e3f142d68e971bb22c441bf8a3b09ca2fc41ca82390d7201a41be8dc518723974461802b20aa3ebc61d8f7304461ee41fc81650bae3ebc74b89d702d63fbc07a862114be04ac1e08abf09c603243e14033a0d62b5c0154031950601944fa402ba0d62ecc56a85b3156e0152013c003000e002c00f833308e2078c61c874300020df41bc837b105230dc61f8e97049a3b5406d8dc500560f5482a801d001a40fc5a08faf1f8a16b46ec8b1106fe28ec2728bf1072a392411c86b900d239742eb86b1118607140198c37168230e40e2903f1f5e22345578ab100762f8401880271fdd00ee20c8c37168207144618ae709c6080c229890b0d4a2c840418387187500ce1e6865b0a7e24bc168806f0f7230ec7b98bcb0b6200cc5f08ae701121a94046803b118630dc5a08a5f128e2acc4e189eb12062d8452c8a1f143227f41a282e309e900ee7f7824f07822f7c0e440339f8a16b46ec8b1106fe28ec2728bf1072a30dc72482390d7201a41fc8c390bae39743fc803100d63fbc5df877d03920f02018cfc50b5a3764588837f147613945f88395186e392411c86b900d217143fc88e70dd60a0c0fd845905a62b6c4eb87b90cb500ae81f8c3716823ebc7e285ad1bb22c441bf8a3b09ca2fc41ca8e4904721ae40348c390e863d740e288dd0f720fe482a85ad1f8a3ebc7ae88dd0f7240fc5a0837d18763dcc40a80df1fde0ebc01d8a5f143e140403580851045009e2f78c371512113c02c8b0912d10036005800106f2001c00f81e306f620a461b8c3f01b63b5474b80031bb20ccc7248dc5049a00cc75f8c3f00063764003801f066600041bc81e306f620a47248c3701b6002c76a824d1d2e017400383d5207e002c0008379003e078c1bd8829186e30fc5a08e490b5a0df46e280db1f5e0ccc61c874308e222343588ed5049a3a5c0018dd9023e01dc23486a505ba00ac04289f5004e2f842f780590dca0032013c003000e00041ea837b003e1ac403b82dd13ea078c005833308e2223461c874306fa0de44148c37049a11a401380c5187616c47b986a504120214046802b023e40fc61f8b4101b63ebc7e285ad1daa3a5c6ec8b1106fe28ec2728bf1072a392411c86b900d2175c72e8dc50062003402f809d011e17bc5cb84670a26284c15c83870882106412e891d0aa9017e82a85ad1f8a3dcc61d85b10f86106c0dd8fef076a017a02ec437042e0234042805d0cee3aac0e5405d9f5e3f142d68dd916220dfc51d84e517e20e5411c86b900d240fc7b982230f720fe461d80f502d6017450f893b0b220a0c0fd845905a62a0202ec4e306fa23f2019c05d13623ebc7e285ad1bb22c441bf8a3b09ca2fc41ca82390d7201a481f8f5d11ba1ee41fc8b411872175c6e28e5d20aa31040428f5d0b5a) (ReplayFast.packedGroup 6 0x1e342d98ab7007e27d402481e900b900f60188009186e078c001803c80830dec0048c37188200c40f1800308d21bfc399803d91b6009201bca15174e17b201ac00703c630fc61d8c41001230dc59f8a4f006a1d1420987d3001e11a465489e8806b2c3c0008847000e078c3a18a4f0fd100c667c89a506fa002461b8c3f1186002c59f80010992001c00f81e30e86310482a804d0bda3ebc27184df09ba40fc018860d109e187c6e28b770a6630ec1778263096a124c552803d17162b744f183e71eba076401a8c3f11862cfc00180010ae6129c1454035806a07dc17d83a109f6081c2ed4035800e007c74b80031bb22c441bf80091c9602ac27285110d66000461f800b1ee613247f78b3f0b5a3f146f6838f058221d452a80690b8a037c01a8e5d0ece0a2a018c007003e0df40f185ed09c6013467c89a1134a002461f88c3167e000400184c9149e093401880370006001c00f81e3000230fc1be80310bda138c4d089a5001230dc4618b3f0e86093409382fd120a1c8c44282c70ada011c02084190dfe098c25a8a930e0209dc51881d711050106093811f06fa17b4271804d19f2269461b86410ce2278c04681f7042e03fc1d087410bb6169428186e5074500de21285330d9212d461d877109260f544f1808d0cce00dc2b984a70ea900de00f803705de2e2c28c82fb09f6193c1cf83a108ba159a01bc931054611bc54d403186fa17b4271804d19f226944618b3f0e86293c27883d90bea2ac429984d7158615e44428be10ada16542f78b49002e19c44f188a903ee0bea00ec8c308322dd40244009800200c44278c3f11862cfc00381e30e86000c527806b00122e742b9855b152e005c3aa8ae1034601b42f94009800e078c00580010062211c0018c41009a17bc4278bfb180630fc4618743149e0024046841d00c601942f78137025a2abc1a5854511962d6c00e80370dca1dac18540378ff627ec50485130d0e09fc2b2401d8bde0c9c372805e8013000c2f780010062213c423800b000e007c0f18743149e30fc00484e3003a26c409b8135025a2abc1a58545119611bc19387ff0ed628242ca401d800e007c0f1800b000200c44238003188201347d7884f1ee641542f78eab17f6300c61f8b3f149e16b47e28dd916223a5c1bf8511049a138c5e485ed1362083c1bc837b023e00dc00e82f50b6e288c4ee88e71b8a01bc20c8417207e14fc35281c904f23d740b1803b14ba0bec272876f15062bac3598373008101be61f8bc909c6000c62085ef000e293c0f18ae711b6117c4b18a0f102e11bc541883d052a1c4c26681928013001c00f81e3000200c44238c41009a30ec2f78c3f167e1324527824d009200240008031108e30fc4618007149e01bc23386d30176114a037c007003e09340f18c3f0002132459f8031108e31044278c3b009201342f7883511861d0c52786db0b661e3447e8771058a015441784bb11ae01740d785b705f60014037874100e60c9c3ff82f9013e2b8a037c8ed042e06342fd400993622b9c46d845f046600243a088530b660152036c2ef0ed101ae4d289a100c501965e48a1d156d018e0a881270039017e1648b3480bb199c25a87411642201c1934049918610641ec8263023e119c10785b3097e1dc2020c6bd029100c661f88c300162cfc003801f03c61d0c0018a4f0002008401884191562289400e89a50bd601042718bcb17922b145738be10f8e1cf440089630d16107454a8a831362018c38984cd08de2d6c41e865480830004005800703c61d0c0018c3f004200c45588a25149e310461d8419003a01044288861134a17ac17a841d0d16132453b842706021ddc461824d0092128c031805d00be06dc2d9405f802e230c59f82c513ea017c17789d5125101764b1868117c215f446d8bdf0eea0de426f8b29121a0bbc3748aa50356087c21f832b00c90126000800b000e078c3a18003187e00840188ab1144a293c61d801d0082214443089a50bd60bd434584c914ee109c59f824d00d6005c02e8a95009216cc162805e80d70004005800703c61d0c0018c3f004200c45588a25149e310461d8419003a01044288861134a17ac20e868b044e1ddc2648a771186258c60d868111b62f5c5ef806709be01242d989ed142620bc15d810102060cac5ad85b5189a2ca41f3821880cb0ae40f54063944a1d942b980170eaa2b843518a7505c901264b28049048d017e00b8a9511862cfc2d989ed13ea0bbc3b482b317ae026411e405d84b215cc2ad8b0b0eaa068c3b44041800204944c14031800e00040058c3f03c61d0c0108b3f00b6260c018403b91220aa428c82fa8063002c61f8b3f0002016c0188001001630fc00381e30e862cfc02d802102660542018c4250002089c0058c3f000e078c3a184c9187629dc4128b5b16c217f43548c410042293c5128ac310a21a2c2f5841d05ea21840208031060230fc4618b3f000e007c0f1824d00062f8401584e30e26278410785ed15ce2a0c03c837918361a9415f86a71332249a018c031142100ae4f682cf09690076561801c80530df44cf8770804f04dc4ed401d8ec60b1a00bc3d50039005661f87d3001b138c12d4001987e003461b8007003e09340f186c1000637641998e5d1c96301c00080db1f5e3b5474b8b1106fe28ec2728bf1072a002c61c8471111a)) (q (ReplayFast.packedGroup 6 0x310400185ef00022204003801707aa002461c8c3f0826045461b811f0e2e2d0400988930bf620b461d80290061004e61f8009187231040038413186e2d040008717022a047c00980030bde220400b83d5003a00c441688451306264c3368af30d0e2abc58c864511c209cc51840318066000c0048c391882001c20980011102045408f85ef002e30fc61b8b410e2e2e5c20b801307aa078c41a8847109e264c5798687112600c400e820911b60c1a019c003001230e46208007082600044408115023e17bc00b8c3f186e2d0438b8b9702b61ba413381e3082e1ddc126830307aa23ec1838bdf17ae236c27184df04121aac06180a5144a2bcc343886110aa1a9c290873a806309344f780c2804b01fc1ea824d008a2a4c066869714090076003837d133e109456e830305b9003e2f7876513060c1a004cc3f0b5a3f14000800b000e007c0f1800309923fbc0048c371c9600c46209055001e106461d8033000600040058c3f001e3dcc61d8007003e3a5c6ec80091c9602ac755876f03c610640258faf20aa2c441bf84e5186e13247f785ad1f8a144481f801d05ae3d743598025000230fc0078aaf156230ec00e8c9d05da0bbc00384e30bde078c20c804b188200c40048c3711861324527824d028e104c30a86e908d20c040d3857d058e06bc5a48647145d009672e8c0707f6295456780690d9e17143dc89d715b6148c14181fb08b20b4c184906920d6204c45187f711a60092019c04315ce00ac20c88db1d2e37640558eab0ede2abc2f7804b1f5e2c441bf84e50e86293c2888e5d180e0fec2008a5500d200cc4c486e513061ff42bc826911d500ce5578ab1144a3dcc61d841900963ebc52781e9002e3d7456786cf0f72275c207903f004d00ae3a28a36804f2b6c291828303f61164169830920d2228c3fb809d004b1cfc5de401d8006000461f800f155e2ac45128c3b0bde10646208031001230dc2648007149e078c00e8745082611a43b88b8b0afa174432081b912c5007600384e303c630fc007841900962abc01888c3167e1d0c000824d003a260c3e38579035e05dc37288ea803b000c2f78001187e003c5578ab1144a10640188009186e001c00f8a4f03c6093400e84e3000617bc00381e3187e003c20c804b0062002461b88c3167e293c5c589f50976015c4fc8233004a102a00ec641173a16544b186870a661adc033857d06021074029837901fe11a44b8811b16ca085c09887411009003e00e800b000e007c0f187430002003c42785d516b62d8461f8b3f1656186c5618c3b0be2008430f8845099229dc6208031001230dc527824d1536009c61786e70c0a2f5c2f6811f0a8e0de41bd8041041e205c40f89710072014c04685650dd2066c0d689030f25007681f800b187e2cfc003801f03c61d0c000800f109e2cac001861b15860c0c61d85f1004218346e2861f099229dc7d78f7320aa00c474b8dd916220dfc0048e4b0156139461b8fef1186293c2d68fc50a2209342718263125e12d4094838f05823aac54d83fb0802295403485c5003a0e3c74b818f058229dc7d782230d9e0d8c567874508d63d7200ec7b913ae2b6c291828303f61164169801d0272082c019401d927602141128666801f002c61f8b3f000e078c3a1802b165600042648c3b14ee31045278035003a138c2f6837b00821bfc007401d8016001c00f81e30e8600ac2ea8b5b16c230fc61d85f1167e2cac000805b0042132453b8031001230dc4618a4f049a098c49780370ae6007423388530b662adc47e877100aa08a43b3803d0976017201bc0070002000c2648a77187e1d5401b88c3167e29c443189ed11c6119c0ae84a6806f0bfc2d98b02806b40fc005800703c61d0c01585d516b62d8461f8c3b0be2000400184c914ee00c40048c3711862cfc527824d0072014c3a280670eaa00d43c6803f04c629c423380a1094d00d60018dd90012392c72e8c0700162d6c5b080070002132461d8a771f5e3dcc82a801f1d2e2c441bf80ab09ca30dc7f78c3f0b5a3f142888bcb17920da454688790d32371416084090802295403480488057001c000800b0006132400f8c3f187629dc7d78f7320aa00c474b8dd916220dfc0048e4b0156139461b8fef167e293c2d68fc50a2209346018bfb006a2ccc5ad802b05da00e4029874500ce39743aa8c0706d200fc5e48a8d10f21a646e282c10812100452a8069207e0122015c007003e078c000800b0006132461f8b3f118600c46208c3b14ee00d401b837b001230dc1bc897116662d6c4238c03149e093423486ff16ca04c44be85ef127e2014573800f09c62ad455b802b102e199a024c5c50dd60a0c0fd845905a62b6c4eb87b904460d8c7558214807f230c3c68a1d14361f4c16440378ee2124c2f683d509c62b4a01ac00703c61d0c61f8c3b1882002461b88c30002000c2648a4f049a2c3c01a8573014206143aa874508262b842348492806b00d41778001108e001c00184c9003e078c61f8c3b14ee31040188009186e230c59f8a4f049a119c01b803f06f6002461b837912e200d458782ef00022fec60180070006132400f81e30e8630fc61d8a7700622cfc527824d09c62f24020803900a61d1403387550cc60a04024811f0a7e0b2c389887905921594353878f1205012661b819b00e21e7434c85a8807f) (ReplayFast.packedGroup 6 0x37640048e5f062e30e4006837b1d561dbc440800509922c441bf84e5003a3104010891707da247c3e1802b1b8a18340f48c3b152e00bc6038e4908261852010c0030016000461f8011001a0db4003801f001241547d784c91fde3a5c6ec8b1106fe397c18b84e50a223d7435985ad1f8a129403485c50042008e01188f50fce24ec375828303f611641698adb13ae1ee401440218002002c001801109923fbc2d6800d06da3ebc7e28f5d000e007c74b8dd916220dfc0048e5f062e139428886b3094a01a42e281e3002a138c46d801d049a30e47558c3f0bde220400288c3167e310482a802d000e007c0f1801509c6236c74b80031bb2002472f8317049a30e4006837b1d561dbc1b68faf0bde00044408005002213247ae8c3b11ba23e4010861b0f8e1cd420e850d1b8a083c0fe811b0c2900b63dc89d715b6148c14181fb08b20b4c834906b08ae2bdc562802d0bde220430d87c7083a132c400880f042500b6013895b005900be74b8296805737640f940279d2e0c5c3b7836d1f5e2b0c61d8f730606009c2348ab9180d00860048c39002200341b68faf1876128c7ae88dd000230fc00381e3002a138c26a88db000617bc4408005167e00bc61f801517922f2c00080031102001400888c300162cfc0048007003e37644208847108a1f1401081e915862ee44c18a9512620b0c2a98551151a00aa017c7fb005a0bbc47f8ac31ee60f74181820d159e11a45f4874500c222c424080590e8e131a016c8c3167e1d4c4988467107a07bc4f5402b9b8a246a00ec007003e3a5c0018dd90012397c18b8c391d561dbc0058001187e00442648fef16220dfc27285ad1f8a0d7c4098917188241540074015800e007c74b80031bb2002472f831718720034755876f0016000461f801109923fbc588837f09ca16b47e28015002f0d7c4098c4120aa40fc48b800e802b30fc00888c3000a00341b689ed06f600040018881167e13240048c39000e10ac23388ff15c205ec0128c3b0eaa2a5c54a884f1066212c51285f706061854090400f86be0c5c3b7836d1f5e2c441bf84e50a223d7435984a500d21714375828303f611641698adb13ae1ee461d88dd11f200ac5a2400d8016000461f80030bde2204002801109923fbc003801f1d2e3764588837f0012397c18b84e50a223d7435988c3187216b47e281e3001a004461f8b3f1186166c00080030bde220400281e3002e04cc09a80150832012c2be823b0226003c21582ef1715005600285ef0002005c3e3861b083a001c00f81e3049a199c00a820104b50056003801f03c6000461f8011002a001400185ef002e1f1c30d841d0bd222044618b3f049a161c10784e3085624e41778b8b0075003661b8e4b028e20446038eab0dd2174c4d6826704be0fb4252903f001a10645578ab1009608ec26b8043188241545128faf13ca13a426f806912ee171400e8faf1eba00a65f48acf1ee500763dc89d715b6148c14181fb08b20b4c83588130a8600ec1e584d0801b13244618b3f187629dc0068ad313da098c17784671716009200bc011187e2cfc461800503c61fb400a825b09c613841e6842b0d9a2b0a002c5ef19f20df461f801111862cfc00084c9000e078c1268005152e2e2c338876105de277c00b8007187e00441be80050ce2000c5c582ef13be011c00f824d03c640fc3a9800109922a5c3b08faf09a20f5c1e58f73187633e44d089a51fde3a5c6ec8b1106fe002472f831709ca14447ae86b311862cfc61c85ad1f8a02d40598dc5003a230c59f8931054600a4271823b041e10645bf402991862cfc49882a30282050c4f181c31152021c1d08ab10ad20e8a00ec95704b6138c26e89e3010e30dc72581471022301c75586e9047e174c43a826704be087c47c84a5159e07044bb8873102a01a44a987b9176e171407d89d71f9a41548348092802f005c4f1800c802f0234327859e800b0df400980170002000c4408cf9134a0df461f801111862cfc0048c39000e007c0f1824d004a00a4212853304b6138c2788c2f09c2278c00289a5187e14cc2128cf911862cfc4f184f103f2130a002c11f0d9a023417d8c37039a199c002801d00e606fa00ec8c3167e0934299825b003a138c101892701d2278a014c12701a10096570817b0515005e0008003110226941be8c3f0022230c59f84c9000e007c0f1824d008e005c177890515860eec29981d7016e185c333877b003a11bc62085ed09c6130c278401d913e0a8c5f084d309c612d200bc9df002702c461d4011800e0f5400880291875004661d80131882002c0008c3f000617bc4408007002e0f540048c3903c60b5c008846b08d2188c6058ba10bda138c00e84190dfe0c040128c37167e1c5c21c81a5091613dc2398c2f118200b417d401d8016000461f800703c6004c0048c39002211a41ea82d7078a11ac6058623003a17bc44080170afa00bc50b884113060a1c5578b3f165500be234857d0a1900760098c410002000c2f78881000e005c1ea80091872007c0f1824d024e049409682fd0c3e1d942348abd0bda019c61d84e309be0b5c01484a3005e1dc4153801d0002001c1ea801305fa11a400185ef002e30ec3b88c0b0c3e2af40b9872918821bfc0d88025186d00762be8a17040a006c15c83231692274419e8647015e106c04282168027))) (q (q (ReplayFast.packedGroup 4 0x2c441bf84e5122e0fb448f87c30055003681f8017003a30fc00a8bcb09c6001c00f824d001230e4006837b06f23aac486836d1f5e002c00080030bde001400884c91fde3a5c6ec8b1106fe397c18b84e50a223d7435988c3167e16b47e281e3004a0074003801f1d2e000c6ec80091cbe0c5c61c800d06f63aac3b78b1106fe139462086ff005a00341bd801d18821bfc20b905517be005c61f801517922f2c2718007003e09340048c3906f23aac486836d1f5e0014000800b000600442648fef1d2e3764588837f1cbe0c5c27285111eba1acc4618b3f0b5a3f140f184a500d2171401389d70f7230ec01081e10fe2273c03e8028804b310482a86ff005e129403485c5004600843dc89d7004e2a5401287a680473d74011402f9d2e376418b876f16220dfc272802d805e301c7248745187500a60238926804f0db444084c91fde230c59f8f5d0b5a376456d8523050607ec22c82d320d241ac1b48af70052009c30d84cb02f61d52014c8c3167e277c3a9893108ce2ecc05e83ad00a100866ec83170ede230c7ae8c3b11ba1d1447c8c3703fa371439a852f12f1005e003801f1d2e000c6ec80091cbe0c5c61c800d1d561dbc0058001187e00442648fef16220dfc27285ad1f8a005a00ed03f0002001c00f81e3002a138c26a8e970006) (ReplayFast.packedGroup 3 0x15407b8a9c802f13247f785ad1eba007c74b8dd916220dfc18b84e50a221acc25280690b8a17bc440802305e2243400f8e971bb22c441bf831709ca144435984a500d217143b781e10fe21d144fa8c3703fa1c5c47c801911ba2ecc0a240059876000c0058011187e00047b99055000e007c62089cb1f5e00345398dc509923fbc7ae80091cbe16b47e28e971bb23aac00a80171882003453a8005001230e4458873f08ce006c0f081190229005e81f80168033225400c4017873a3a5c588837f062e139428886b30d7a01a42e2876f15b6148c14181fb08b20b4c184828d0fee163c49088a3071900566ec83170ede)) (q (ReplayFast.packedGroup 2 0x204c008800d09923fbc61c85ad1f8a40fc82a800f00250016008800d14e6371453a800b000230fc00188c3167e002472f8c391f8a001c00f81e3049a3a5c62089cb1f5e41540028be1207e3aac00a801706f210542be4017921a1ba4133825f1876005c20b8115025e236c08f8209070e138c26f85f515f6) (ReplayFast.packedGroup 1 0xcc43001a00041bd8012800331040028eab000e007c74b80031bb22c441bf80091cbe0c5c272835f0ede245c0058001187e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 39, ReplayFast.get4 done.1 0] = [0x4004000100000000000000000000004000000080000000820000000000000, 0x4084000a06000008000008000000004000010084000000860000004000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4004000100000000000000000000004000000080000000820000000000000, 0x4084000a06000008000008000000004000010084000000860000004000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 39
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4004000100000000000000000000004000000080000000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4004000100000000000000000000004000000080000000820000000000000 (by simp)
  refine peel_all [53, 59, 91, 122, 212, 230, 242] 0x4004000100000000000000000000004000000080000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j16.mp hpred)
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
    exact (j5.mp hpred)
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
    exact (j14.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4084000a06000008000008000000004000010084000000860000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4084000a06000008000008000000004000010084000000860000004000000 (by simp)
  refine peel_all [26, 53, 54, 59, 86, 91, 100, 122, 159, 183, 205, 206, 213, 215, 230, 235, 242] 0x4084000a06000008000008000000004000010084000000860000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j14.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
