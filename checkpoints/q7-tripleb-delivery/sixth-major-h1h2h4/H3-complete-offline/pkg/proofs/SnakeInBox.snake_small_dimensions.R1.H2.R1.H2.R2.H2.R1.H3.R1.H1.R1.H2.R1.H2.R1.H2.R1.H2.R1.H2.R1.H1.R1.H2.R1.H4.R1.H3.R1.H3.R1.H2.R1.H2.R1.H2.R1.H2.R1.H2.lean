import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdf5b736c)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13224444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd259d338)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x108a0f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0xea1b434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e434839) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcad8e240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1f23646b899)) (.fork (leaf 0x1da1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe45c1380)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d21a433865) (leaf 0x133836))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd9dac248)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf1ddc256)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a2334658c5)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2844e895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c4f897)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16625449883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234466891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x102139) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1722644a889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca19422825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ca31452865)) (.fork (leaf 0x20220438841) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xced96242)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da394668c5)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3545a875)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe75c7250)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x20238440861)) (.fork (leaf 0x1c629c51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2444788b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdcdb224a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4e01c)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xf5de4258)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d236464889)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f80e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe05b9370)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e2344668c9)) (.fork (leaf 0xee19c31847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c4a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12a8a4)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346284d)) (.fork (leaf 0xea1b432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3a472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x121892)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1ac2684b)) (.fork (leaf 0x16629451883) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xdbdb024a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d439855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x1762744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf3de0258)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be36c4f89b)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf37c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd7da8248)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12b8a6)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd0d9a244)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb0d5a2b2)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x129822)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be3646b8c7)) (.fork (leaf 0xde1ac3182b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12681c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432835) (leaf 0x13c848))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11e80c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b234464889)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc4581300)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3345688d)) (.fork (leaf 0x15a2a452825) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1a433847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a472869)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x123816)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11a804)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ca38c52865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235c4c859)) (.fork (leaf 0x10616d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1288a0)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b23544a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15a2744888d) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12589a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f460881)) (.fork (leaf 0x1762744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c828)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a23346588d)) (.fork (leaf 0xe619c31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1322240c809)) (.fork (leaf 0x1422744681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac3284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14227c4e89b)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16626c49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233448851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19623c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x124818)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1161fb)) (.fork (leaf 0x1722844c889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x122814)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1de1bc35867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c668cb)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe7dc8250)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xde1ac33863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdd5b324a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x5b036)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12d8aa)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x12620c09803)) (.fork (leaf 0x1422744a88d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc658523e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2a4538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe0dba372)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f89d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xed5d3254)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ca1b432845) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043f861) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23646a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc5b8b3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x109159) (leaf 0xe6dc6250)) (leaf 0x3783f0600bd1742d04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x15629c51883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdc5b124a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xea1cc32855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf4de2258)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 15 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1d432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239471865)) (.fork (leaf 0x1021e43b839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc9d8c240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b235462895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c48821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd8daa248)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb9d6c236)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x13e2744d88b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf0dda256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd618c2582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x108153) (leaf 0xdedb624c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d432855) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc2d7e23c)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf8dea25a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232462889)) (.fork (leaf 0xd619431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee35c63897)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e638c59873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1bc34867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1941a825)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c436851) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346588d)) (.fork (leaf 0xda1a432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e42c839) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcb58f240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1f23646b859)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622bc568ab)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x128820)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21a433849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xba15426845)) (.fork (leaf 0x1422744c821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12581a)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d81b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf25dd256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1c61ac33863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x1422744a81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee35c5b897)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16625c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234466851)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x105139) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee5d53a8)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba3346284d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x20220430841) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xcf597242)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f637c6e8db)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x115195) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe75c738c)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xda1ac32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc05792f0)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12d82a)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11f88e)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b452825) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe0dba24c)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233464851)) (.fork (leaf 0xce18c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422644b889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xecdd2254)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d436865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d2394628a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xcd593242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xe65c5388)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35462855)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1c629451883) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x10c151) (leaf 0xdbdb035e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x13b846))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d80a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1b62744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf45e1258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da334658c5)) (.fork (leaf 0xe61ac31823) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639471863)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c5d89b)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd85a9248)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf05d9256)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1422741081d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd159b244)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb155b2b4)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac2582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x12689c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11e88c)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf85e925a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d234464889)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2744d895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc4d82302)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe05b924c)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1a433827) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xb4561234)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ae27c4b817) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12a824)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca1a432825) (leaf 0x130830))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda14426845) (leaf 0x121812)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1722dc5a8b3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba35462895)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde19c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdb5af24a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c460881)) (.fork (leaf 0x1b62744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12c8a8)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346584d)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x15222414809)) (.fork (leaf 0x17a2844e81d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0xda1ac3282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c4e89b)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1962ac45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x124898)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12b826)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3746684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13e26c4781f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x122894)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728e3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1ac3182b) (leaf 0x134838))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xee1cc33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63dc79873)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b3364)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc157b2f4)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x6704e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14620c11803)) (.fork (leaf 0x17a2844e895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39867) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2dc4f897)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12e25449883) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12781e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234466851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3446684d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea39462865)) (.fork (leaf 0x20220438861) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xce595242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba354668c5)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x16629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x13e2444788b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdc5b1360)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc32835) (leaf 0x128649276))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbf57723a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x87)) (.fork (leaf 0x1b62744d81b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf55e3258)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43a839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xca58d240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac2682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394568a5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd95ab248)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xba56d236)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17627c4e89b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf15db256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1a433863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0d416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xb255d2b8)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c63897)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc357f23c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf95eb25a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8e092836302ed0f862ed859686c70d8c0b0883886bf27f4288835e87770e5c532839886c704941b143b78dda1bc450443af9c0e118470443a39c9a1414727439f9cba068472f439d8e5e1cb40b8438b85f226e40ab874d027205da1c4c72b0e5205c21c1c38313e10e1e2f386208707188454a861e86ff04a40bb437d86f619ec340817102ee20343eb883a86f71b0c55186c086bf27f40e9835e86c7057c0bb42c5858a27e21afc4ef09b50d6e39585e70b2d0d2e4fb834b14ce0d1a1a5c34b13ed0cfe39389fc827f04fc4fd430b8fba20ea17fc9fb086610ec029845d02e90bf62b486ef0d95055e442815711110be64dc874685ef27c4140808301d50bc614081d904e10b8e4f8808f05bf0a0407542d1911226fc1fd84de859b18944f842cb8a221352164c8ff120a2822161c89105850b1e1bb837902dd0b161558871058722540bb42c18c5227c215ec9f30dc6103425a8488857316bc2d589f101de0ade086810f02e90ab64d889a309b50aae4fc886d02be21c2153c37106da05ba151c37506e605ba14ec34f06aa05d214dce7d1d190a5e1078cd88527083c66b428d841e3352142c20f19a506b60d68bf084f706b45f74277835a2fb213ac1ad17d509ce0d68be8836b06d45f1426f836a2f82136c1b517bd09ae0da8bdc84cf06d45ed41b983722f12130c1b91785097e0dc8bc084bb06e45df425983722ef211ec0b3176908ee0e78b5e845f073c5ae422d839e2d6a115c1cf16b108a60588b3c8387070c596422783862caa0e4c1c9163d07460e48b1c83672c3c0e881b3160108960e88afc84370c2424442198bf2273c3c642178dd61a0436442118cb2196c504420f999a060c66741f18eaa1d5c3ac875b02ee07be42688511411072e3648a810d8d06ee59a8b37012b16b404a89f883732ee40bf8bba836b2f5c5ec81558d2605544f941b1978e29045e441af97ea061e0c386b513e506b65f2819517cd06a65d28ba316f228ec5bd40f381e62e3a059c0b3173e2e3c0d580b3036e073c5cf81a9169e2d7c5b880b3039e02c45cf81a917422e1c5c48b7916f62db45ae81ef169906ae5b18a3916c906a65c78b45145e2d1a059c1f10166073c5b081b716a6072c5a181c3166606bc0d681b1036a06e40d581a91d163a2456141a983522b420d5c1ab15bd06e60dc8ae8836b06d457b41b183622c1a0d6c1ad162d06be0dd8b248167073c0db80b1038607245ba8b7716ca2d7c5a78b51168e2cfc5968b1f041e06cc0d78aff16022bec57780b315d9083e5878635161507c60e781b701622e2c5c68b7916f6079c5b88b5f16a207be59e8b3514522cda0f3cb7b16f22d8c51a8b6483a30744575817915d907460d78aee839f2d540c98b56836f02c40e58b408163073c0e881b7036606bc5888b1316162bfc5808afb15de02c457641d183922c820e7c1c3165d072e0e581c903762c8a0e5c1c31661072658c81911635070e593817d165106ee0d681b7162906b60d881ad160906c60da81b115e906d60dc81b515cd06e60dc81bb1d123a1c56041bb83522b3a0dcc1ab15b906de0d681b3160506b60d881ad15e506c60da81b115c906d60da81b71d0e3a1455f41b783522b320dac1ab15b506ce0d681af15e106b60d881ad15c506c60d881b31d0a3a0c55e41b383522b2a0d8c1ab15b106be0d68ae1035e06c47408e7f157106c60d48ac6835f06ac56a41ad835a06bc7418e81157506be0d48ac8835b2b5c0d5c9ed15a506a64f48ac4834f002453f800a8347002453e800a8343002453d800a833f002453c800a833b0024538800a83370024530800a832f001450c8006832b001450b80068327001450a800683230014509800683070004508800282ff0004507800282fb0004506800282f30004505800282ef27bc4f58a0482eb27b44f48a0282e327ac4f78a0082df27a44f689fe82db002c4f3800882d3002c4f1800882cf27640054161900a001a0afc801000d05763ff800682af1fec00341538ff2001a0a8c7f7000d053e3e9800282971f4400141498f9a000a0a2c6a3000d050e350800682731a7400341338cd6000a098c669000504be3338002825b176400341298bae001a092c5d3000d048e2e78006823f172c003411d8b92001a08bc58b000d041e2c4800681f3161c00340e38b0a001a066c581000d03262bf8006818b15f400340bb8af6001a05ac579000d02ce2a780028163153400140af800e152c00240ad800e152400240ab800e151c00240a9800e151400240a7800e150c00240a3800e150400240a1800614fc000409b800614f40004079800614ec0004077800614e40004075800614dc0004073800614d4000406f87e60022036c2f9000901ae17b800480d30bc40024067859a0002032c2c90001018e163800080bf0b0c000405d8572002202bc16d0009014e0b4800480a3059c002404d82c20012025c15d0009010605a8004807f02cc002403b8162001201cc0af000900de0568004806b02ac0024033814e0012018c075000100be0368004805301a4002402780ce0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2c606080b11849070e1128c0881831824130827b04de03040e18bd28c1308946064603844a302a11dce6904750e7e72d839e8747392c1d145fb9c920e8a285ce470a1517d6722850a8957388425545e39c3e12aa2d6ce1b0b5912fe70c84be85273704149428d9b7e0a322eccdbd0bb2133c6e445d9882e3752142cce9050909de673827684eb339413a45d799c209b2135ccaf04d50976656825c845732ac11545d3994e089a2e7cc650b97313c2e4cc410b6730ac139cc1704cf06bc6014259975207420d7c5b1035e09cc1338bcb174e09620d7c1af17ed16c65c884c996ce2df20ddcafb03750a6e57c81ba84770a6c11d84c91ce508ee11d8e7a85370a6c2d884c91ce116c611d8e78895710f471a84ab1c5510f621e8e3e8b5b13a471984ab1c5113a621e8e3c897f0a5c71884ab1c4d0a5e21e8e3a85270a4c2678dcc8527105c6ec428d851a133c6e5428d882e375a142c285051a130467b428d89c23412142c4d11a2509de13b8285098233d2142c4e11a0509de2688d1084eb09d413b84c119e509de2708d0084eb1344687426d84da09d42608cf084eb138467f426d89a23432135c29704d608bc65e426b89ce332a12ec29304ba08bc65d425d89ce3322115c28d045608bc65c422b89ce331a113c285044e08bc65b422789ce3312112c22504ee03045e7826c844b06bc5fd41d183a209d4135825d179907460d78bf8837708ac25f81bb044e074411284e88b2738b40f58e2e84ff09fc09e82008b1b05f42ce859685b305f4041807c859f060c16c83fd059d162e0be83e0880b05f41ad41a7834e1012157c7c5055d0b064f8862315160b022c4c8d51532236a2c3ca4f04e102de0c980b68b0b1b8c4f945818dd227ca26dc4db13f915fe26a89fc8afb1b9c4f94393872627e22bdc1830fa914a60d185288af303ac4f845538c4227c22a7c62313e1153643789f8813f171c4f6809e8a97060c167454990e227e22a3c1910b1910ce21989fa87230e444fc4395872a27e21cbc39713f10e6e1cd89f887ef06741fb4545832a1ab22a1c17d00f9150607789f08a7f039c4f840e981d227c221dc43b13f510d621a89fa887310e44fd453d82fe19d229dc1a313b514e61a689f686870d0c4fb4537931227f229ac1a713c114ce4c289fc8a63263c4fe452d931627f2295c98713f9135e26b89fc8a0b05f42cb425f834e14aa0e4c6f112a61b1a060c25f01822eb45d78ba5174606a40e480c1175a08b65d18651174907264f88115171e2e4c5bf81c903572d8c2fe8b64818314141168b8f035608b45c7852d0a0a03040e48b8116ce08ac25f81bb044e0744274822515f2287c57d452d845a2e3c28289f116f62dfc06081c883572de45bf81ab039103065b180c116c9112e6c7844b1b210c6e18a831b02dd14964698ab511ad145661386f31851143645388ad141113a62748b0c845b08b45cb43a38746394a285c3a31ca114161168b98837706ec59c44bf897e2d2225bc0d703ae12da27cc1ff1486080a27bcd3f06ae350225bc17d06e212da278cc770eba31e225dcd8f112e364211ec31d062e2352117ccb30f8a32c2114cc8518ee31e452f41eb897627da0f3c893111e28220e7c2cb13f906e62e282f8836f07b40f5816e836b171431d41b1827e11fa0d6c3a5112e27e2079c34913ed03760bc8558816734fc1b38d40816306c427881ad036a070c5ea81b9045e08a405980b1036e073c5da8ba3176e2d8c0f380f316ca2d8c5d28ba3166a2cdc06e860313e103ce59e8b5101e62d945d2862d168d03ce5af8b4d16ba2dcc5c380f3173508a61148b6d047a06a45c1422f847a06a41178b87173a02cc5db44f1835e2ffa0d8cc11181e13c40d88c0089e3070c5e8826f04f609860d78bfc83870984278822d173a070c1178b8889e32ecc1168b97171e2ec45d28a3d174508b60e18b851706079c0e4c1b316d1070e0d9822916dd06ce11684f109ee070c0e484e9036513de0dd8b3a89e312fc5a544e993ee13a45858577161113a64f98b0b00b62c22273ccbf03363302270ccf9032e33ea268cd07063a3422267cdc51212370a255c9fb1c46126471243a393f60e8c72784ab1c990e8e1d189fc899339b40d18e6e847739d40d38e76845f08a45b9823b097e06dc5a74229845e13240dd8228899312fc5a641bb966a06ec4f88091166d13064fb8ced05de33aa25fcb450b8e2d1a25bc08700f912d625584b392d21372256c87313f1086e258821a895713c44fd44a58c7e047c251c64b02ed127631389f089230adc0ba804301e1100e4fd8497080610ca245c45d08be05d2063c0c3018e05ba20dc41b083205ba243c84b10aa05da18ec31d13ed047e31f811f0c75121643689f8890708d40ba448191b22a6c46d447f83fa289410044798e161c1c504446f901a05c2233c80d11a90e8e7268e4f074626944fc44638eca1d7c504444b914a227c0bb4449985a310a11ccc77047231e2223c7dd10e5111643a89f888872234549888a887f1bac35786770d8d10f671b819f1c7110de0bb87e310e9109e6b08d76882f373c0ce8dd0880f3964203440b94de136a204c40109ad0e7e1cf8e62880f0e7c73043bb877627e2202c9cb13c10d7e1fd835e87cb0f9432043ff8d9e1b5c36243f382a2054c41c43e5950e190a172c2e513f5050e36281430d85) (ReplayFast.packedGroup 6 0xd844fb4a5d86ca27da52dc8151a81295e407846e949f16f43b58a498e9a2a843a54a4588be05342284a4392fe1622520c48b040307ec01c8200947f31842788c6b190128f62b58926941727c45bd8a0a9477236c54b88d2890708cc2414a3993e61bac347857c946f220c09c837e946b170c39582f8945f170c2824a2d8bf228aa246c493091908a6643822918c231aa08bc83d10be045c0bb490b91c6242c23381709457241c2924a2983661fe40bb4a2793e223b42b5854e94471fac6f84a1f8b4e05da300c6010bfe05c250dc08f012a1ab21cdc9f90736289c1ca4a198f721d1a50bc81d090902560488094888f27e447184468fe31fc42264a15852207ea509c7f108ad284642180e302c205da507c5f30dbd146628c852c894719242514a0d83f601440ff46d98f761b62204c9fd09da102202dc05b13ed0bbe17789f69417265c4d28a05914a2e3a501c4ef106d2806279839293ff27e443d854c8ecb164c3b243a38b260e8a335c7c70cd512fe2c984be8bb31f1c2ec47cd8f9a180a4fac7c30ba527ae3e1827493cf1f344f2c1bb0b66325a4f1c7c304ed27863e1862893bf1f3411249d98f9a070a4eac7cd018127463e685b1837616c24e0c1bb0f9a172a4ddc1bb0f9a26c62d98c9093571f34139c1bb04e526963e68259837609624cbc7cd035306ec0d4498f8f9a26360dd84c918d9262e13d86088d27164c34944ab8b2612aa2d6c5930b5919be478866e8cdb23c4336428d8f8e0a32149c7c71b6a0a4a4c4c8f11bc11fae4788de28bd317942f4817085cb1fac17289f8930f27e40b887dd090926160c5818d02dd129605485730949259e2a68aaf0a912586036817492ab31dc1258c7892a327f439389b90a6525064fc83c90775249e3d286c292370a7c05e8270922706ec3e6890d84ce112413985151829242e40788e311a9242627b8d331203345468e48ff89de076423f48fd8e922a9c3a348b38196161e140858684f71f34058c27b11fa304c47d88b3016123f611280b091f706f460048f19bb6104c6ee47cd978e04fc5e447c38f861f344fc47c79b7236dc3e388e191fa27c2459c1c301811bce37989f8916317cc2df8504915b17dc2ba86d2914f12c422648a5974a04545d1489f87920ef244cc5f30bee05c23cfc79f13f1031606280f90c79220e32080bb0c7522064f8864b0ace1c0c544854e8e071c0c4f8487b95161112437c5bf0b1521a64f887a50ad60e0a24cc49913f5218e16d885890bf20f40ae883a90b30bb42a5485193e61bac34785808f2f1e5c421484d86ba05d241bc51109bd20d63758681042e2a14365448d891a281a419c6eb02ed07464dc85c51109070661381c1185106ce63b876718f106a60d981a903a10a6e2b6856b0a7d06ee14d856d037520c668e8d328e0b309c3828c28805315e4014853e837b309c0de8c2888a311445338454904722542dd8888903f37b46fe48198ed605da405c089048213e2402cc270dfe30a2400cc4d18a91ffe09e81fa8ff713bc26f47f998ee1dac63c47f7827a10e209cc74d02721d1a3ebc445024a12123eac2990552116218cc319062605ba0f0c1e103c605ba3e9c1d503ae05ba3e8cd671add1f3e61386f918511f3666d82e519b91f1e6db83211b711f0e66d87eb19b9116e2de8889025a1d3222cc45b08b11ef633b853c8f6726e42e281b902721d323c8c7550f211e7e3f1884302c211123cbca8510811e565d28ba30237046c09081748f231d6c504478b9b0e367208bc117019216023c1c4b109111e0606680b50c791df654e86c48ef71bbc36247739bfe383a3b8c18513e51dbe0d681748ecb1a4c2d6839f0bea1d7e13084070475116622c8a068ebb1d640bb471d8d5e1acc0b8470f98aa31aa385c83d155e20fa1bfc5c51112055c1bf86408abb157406e47098d1e1d5c3a740e39076038c421443793f20b1416185a9086d1c0e2b3864b09391bce16181770fc612b2373c6490b761902371c9fd03b21b8627984d68dbf170428246dd8952123424446db84fa0a5413846d78f321b5a283c50713f51b663c986d78d621e3236ac56101b91ae635c86b702e11b4e2b180dc8da327c42d3864905991af62da858c8d770fe44fd4095812a27c235ac08f07250f7e2f8850486430f7c47b89f8863f0c7c190816e8d5b27e447184848d4f12541fc821a8d4727c42a08a2701d11a866b58d848d3b35146ac469b9a3234ba2ebcd191a69174e2e985d68d3331f4648469798fa325a34acc5118cd17ee6288c6c84e709cc62145e3980a307a2e5c1af183117266028c188b6716c42e78c7e8b6313242e58c68899313242e48c52899309cc2d98c4484e7099c1398c2e84cf06bc1338c1a835f09640d78c0684df05f4061808503c601f2052c3ef014906ce0d9826e83a306cc5c981d10b622eaa12cc1b304b213245ca43a38bc60e8a255c4ab0bf51a4e2f185fa8d0b381470946799c06384a337cde51bed19b66f28df48cd736cc14946699b16368a333cd8d1b41197e6c58da08cb335846bc46359a763542318cd3b1aa518be69e8d528c530a14692426b993a09aa313cc9f04d5189663a8c888c3f31cc644461198ea322a304cc4b18b902c60588c3a84f702c461c426f972609620d9c26f03662daa137cb67170108ee732823a84c3399473540c18182308a112c0c11841))) (q (q (ReplayFast.packedGroup 6 0x64c0bb45f58bea101a59fc8e7167b178459dc90711b12ce64838abe92272c640d589128ecb2c7c3b2469d9aaa1a724f3c1ab1632279a32ccd550cb12cde6aa842693a306ac58c89d0938306ac4e049bb83562c644dd49ab83562c644d549978356265a224cb190891263e58c81ab131d262e58c898a84f72c6413d8b359896317a599cb1f073d101e58f8406966335546ae4b2f96323122596cb19188d2cae6aa8d5e8ebb1d5c3ae4b29827a13bc2194b2784723182592cc83189a1a52591c69713d52c8609b870c963f39544df8e56845331c41144b1d82aa26fc2284b1b8496091c0ba4b19987a076c61f4b17890613e258aca231bfd2c4e14f80d304e1282e34c89f4934b06ac4d28a0a96232b2c69b47f793f6125c3fb4b0f8f0e3232586c13b03f9269611689a4915b203c4564b0b93f605d417082fe961317ac36a4b0793d62c166408c9493d7278c4f549f593c627d2581c9e304b9189e4f186269603278c1354aff93f2268c2424afd8bc223b446e4afb819627c2576c9f111ea15ac2a9480193fa268c29b443993f604ec22f84388ef7321411484f110011c3628181fa8cef11ac23681748807309c3868c2882cf19dc1b989f902ce168c03384cd09a60ab44fb88e3030a27cc265805f00c601940c1871d15da1ce409f867b0d0210cc2018171086e12642b1877a95f3225408e888895db27cc4fc85a30e3a0ab4471881b15da242e377856912152bb64fc85a30e3a10dc37588350e66229c258815508ae151423089fa950b241c4c34167899619dc2698167099a018c0328067012a0a040fd89f715b212c44fd8a3b8846115a50bcd3f1a8202cc426481b95b2293233bc4cb00be27ec33b8703827a100a33bc373002e00441638167030a133426584d300be018c03381830cee2ba22bec5810afa016c0f583428cef27dc4fd89f911c627cc0c3870312da26044bf8549055622544198907141e261c57b87bd0cf619dc09f86f3146610cc21a819108411c0e4fb81870e06206a4c3c89902e2203c46c49698d962a14364490b8d8e2bea40dc9f911c6241c51585890bfa226440d80ab014625a4411481b93f2238c4f9890b13f2238c33b881b15ed25a64b482c492171bac4ca88329037206c4b88a168cef27cc33b812f0de60bc42b987c50b01206e3638af7103625c4356470393f2238c4f98973090a15241558895106628ac2c48899103a206c09886c682cf060c033806500c6017c00b8011058e0dcc26984cb099a06144f98aef13e227dc0bd890b02ce27c44b68a4082cf059c4c08a4082cf059c507871c82cf27e447189f105562b842a48893111e12142b58703027e07240e586cb02ce206c3d182c91412272c51d470393e215ac4fc88e30866126448385e1141e2364381880f058a10fc4c34995815202b4379490b8ad627e447180950b4216ac2d3871d15fa25a44b8896d132a26644b9886112162bdc09f843315da12645798af910652bf64fc85ab012a15ac4718afd13f216ac04a856b11c6224c4488ae115da04fc0e581c90d96059c3d186070592079c4e58a7895fb11143f18ae115da04fc0e58afb89322b6257cc3f311192bde575853c921705c42f5890a95db10cc0fd849915d92bd63c7879b1411287e50f89f895c31bac4fc86ef15c220ca579c6ed0de20b22578c19702ed2bbe4fb871b8d4e27ea36cc9cf0e361b62576c2910d89287e50f82c495d705544534ae9939e28b2520c017002217845204a2193ee14e451080f295cf34fc2438d4095cb1a043ab86eb0a892a063e287b705e11b464f8849d15021b424f1cca3052232824eac9e313aa2b8e5298c1c93ab275461a4a53984e30a460a8a5318252b862d382c495bf03e40bb46578cae19740bb4a5594aa07e251bc5c5146d2b762e288828abb203c2ae4adb93fa0a8c3704ad9881a1e0a56bca6b007600cc05b4ad58fba15ea3c6c5df0f1912764f885a70c921272208c40f08221eaa569c90711a5297e63b824718f1189604189848c2318943088c7718f231bc52f8c6095a3238c46e4acf8a9e048c2a94aad93fa14ac55685308cdf34fc4298d408cd719ac3374293852619ba336c2930cd927ae11589ea93bf277c61a49e393aa30da337c7eb0cdd1f0e4f187c3050b0a146934acd93c6348a565c9e31a412a9e6d8828c8f57035c553429185221eac4f84a7b93f2238c3ee880d1422111a520c2c714f51086210842314812b2614087d304e12b1e2d18a0e90c70c4c1b688628d6b27e428186b48a33144428c48ad8d6622b2252c0a709491c661fe886287bf1c642d183de958b27c41e482e2956b0c5455a496792ce27e2561c7cd0bc52b062d084058b86101255fc8e70bc2235a545c71515152af64dc852c957717b455cc7b70e4e1b5a55ac40f10b12abe6d7828c955726e44444aa781b205ba551c0cb01e11ef634687bc906f079441b4a9983b22a5e14081fe9517168c5174a8987d60ef2543c0d70a85034e06780d302dd29fe335866c94fb298452e8a0694cf299c25d89f880b7016c2bb89f294f70a8c4fc890714f3239c46b4033806600d40ff4a759b3229c64c48dab0bb129be471823c807700ec02081fe94d700dc01f81fe859b27c41668a81093920ce377883294d31c94391817094cf363c1d48d9094cb008400f8795045a27c252ecd3f14ba3502530cd411a7e) (ReplayFast.packedGroup 6 0x112c0c8841097c3023c5fe4b9593fa06dc2044afb862e206a562cafb15892e2618b8b7496530b945944b7586de2fca5a7cb8913f909fe27781d904fd2a4e2f0890707c9277e4ef8c2713aa2764528cc0114a230a2501c9f911ea2dd24d5c1d31405263e4d5898e949b2f8c4fb486983be2e522f2c31717c1177e2ef85e48f372d3c4fc440b93fa102c2bf42cf860a0b3a3b7ca930e9d12d64af879a88231dbc6c743b9803a00640df43b58046007c0df43138ada14fa013c539004e0d0a12aca4d091103664df84b480d70ee460680cb13e222e460585fd059a19241da831d01ae036420d818513e6032c4f889f717f212c418982ed15b2206c1728539030e09541318499064e009c03588690ad620e44258487106606540e5817513f604fc21482008773303406589f11172302c2fe82cd0c920ee41da89fd030a27cc208886f063a27dc607497b83b626fc4bd857e982306542254c0b8ee2032c4f883b911720ed418e89f70822302c2d085a7181a303e42c82ed181d302e60589f7012a30444fd4c0f85ca27dc18e84b1091214e40bd83270ad6303c52b4c1193f203641fe87ab0fa62c8412a4c0f849214e421f8b9a981727dc06589f10b3e16ac6058183181b1eac0c54c0b901e05c40bf87ab13f20ff44fd4c0993e200a42f44c0785221e641384c0580b62fe2523c457148e114a3b7cd9114ce1dba17cc7290f8a0a9414f82f90d2227ca601c67b14792ffe16d8434859f0bb41674bfd83b213cc5064bfb80ee01cc03a8a84910327c4476888097f327dc25882ed06851b5e36b8174931f263c3b24bf792aa06fa424cacf1065211e04a8a0c8e0727ec38141f19092211c0f8477b98aa31c43bd498f934a1f3460e8b6b18ae263c5c089d097eb1ac441a4bf387922ed25f8c9fd09de0fec26b4bef8f721eca3fbc9fb07f2122c3fb4af58d620edc57a4bed863a2b644fb4b95801a0a8c04385428383241c5ca41bf984e30a428a89f3038206fa591c1db0b0d279e14081cd123527464d287cd183a2dac2e4844916e631344e889e7164e2c8a576ca5f16f921263c8884903e11b5e24582eb08ad1ae62d08aec8bd32f3456b45e58f761b5a27fc493051e13fa0a7c8f50ad617943ee814e8bcb17943cc86b90bd204cc361414f829e20ea5f5c8e314ae16225f4c42108a52f9e59b865e8ed31da40bb499991060dfa3cdc79b13312f964838bd097c72da41308b5901662d145054be1863a238c2404bdf87e6222a4e3c291138d2f7637786c697b7268c21b4af595ea1b2a56fc9f115da15ac51385a702861b1442f8ade88f3224c23c42c193e2177c3cc814313e21e641604ad789062b5c0ba478d8f321e325ecc9fd0e4e2af20dfc1bf02e92666479899894ab17e44838a5488f3223c161856908f1295652b8ad0938f295450a4999938e266429d4a8b80a607e2070c0e1141917fe2ff8a8a849312642444245849209140ba4bd782260fda5eace170b5911e623c86c497a71e0406286c695af022456b4bd191c6295c46c4bcd84662f325e7c06900d628825e6c13b08fd159e6408b8c8a9f27c42b3864b0a9d2f2e2e2874c978b353432c4bc3942e064c5734b958b8a22225bacbc3143d26f64fb8d2b09ee2dd229ac905137a1f0429a431386262e525e1c7e313fd2f064fe871710012efe5148b5383222d1227fc4ff16a52ef63ee86ac97771edc3888708969f16a45a74bb98fae28442224bb79b322a9a5dac0bf15112ece5668d3696ff2dfc57347098d1e1d5c3844a9395261d425d8c80d07392ebe347874e9737121c41c42619a5627dc68f8b9b1a66345427b8b688477098411d47098ea22a4c3844a3f947e1d925d6cba50cae2e8a5d5c9970b912ea66a68b90974f0b1c0e74ba189e6023c0ff4b9f9a2a2e6a5b9cc4d18aa17ec5b94b9d9b1236725cdc5d716632cc4695869a973331344ddc9d114162c9c4dd4b978ae616125cac37710b121be04d807310dd2b564068ad48f87189c3e14b3396021f0a4f0c62713c12cae58089e084c32ccc1304659965619625c9cb2b1ae92e465958d7293bf277c59749d593aa2cba5c6cc9b16052cb66198b2c9613126415e4995815e265236cc5f90db1218e4078b088f7b1abc3de43fd87fa218a5c5c1df010607ea5becba517462df43ca4a198b8a28625c4c4ef09ad2e1e6ce8d7b1b0d27d6173854a81a30344040c097010126ee4dd89f488e311c470349eb9af6360a4f3c9e713d52e1627787fe970711242fd4b319a962cc25c0c4f119012d9e5d28ba316ce1e525bfc195142d2df60cb865696ef12940bb4b759a662da25b9cb2516e308e46404b6f99322c0a5b6ce070cee38225b5cc31165920164028a289163168c4584b699a922cc25b3c1950cad16362db858c83bb07740ef816e96c7238c2c448b18e2a22c2238c4711c112d862248c5696bf112434a450b8a16101a5aecd1f1a652d6e6a48b311add2d6669f835d1a812d5e5a2819714512c9662b8c61147e31ac5924765992a27aa35ec44918ae31aa040c0810a8511ce33c8a230ee61d92238c47108e605d22f8c5f10d7915762b8855c87bf17041ef4b5589ee3452594cb2913f52d4e1e7852896a31a6c34e4b4f912a259a437c38910dd2d36348853c8583128c1604b4b982627cc4e08b498a2a11225a3c5a110dd2d1663b8b1b18f12d0e48388dc9683)) (q (ReplayFast.packedGroup 6 0x36e43e18aef1a2a23d42b5824915962cdc11687bf168e2aec2f088ad1b6a338464686d101421a4421f8cd3022e2b9c68e8ce91a5601ac4668d331c2e2da46b785ad16a226ec5c785c51b7e312417c81cd180e27c42b588f506f62b7c35c813314ad36d62b586b31b691ae64f885e70d71344e1db8d13141137061fc84b1062e095209ec1fd09f20a4409e435f86be27f26dfc72918a536f65d48cb31a760acc5a28b069977304c65d89f29b73159c65c8b8c9977300428a8cba9b6f168450745ad9bd21a846b084bb0b59280e1618a029b6b1abc1854db386e636c61ba89848b5b199c3368bb70b5936ae6bd86691b0635846bc4da98f9a310255ec9fd157916b66fc89fb1bd20ebc2d6451787d2145a6d0c5f504752b764838adc9b3f0eec4d24d9782aa33e2292c8990a4926d650481e7136a07026c9c2ef18e5362e0f887969b03199c5ce8d78877723ec617408b93f2022c1d483ba88e7197c3c58a7f08e535f61d78d749ad337b46b44403975232cc5be84029af329fc55785ad8cf22c543498e0f047616b42fa4d7594461a126b4ca231c0135866c48d9e8cd3361c3344d5d9b0e367a561cac30c3d09ee13d861e9317262c30f4d53958618426a8c27b0c211a4e72086928957390425545f59c8217d26a5ce430d25352672185f495f3273c4fe4a0181562be20b6ca0113f105a60b68169109e1d8423184869a8b01e40508aa497672ecc4fb4d3d8502302a683c1d917e131f659b86668f232c743c8470b820e1e0438547918e221e4227ec8e318f9124e6948c10850f124c27e83dd050d28fe6758a0a8807341c51f41bf8e0a100c0df4ce599ca2e4a69dc0230042285a694c0a3014e2b9a5bec0ad015e2b9a159c0190036285a052c0a5056506fe57881be88e72abc7218472876b0ed45be4d2785de222a692c2c7135533b6600870519d934665988d6e9993307466447918f221dba689c9530d8934464fe840d174d343e6b38ba89a1b2da45c94d09862a1c625d9cbb3196533a668e8ce89a0f28645b04d0596c22e0a674ccaf19cd142e68e8aaf195e33a225fc50b1c2e12fa681c8ef0792236a680cca3028532ce5d4890919652c2e2878509140d1176258845c887310e45854a01811e28025edcbdb13f1271e3c989c6992f325c626877a995b34746564cff906605dc2b486c099f717845154bf58f262fd22ebcd1f0bad2f8e2768be299f3113c53b845295f3028c57c82c499ef14242728c649517241c2fc87b915b9015e02b8a8a99eb0c5c3c14a17942e27da679cce5196133c628a8ced97562d7a586c233161933ae50c8b5e99d336746c38ce7996633966958d3299c315ac456830b94ae0c2c0b84cd98bc223b446c4cd791da2cf266acb6f162126964d28b6b165a294c6184c0b811e302a669cb83199f2c1c3b28cb9847232e2666c39700522582665c9d902e730040b94cc996d623ec4cb4cc796be23ec4894cc58962291a660c2a3197932fe5b78c468a1b14344194cbd8a22074c6344cbb98622d7a65ccc6116bd265e4cb8b6b165a294c5d54cb79936310264ec98b193932ce6a78b909727353c5c94cb19a9e1962566cacd186532be5668d3895972b2c6194cad959634e25c6cc8317191d96641876493bf277c62c4cab93be316a13dc9df04f527564ea8c58994f275462d4ac393aa09ea489c9130d2926964d28ac28f9b26943e64997932e2b0a651c49918c707ac2444a55939e2952625c6b71895312662489fc9577273c55d4c39860e318a607cc3913f926ae1fd89aa801f003c6074bbd93f222b45de8170994322443f78442993f0ab421b4c9d8c2230fc5994c9b932e1f3264bcc6109e2306a648c10d011603c2645c9d504f6316c308445d87f21172644c499180521a60098868979b2be425640e183a62f3206fc2b701be03825ffcbff13f5321e0e987fa8e7304fc04a8739142932061d483908a2f145c12f4c7f8042006414084830112073427c4c7d920e1202219c6c5027e12642194c75982a27f2639c5c5120e2212637c9f318db1d9c34785c50e912b3e4f8856b159d1c36047870c98d313cc632c40d09bd318e1e68bb498bf282c1dcc3b908062d5a62ec2ed1309314e3df8691037131460c18984989f241c0da4b478e562d1a360c6c10d8d312e39687bb0f1931264dc83890a6530562068c14988f34ac4fb8c330c6a2d545654c458fa60b62621c5730a8d2f2e4dc8bca988327cc6098515185d30fe3bd8b6e909321243624c3d873a177a61dc14901c52d2e5a5869498233044208445d85d611745234c3989de0fec26d4c338c5e34ac69b4c31934a1722111c9bf044530be60e8b6a985b0fac4fb4c2b8bc22dea612c5031799308e1fd883698430734140827092f71efc2e2897a91fb1efc2e288fc983731bc6424ae58d1e2b925a0c9fd03ca30520dac7bf036928662018b408c57239c2d5862a844705541118a18983317144838156982f1ee42e281388fa312ec3e84c1593fa14442054ba7974e27f24fac9f71a56285c31a430b91ea0c2a16ac2d513e92d364df89b909b52a9638e8b4c8d832a943604c0f826e005c0ee84ef04013036010802313ee0c2414e82eb096228824bdc75112f61d2209ec13f027a0dea605c3c905352ff605480a3106615a43624b418e0a2d040df48b383b222ca5f1c1b709bd0a1e14385288897) (ReplayFast.packedGroup 6 0x2fec66b831d1355308e4fd8b9513ee142a5cac18513e6272c4e2813d116226e438b88e31b7e241c2e28a57130e29243ee8d8a827b04f44fb4b41906233b44c7413d827a27e44fd8b9513fa10045a04b95939e04f44fd89b907f22a74258818513e61efc2e2890718e60bbc523846115ca279c4cc85fd18412a76110821f1b26229a3aac4ed0546308a09ec9f7027a27ec4fc850a8cb7335c5bd450b93fa06340c582a31a122e5209ec13d12ee06144e589c513e605ec0c3871713d61efc2e28907179630641c587550eb607c441985730ad2151c32d82111a262a740e4413d93ee061460989cf191a272c4e28d6713f627cc0bd83f90962300468a84f118c209ec59589d90a2a30bc6538c9716de2b2c4fd83af1bf226e438b89eb1af637a46d287bf11fa17144838bcb18e605541c581f105de114c2b4813d1b022dec5f38c3109561af4285473793e61efc38b8737179533b64f38b8e895729fc2554b3b9b0635746bc4b0d8bfa2cea1dacb8f18022eac67683b49227203444c43b5971e2d7c1da8b0c88c72c445d98831173e244c53f82b31a52118c2554d8188be1184572844a9af32edc6bc4913993e29fc5ad8913095534665f38ce91a3135e633684ab962a35d42554a3f9a762df46638a3e9aa3331c5054c3d939e30f2255cbd5095636826a5cb0707723322534ca690b1a05c268cc78b1911338658a8bd499a7277c6a84ccf99563542664cd05199d331e69d82b3168932be3c5886f097632ba285cb070a150e3e1c78d669963175c68c4b8d89762e32657cd6716b51d4e3ae81770d1e1d4a644caaf052619e46018c890475327e6bd8bb099132c545ea8d48826734a45be81328a2f12f4150851698bf1f346cf8da8988732dc64d8cc88957383c2554bd59c1e2f52601ce171a951a4e70b86928747385c1d14bdf978a19a25d8ccb10cd12e7e59b866897332f1432f4b939962197a5c6ccb10ccd2d2e5b0822896272cc45c94a01940227e2586ccc71695118e2318aae806327dc018871a8ed327f44d187171579143637686f10a19118e608878a82d312c41fc8254826734fc6a0866f02d2118c3b48a08806304cc01844939a76124a099c9f70ee22c4c0bd89f10f4a23b42b5838713f60fe42588b0d13e21e94476856b070e2b3c44088ad19ae0df40994b138bc227c2586c31d101a295c244871d191129365cb82c287f727e41fd8511193d27ae2de8759149126ae2b581870492300c185491390de2aba1c3c9f10b3e0e1a437c9eb1ac120663b3881890b7241c3734719989a32ec0c24633989a3004630891318be2e622d6c85b0af5153e15383c50779124e159824514f911ce0b88a690d221dba1ffc9b9038100c6018818487071fe40df43798566124a09ec64b0dde310a080ca6b02e900c64fd89f113ee00c42b588ed07fe0de40c585e107f212c44f986a702f6040418b83fd0f56061c1248985027a12dc2a78383028621242e389070c6504066268b791b5231544f989f7006214544f889fb07fe0de42d68c8d182605ec6008c3119a61f344ea877b16de1a9c68a822d02022e3c4d58da5193a2b2c70b818b075e37a40c68cc11af637e4239463386c62f7a080c9f107f205ec35385ad031607342f088ed0ad612c414f8907167a061c18e824901fe153c1c181431092289c1b183f30c66222a07fc291180e2c4c08080ff17f10ffe4fd89fd1a0e36ca1bcc9f113ee00c44f988ad11da15ac4fd83f909621a9c1bc831707fa09244c2817d137236fc52b817110760524639437993f627dc4f989f106f20fe40bd856b09620ffc18e8cd687ff09243df85e10b8a2b7c6278a93146a21bc30783fe86f32de43e68c4d13aa36a43bd89f113ee00c44f98abb191a2dbc64e8c5518c231ac2f088ed0ad627ec1fc84b10d4e05ec68a8cbb15961d9468e8caf19e60de418b83fd01aa061c124898503ae12dc4dc81051832301c424437993f61a9c68a8d1d1c2e32341d78de913e236946958d7b1a66335c56f8a4d063a05f467289851bf21c640b38378935727cc28a89f113562aea56fc8ed1b7e280e52b8b3c935732346098b7917321f46600817a886710cc4b444739a3e32bc67984730bbf26f45cf45ad939e22b44838afd1762177a09ec1cd0a06301c4c28087096e082409e447399ca0de63348d791b560b063e8878a806337a44fd89f7189a2de46d48c550f9a27543bd8d5313e227e46b2803113fa13bc20084b1075e0d7c6308c6b1a0e07646bd84bb169a385c353817b00d6345465d8da5167e15ac4f08b8d18320c741248acb1a56061c59b8b11058232346de8df908e501ae1bc8377130900c64fc89fb13ee27cc4f883f90e3617842d689f113ee27e4035871b0ad623d44f981d913f613bc1fc84b11356144408b8167167a2ce418e897f12da260412489851b6e338401887bd161a04f4501823503221b5a2d6cb471b7e33845f28133893233d208bc18b031a3492035c9fb07f20ebc4fb84b113e614546b289f91bd231345bc8da918aa1f344ea877b182627c40358da511ce2aec6468c9d16de05ec5a385e118021b446188cd3159a2cdc25d8b3d1c2e1a9c18e8d15049215ac5f28d1d19d234ac21f8d3315ce2da46b78df91b0101ae4fd83f913ee12c44f985151aca27e46268b791b5231543e689d50ef6354c60989f1062e37046008c311706)))) (q (q (q (ReplayFast.packedGroup 6 0x23fc0d889f9012a020c09b84b512ce0c7c44a8893111e224441989690f1e2fcc5facbef05852fce358856904f6072457a8ca3034f0b240d34b2981b207642008281092e2e145948a1a97bb224440c8baf05852f5e4fc8b7f142e22543eb84ad0a0e211a5cacd051729091e4df89b9181d088e1ce81750bd204ec23f89b90f6e091c3a685c308e507e62fe85f904e1013611184528097013402581f8932f0364018462b932e27cc60985150c552f064ea8bbd8ef6306c5fb8c2e93832e3c6268cc9160e2704576c1b315d92e5e0ea8b20972b31342b383b91b712b0e5618d5309e231344ea4b93811204342bc4b678f8a1edc1384b4b93f20f240b64b41875e2f52454c969076e22a42864aff96ba34345aa8b128eab2e644848b92897f304c3aa89f287470e8c25f823a949b2d74522ccb116aa2d6a4dac0cb1a7903660c289f301b21a3c3ab808b03161e440c289f301b211623c8c9fd081a0634163894112f511664dc87170b8a0f7a06cc08b13ee0c5c258818b030a27cc4fd816907f2061c0c682490e6e03640c289f313ee12c4045831713f6061c1fc816904921cdc3df898f13f211643c889ab85721f3a22cc9b913ee1c5c2e2818513e61efc48d890708b2116a06cc9fd0a160b1c4fc82c3080603640e0498f85860ffa22dc45b071525064fe81e51a21246e0c289f30db227f240ec2a717e51166045890713f60e9e18b84b10a2e27e4065828707f20ff44c2848906e2078c042826f113e1b6c4a085c707c6116424683a71a4e33123e7c7170eba2f2a3aacc0119e1117e4f986ef172d100e0f089f8827b27cc3df8a391499022e4fd89f70d4e022c09e8a2c811704f404589f90ed205ec09e808b13f227dc258840d0806238c0c289f308be28ac5b188ad0be60c744068171030e092421fc43f106a207439d8afe88bf1d5404589f9080627ec6bd83af180207944d1879b1bf234ac25d88e307f62b9c054845f1bd11d560bd808b13f2100c38b89f709621034471818513e61d5418e818704921df639b8bdb0f7e1c223aac08b027a1d4e5b189f88e6f15a4377877d04f5100e0bd84028c572eac6644403991a18ac04589f9030a35944fd8de90805022e3468ae901151cd62fe8a2a88c7291436b408b82f61a3438b808b027a1a340c289f30e6a27ec4fb8d7b08ba34ac68a8c8d182630044ec8515185e33ec5bd8c3119562d2c5b78ccf16562b2c1d78de91bf2369439b8b8f08c61a3409e873513462af2231cd6708c6263c15c8b668e6f279c04547358d1a022c35dc79113f5022e4fd868d0e2e06144f989b913d604f435d8a2b1b7e241c29288fd0f7e17cc52b8d0302aa2fac4fb87350b8a241c25881d107fe0e2c17787f10322114c266808b09151cd639b852c8a4b241c292468d93fa10344fe86e31b6518e662786379b7e22621efc0af0156029c3df8752857326e460c427b8ad22f720f0c8e3086d04f64fd8de9027a09ec1ef817b135627144e581e1120e27ec09e827b07be26ac1fc89a3030a27cc34086eb11c625fc4c08511158e1ef44fb89870f2212c456a8bbd14261fc423081550e6a15120f0c3f91bf234540c289f317ea32346098c0113b231046678b2b19561a0425d83af0f9e02bc47189f71a5611742588b6703c202f45868b8f063a2eac1248187169628f441a8b6f16f61e845658b111369078605789f708ba2d9c2588d2b11c60fe46fc8d15030a27cc5fa8c8d182630044ec8c41199e2cac65586810dd612ec1d787cf032a078418e8249030e1b1c1408a3d106a1d542b68a5b103a2dec3d08b4b0c6a2dbc58889b5171e0adc15c86a315fd078648384bb075e238c66b88d916f6061c68a818513e62fd464687cf180227646208c13195630c45a58b6f1622333c5958acb0dd620d414887a1031a26d45c786370c72246c2c081e10d1a060c44c49b59af634546d2898f10622e4c2558aaf0f16343469f8d410cde213c4da49ab93f60d7c13d4755975633b21efc13d04f627ec0c289f30eaa1de454d89cf0f1227f40bd81e513fa238c1ef8be50cf60bf463a83fa8eab04f413d862b134612ec4718de913f634ac0bd8c010eaa2f6c0548d291bf20ebc6bd845f9b4a3454646818513b231046458b2b0c6a35945f38a7f0cf2304c65589f30a2a117c5d68b7b18622d2c5b78b1117521e2c5578b1517aa0e8c11d84bf1c16207c53a8d8316822d6a3c8c3f903ca13b428884df02ce36c23aac18513f609ec09e862b139627144dc8187031a062c3aa8bc11372238c4f9890707fe1efc4588c1918e60b0c286814b0ae6261c34885808c570d7c4fd445f91c616ac2f0856b0f4a0aac22f435986b22f5a2ffc65b1b5109ee0bd827b1729117e251862a84f7308c0c2813d1bd227ec1d78df9097627f42008d651a2a304c2788c6104f630044ec89f30a2a30bc6538c9713c236944fb8d2b0962100c6468b0f13921dfc4e685ff08be304c60089d913e6145461788e30d7a30c45bd890717f617944d5445f8ace2b2c588845f1752322222fcbbb1a7e35043378bc315ce213c22f879113d534265658d18880727dc2588d2b075e37e425d89fd0802345460984f118c209ec60089d913e614546178ca7192e27846d28b6f1596100c644cc7d19122e1a201cd151802276460989f30a2a30bc6538c9716de2c444718ba91a76100c6188b7b1162) (ReplayFast.packedGroup 6 0xe6c0b6806f0fa9022e21080310316063417889f301c2003c4fd84ef011610046df88ad02e2060c4c28083153203645d789f88843003c57440e181b227e435d40d993ee1034070800f13f606144f9803101b20a0427784b103b22fb4406880f031a062c3e6803101c2003c0c284210e8e2ba44f347478322203c406838913e602f454089b90745108600780e1101e20341c489fb030a27cc01880bd150226e40ec84b117da0364140842115d231cc2e289e705de365c3a347cd95d218dc2888c8702ce031c4c28ac901062e2c27c8423040e115231bc9070c7226e41c487bf0ae6027a1d1c907013d03865778907001e2ddc14081d9081a238c5b188d9130225dc2fe81f900ba05ec0d88187031606344f989f7179e003c0ec8b770502241c47188d91a2a120464680d9189a33645bd87cd13aa01746d4877b16de17f40bd8637195a32745668c01182630c40c6818b03f2369420689f71a560c5418d8831010635ec25d875513f60ebc27c8baf1aca33a43c58aaf052637a46ba8df9162a2f541d18e0b103e29d46c180e104fe2b545c74bcf896227ec1248bcf17bb14446df809f18e630ec44c4bcf89de07640078b7711c6236402e89f316c617f40d88977130225b452180d905021fec0b382a3130a020c5c584f9027e1e7a5e6c0d918fe122a56ac9e718c11e7e41188e30f3e09ec04f8177040e1ef444c87f115a92ebe151886917c60416082850f00692dde59f89f0953b09c40c580c684b7096c3c280d905022a74047825b03b627ec5a5c4f9031a17f4138858713ee062c153831707fa207444f898507d200d425b4a9d953a003c4fe825b03b6061c2fe828104e227ec2c380d9119e234445f88c902f617dc1c48183130a020c27c83f903a227e465089b90f8a27cc0ed850712de16b40fd8149027e27dc18b84b118de29ec124827a83a32ab40a581d0953b096c0ed85f9153a0ec42fe800f031a27ec4fe85f716760a0413882a101b2279c0c289850106311401a84f8953b096c2f085fd001e27ec4fb89fd0bee2a7404189851677060c1c44a9d81b20a040ed802908ba2c5a1cec39d13f9096e12d89b9001e27f212dc25b15dd21ae35389f684b7061412d89f68c6f2ca42fc8c8c84b7234400789fb0a66104c29680d90502096c1e4808f136a2e5c18b8507119e22fc2588249031a20ec15382e510d60e4a12dc9f90bf223440078533082617f412d8a9d1841096e4f9800f031a17e44fe85fd1676234400785330826061c296850713fa096c04189850c6d096e12d87bf062e05ec25882490502036454b81fb05fe04fc13d898e96772b2431bc1830c6d2ca64f98515180227646208c13199230ac6184b099af612ec59d45ad8b5a22322aec55d0de529ee1618bcd02ed29a60c2851513e526ee2e282c3155509fe626827e932b070460c850d027912fe48385730b8a191a052c85b16ed027e2e2845a80bb17f42fc8586806b01741048035013e029415740e189de304c6008c4d0c5627cc28a8cb113762e945d18a650cba04845ab8a0b097e31840708a170c5625ee5ad890b9a5620c213fcb5b147e2932007c03101b2076414080cb04fe003c223c9f906de13cc1e48ba1011e2f845628b4b007e3332007c9fb001e111c168c2c30316063448382c709de07642e282d0888f00c406c818513e61004223870b83b20a040c3818b031a0b1c6928b4f1b7e1ecc347897b10a21cac3b3857502e213e40c18624801f00c438588b3001e2a2a385c187001e27cc2b98447120e202c4f986150dde111c00785730eee2c244858581006209fc316c0a70152241c316865717a62b1409789f90e16032c1e682f712e3314444c470b919e1c2a485c00f0e7327cc48385730e71202e31e85c48eef0c5c4fb473993e606d230acafb13ed111e018843581962a043b8427f80d627dc0bd800f006206144f983170b8a09fc4fd8401019607643fd89bf030e2a042f089071526266430a8d01147109fe30b8a92801f003c01841b18f8a1dfc178400f93f627dc1f580d500d603640ec81b101a20a040078319077a0f3c1e1880b08021fec5ee41b1880201ac0ec80d50362088e4fb8317176a0f0c17882990ff613fc5ee41b180d603640ec8401169e045c39389b901aa06144f98a8109de0a040d88a4f0d6227dc61c83eb17120c5c5da8abb13f2238c17f827f032205ec258848b049209ec5fe813f0e721ddc21a8a7b0aba2f3c11142ff8d1e1d9c3a7427f8de605dc04a8197141a037c0ba8541009e00bc1a541b180d603640ec8401169e0bfc4b88117030a13bc1408ba104fe13e447f81b1010604dc4fb831f13e61ac43938d45012a2ca448589f911c626541618177088e12b430082e514d205e455a816e96531c9c5f742ff80d603640ec8401169e045c39389b901aa06144f98a8109de0a0459486b117e60bfc219cb8913ed0bfe08b806b01b207642008b4f137206144f98727149e2ca435880d515021fec27f84ef050227e425a89f7062e273c5da83c30fc6029c054856905fe2ebc2b486ef0e4e1ac420084ef05ca1f7442e843304871ddc517855d08e6090c5eec6dd16152ebe50d81fb027e33fc17e81c9194614d63c7853503cd0bfe0c880a9014e27e44718967088a025417281fb027e33fc24c82fe8fc727e44718a4f17ba11143f18819175e05da5f9cba109f2)) (q (ReplayFast.packedGroup 6 0x634018833f83160c3c4fc80bd185a153a170c9f3001e32344cb8c4d18c22c1c2fa8b29029f2d5c4d28b7a827f003c6468997189a334c5998c4680df01bc33540e180ee15d4601400f93f627dc170800f120e1792007c00f13ee12c41fc84970911003e170818513e6003c587826518460cfc5fb8b8714aa2184507400f806203841408031150a0b840078d65075e37e46f485f9132e31340c28c1313be30044ec89f30a2a30bc3bd8cd3161e07344fb8d2b027e29bc258801b056635ec3ca84bb179e2dec618814f0f86311c3538be71a2a2c445d48b0916b620c44e88c0f18e62e3c17783eb004d04fe01884b105c2238c00783f90bf206144f986b1132e2c3c58b85e9012a02242838967090a05d423188950fba065428c855d0739003e5878a2d0062265c587818513e60734047828101c20f24007850305c209a46048aab14a9038622e89f6801f00c44cb8503011e0fe40c289f30d620b8458780e105022a141e487bb0f1a108400781cd01960c2c1898029138e302421c813f032e126457442e1950a00c44fc83c90d6a00c414089f90792140c04782e10e5e312a35ac6b504ca00c41408997011e2c84153818c9897265c5e780290af20994080ca0d02012f3e483818513e622b45878afd101a2f3a4e8cc0113a130f60188b0f13cd17c64fc808d1901003e00785f09877003c21dc43b13f9308e0078bd89843003c5f14c17801e2f82584c00f1611303e0078bd49807003c31cc63913f912ae00784aa979f003c5e74bfd801e0ffa5fbc00f15a92aae0078aaa94ab003c52a4a85801e2a123eac00f0fa92fce00787b28e8f003c3a34bed801e1aea1cec00f07391086007842097bf003c1cd4bd7801e05b219fc00f067d2f36007816681c3003c0704b99801e14da5cbc00f01b12d06007808a961f003c57c4abf801e14b2037c831162235ec0378a0a95732b2c6568812947f27e46b28ce915fd282e6bd899493c32e3455149a58c9612fa4caccaf06f21e2a402cdbd173d091e62089d90fa1051666a8dbc80df3134664883108be35445c9400f95de091c6b289f9001e265c4fd8de9189a369468a8145100a32346bd817b097630044ca89d918c227545618b2b030a31043bd8df916de0ebc0374995957227ea0a2c145100b05ec4fd824713f22ae44024145801e26545bd824713f234544cb8031189a3234534817b030a300469589f3182618ac4ec89df185e2e3c3bd89e716de2c440a2499593f62ae40bd824713f227ec4028c61191a17d4454cc1303092016007840109de07645a689070b8a28b427e8889030a27244e687790f121e1c18e89f3132a305c65184788c6731346868a3f162517d64cb8c4d13490ed66308c4d076a17d21c7c38f1ac918c66308c1313e6325c60d8805185d17d65c78a0b15da18ca204cde913f635a46be8b410be905164fd8997189a334c4ef8d7b048e35946f4851518c234546d284bb120e1efc59f8abf063a2fb44fb8d2b02d212640c38c0113b230bc3bd870f13c218c45f38a7f159a2abc3c58dbd191a2c3c0ec8799139a27240a2424793f607642048db2828b17145c3888f08f222a44fd81451572091c3a64b878382091c4fd4aff89762e1a409cd7b15fd20466a088131a8220445eb4b95897631f24e8ca6913a119ae557866b15992e4e6868cae95ff2e645ef84bb1a1d2b366f489fb1bf20ebc5664aa39ace35ec5cf49a5980226946188aa295d320cc3604acd8cf233842fa4aa38e1e352a349c0c3002a31122fac5f515d21a4a037c06f1a11270662f89c092d72f3401844bf8f7e12fa3e6c0cb0e691d563aa89f68ecb0a045514719932e2e5a381c1d7150d117e57f89f68617265c63f427f932e31344ea89df1996304a0a7cc4d1729017e3bd8c9d197d01360c289f706ee09fc57c837704fe2f64283805f0e0627cc1bb827f00620db44fc828112a20c2c0338bf307d6018c03284b1004e0924026814f0f9901364fd8377067e2fcc018806300ce1cbc1d88b9309160132185c27f00ce0ddc1b6845f13f109fe6bd836d1aca27e425d8c8d132e313460989df06162dec6d4877b16de32745f9803113ce318438789fb02f61c643b28acd17ce30046188de906ee0ebc3538d1519d234ac418827f1bf22c22185cbf30062279c1f589fb06da27e41bb806500ce1a9c2b584b1030e09244f98bf900b625ac4318ad506152fce0188065030a27cc12d8bef876630146274bcd979a291a51cc7bf0ee1013602684568e5f032c018462b980218aa2fac5f50475117e187818513e61ac43db89fb092a318c51c890708be2fba2fac5f500de35222f8c9fd0e5e17c25f7c9bb13f92f8e4c789fc97c318dc4fe4bd5937227f25e7cc3d13f92ba60378c0287ff0ffc4fe4ad59b7e27f255cc06f06bd2aae62589fc94ab29544fe4a8595d227f24b5cac113f91f5655589fc8f9b2ae44fe440980de10223d9c7b313f91d1e0dc89fc8d770e244fe4421843227f21cdc96b13f905b639489fc82cf1cac4fe40e18e5e27f206cc9cb13f9022e4e289fc80df0614007803113e603844dc806f017a17f439a8c4f13021efc48387b30ae60dfa037c9fb084213bc01881d9080227cc07082f1011605f4039809b130a059c26f80d919ee143c4fc8637011e0a1c16d8299072a0e6c0b6806f091910ee6df8a84873727ec27780310876) (ReplayFast.packedGroup 6 0x2dbc09f8d6702662a8c6d2866b006229a40268c61132e31345c78cb70e1e304c0078c8d1382359c0998d1510de0922123c031132e03846098c61189a01345c78cb70e1e003c6468c9b13aa325c5b7813f1ace04cc5518d1514d22034123886f19ae2dec4e08249996205ec1da424781c205166d2866a826734540078c8d009a2e3c65b8d2b13ee265c626804d171e326c4ea8c610e1e325c0a240e1831a00c402685c501960a0451c8997181e003c60c825b120e062c56e837f146e04cc0ed87490b0e20644f980e1182e060c0b7808309f227ea099c03114721a3c5f9806f964627ca026c03115de01bc0998de913f627e468a8c61132e313452f898b001e323459580bd009a09fc60d8b6f159635941408271054a091c3878b0719d22e546fc82ce826704cc28189fa809b27dc0078c8d132e01bc52f8c61189a303c099850703b6061460989df18362dbc5cc841303ae07545778d15063605ec60089d918821c3c5838cad130a0b8467482870062075460781330a0e076c0eb8b990826063455f831b09620924037819508c62074466804d13f50a1e6d282d51bd201bc5778d1518c2265c6268a5f1316003c6468b2b030a304c4ef8c1b16de2b2c00f801b050d0b866b28d67071e0e1442c42d598c2265c6268c0113b231043878b0712150a1e6bd8df91762282c5578b6d095504ce143800f191a31844cb8c4d00de297c4c5801f003635ec25d89fb1bd204cc6b28aef1a2a2cac6fc87f7180227644ea8c1b16de311c5f382cf80de006c00f84711a5627dc0078c8d132e297c0118195189a29a4630817b030a300460989d9178230bc5b7870f16222c1c6de883116122d6c6948c20850f00c44cb806f049b0a044fc808f141a015c02589f7031a075c3e9840f02af12c462e8452826700c44cb806f0502023c02b813b141a075c1fc8bff130901360b78319009a216416782e511c62ee2037c9f713f61a9c0c289f713f6003c1fc8031050e01bc0c6831713f60b840c5881d017a0fac471899713e60a04607813303b62f7c5b38187118e28042e28157110a20cc177857d02aa1a3c0bb819109622fa467a41338062323414384bb1af634ac037818d062e27ec170818b103a35944cb8de9189a304c4ef8d15017a0a0463082d5009a1f4c0b78ac902f6091c041829905521c3c64b805f09f22dbc5f38b111b7a2bfc3368031062e0fac4fd84ff172e2d0446383b10dba17144f98c0f14922224099824d112e0d6450342d580623234037818d13f6062c18b899709fe27cc05e8281181e2ed41e186dd081200c4037818d062e0a1c4fd82e1031620746b284bb1af6265c6268c1313be05ec60089d91882017c5f38de918c21c3c6958d15192e2dbc5888dbd15fe19b44638b41172e0b542e2813288131f4c0b78ac901061a4c14c82a909f2171c503824d149104ce6308997189a30044ec8c410e1e359468a8c1313be325c5b78b111b7a2bfc25d8d7b13e6303c524815711122efc4478b07026620c41cecb5b1b062edc56642e180de0b841438bcd17ae238c018825b14ae2d0a170c9f30f7e00c4143806f04b60b844f988e311ba303c55f87470d22295c51785c310c21f52170c031050e01bc12d88e311862d0a037c997189a061460989df001e32341438c6100de203c406839d02f6232c60089d918821c3c02f8409160e0b840d98191184110260078c8d132e313460989df180227646208c9716de2fb425d89f311c6369468a8bfd18761b7c4328408873b27cc471839c80df061414384bb00de2cfc5bd44099af6359451f8be70cd501be0078c8d1a2a265c6268c1319a62cac4ef85ff192e2dbc5658da518c234ac0bd8c01093217d46188cad1af6265c534875500dd0e762c48a2b17ee244a143c9f7132e003c0c2817b191a0e7468a8c4d1826334c5958c61081230044ec8bc116de2b2c1438d671a56003c6468d7b18c2265c6268a69182630044ec8c2f0e1e34545e08b6f162220146de8da50a3202bc225878b0cd514660078c8d177e2c1c41885e88933265c6268c610cb632ea143c18b050e004424c42878062102415b89f9011e0f243b2800f03160a1c28c8025181e15764fb83eb09620d0c6c945198062040e1e4808f017a05bc1538ac90e06040c1de4287806227e41408997011e27ec38c831d189a31840078185191a304c4ef87770bfe1c3c64b8b6f050e124e18d89f6850f00c40078c8d073a34544cb8c4d1826334c5958acb13f227ec1438409011e359c05e8281181e003400a81d7159213e414c82a90926157469586b51062146458346b59af62e7c6d285e9941619aa28ccc19177d0d661ac8030881300742088d7b1ace0e7468a8d3b0a3205ec60081851826003c6468197132e31344ef89d90c622dbc2ae878b0042334c59589f517ce3694557829318c2310438782e11a5620c45ad8d8314ea10222aecba91a562c4228cc18b031a12664fb8463806211764fc8317103910e61fc8782873b30340188439008a30044ec8339067a0c941988043073a36944fc83db011e02f41408491168a00c40078c8d18c22b0c4cb8c4d13aa306c5b78b33188e359c5338d7b17ce34ac4fc83db030a31043878b0717661e2c22e85030be22ff222ecaaf13ee379c10d84b1144211046fc8e07095510e6018842193f20f6c0478281017a32446068490873b))) (q (q (ReplayFast.packedGroup 6 0x133e70e84ce8cff386c26742979c320a5a273cd5709c3350c268cd2d0983345c117c20f045e134466f84c119dd13462708cfc845f1344685420f8b9e083c2738ca5045e32d2273c4e71985173e64784e998f6173a21ec43d1c6a1aac71544cf89d238cc3558e28852f0a5c71886ab1c4d105e20b84cf1b8d105e20b8dd28bd3246433f871f0a79176e449888f0bd20b0a000c489031a000205cc3c90dfd0276377869e80fb05f405c809d00f9165e0be85db0b2d15660bc85588b9b05fc2e642cb859627f20cdc19b0f951b9637289f2834306844e1415982aa0562262c19d12290e661cc89f881cb03944f840ed81da27c20cfc19f09890d161a289f68aef256427a8934834b1f142bb81a50dd119963328e528e071994728470193f21fa447b886c8dff27e41e886fb8fd221d2233cc770ec631e20e3c8ed08ce2354407817081df1bfc0e38177032e05d2073c9f101ce28c407240eb93e203bc50e80ea8dbb158c41d44d589aa27f223fc68b08fd1ade066810710711ad62bb80f28d5738944ad8e228ccb393c27a8e4c8cc72e8c5d286650cc605da2b0c80f11da158441d46a991da15ac406883a8d4b1f9c43a469f8aca1b2a349c40902a224ca2eec83d108615a40a88176896713d425945a58b4a1cf22acc5dd0abe15622cbc5a10b2d19d62ed85dd02e1119670384651c11136626c89fc8ce727dc14e8175009e0d2a27ac9a109ea27f2338c48f0936281a335c4fb046e07fa1a6c9f712220d32319c9f90fd2238c181c99d09090aee0cb82bf05760c0a315c9f910e22acc439462389da100426f458f911a163c4424621811e039a2ffc8ab115e05da2fac9f902ee167416188728bd31bec504446f8e4a1c8c23745d58bce23521a3c34713ed16664468a91110d0d6e2cc835a8ba31adc2e6c67d0ce916be08e81230c81165608e81230c8d164633e81708b1f0c642a844dd8bc2188a26ac4dd14b213521a4c9f709620d222c1c4f309b115f64508a088aaf18ec54a863c8aab26cc4db8a088aa3001c0bb431193e21e64188452f8fd2267449a431193e223b42f686208127024c2d789f8861b0c44186452382fe1c7c33d86748a431c0438382c28a3f27144cd895f13b50b2e20682ca8a3b239446f8a08861b0c340b745138a22144c3a6451993e20f6c04280e6841f083c668450793de1fca0acc9ed02b105064f48140808f27a402344c3934616ac39e4001800205ba255c17d0b46165a24cc08500f9002e4ee800a892f275c005447192ca002a231c9630015001e40480068873201c00344239006001a204c7fd000d0fd63e4800a87e31aac00343b58d52001a1d8c6a5000d0e7634f8006800719cc001438f8ce2000a1c2c5d5000d0d662e8800686331734003430b8b2a000a180c59100050bee2c7800285eb160c00342f38aae000a172c55500050b3e2a8800280130024297800a857f148c00442bb8a420022143c51f0011096e28e80088493130c004424787ea00220b5c3f100110016180800482cb0bec002416385ea001209fc2f3000904ce15f800882570aec004412782d6001203dc165000901c60b18004800304ac0004061824e000202fc07b00010136038800480630184002402d805a0002015c02b0001003e4fb871b009a00c40078281039a27dc02f8315153a265c4c2808313f6038202fc9fb00be10e44fb405f809a00c44fb82471a2a34ac0078997187a2e3c0c28c4d191a125c315883118260c2c4ef8c430ef62dbc5888c9d039a04fc018804d13ee12c4539800f132e0a040e6805f0e1a108c0998a9d028b0bb4523405f809a00c44fb82471bd229cc1d78d151a56003c4cb8c3d171e0a040c28c4d191a125c31588311826277c621877b16de2c4402f81cd1aca32cc5ca8145006201340078997048e30f45c78281030a313464684970c5634ac4fb8c1313be310c3bd8b6f1a2a2c446b28cb310620c2c0e68233142e2d6c437825b155e3694065824884b700c4026800f132e313412381851826277c61e8b8f1886323402f8d65092e18ac69589f70ef62dbc68a8b1119662e54418830b0466285c5ad886f1bd219b4566414589f2020c4c282ed04b62d6c6fc8b08827f27e46b38c251966285c6bd8ab9132a04fc065814484b701344fb84b1056625aa123c031050e27e412382cf04b60b564838ad0859f0a1c4fc824716c50a1e4fd8031009a265c04781cd050213e4106804d0062003c1408247039a09c413fc5fd01962b4a124c20d04e1091e0268031001e35ec5778d150f9a27ec09f84bb061634ac6468997189a073413f89e7171e0a040c28c1318861dec5b78b1100be09c44fb81331aca20445f38ba9049220c412342499bd22bfc3368d65097635ec1ce4133809a00c44cb81cd050204ca09fc031009a265c0e6828104e227e4099c08f01c313e4106404d830a27dc38d8d2b026634540708c1318c2265c626804d171e32dc0078c8d1936275464b8b6f027e3694588817b180218ac5d588310c66278457f866a826701344cb8c4d171e003c6468133048f05ec3154133809a09245bd8d2b0bc227cc456824717da359c0998d150f7e20c4143886f16b6241c5f98b7d01490a1e070804d132e304c6268b8f196e003c6468c9b13aa325c5b7813f1ace04cc5518144849301340708997182631345c78cb7001e323464d89d5192e) (ReplayFast.packedGroup 6 0x44163837313f2273c4fb806315b212c44d08343065a0cac4888a7904ae09a401b423782aa146a118c2370462281a255c7210955277638f872102e1276e4f88281107f27c4086853a8fd708d40448a9881831fac57180c1186914f6273853c83fb13d44ce8396825707ec09581fc86bb0d744fb451f907e147c421493b937228da0b2c9f1050200da09fc3bd079e0f0c503406980d204fc1cc4005800a05941cc4937926e2ac449d405993ee01641f5834293b335cc7078d871bfe36745578a22913712ec6cc457d913615f24e1c6eb13131a0c364487b811e07ea3ffc7e713fd0f2e1e58a068feb1f7c3a345298a0214a213ac99d155908ae1158274844b089461a47eb818230da2acc7eb1be50a162ac8d951b5909de13b87f505091c9613b8d228bb309dc69045598bb2262220ac31f1385071624a8724801b00340e24305882a0c12234c5750ab105867038e0908ca11a20aec15d13f2058443d87fe8bc7174c2f149d7933a108a4eac9fd0836135a4e9c41b0a9527464ce89fc938f139c29b49c3863a26a647188d881f30a0c13c8a06817703e405d85808fab1c5c4c640ed81da28cc07245ef8fd21d1a29dc9f1011203aa268c9451c110ed61da817686cb26a429d428d8faa0a321b0c36106ca281a20bc4d1082d164e2c985ef16ca06a45c7822d017a2de412c459393e22dec2fe8b650b25167e2f3859f0e2a28ba102c503011e08124e0c9f116f6164a3afc7eb0ebd200e40189f887af0d441eb49b193e202f41714163889a058c22a48598d0624d2182c37305ae0c1442c49ad93e21e9451349a193ee0bb41a4499b8abe0372234c469140d1566359855887cf023c31943d7891e19c438d83d707ce0fda4cbca63072d26563458932931b26e44c8490990e606440ba48f1869a235a43ac937153e24f2404c9170b9f20342e7479d8f3a1e64072804313e11fde0b8831189ce2022074c9f10ad60c4201bc53f006e03a2321c63f151e190a38dc1110226281a2c9c1a904b228121cfc5931c021c6c484839e8f8f164c3fb46038b260e7a20bc8f10f8e105a14bc593052d174e43a8602841f1fd42e941bb90ea1fd40dd820f1a6909d63fa8274931721d44f242778fea09da314c7f50c51089643a8224838721d40e141af837621d40d740c190ea0302260c1bb10ea1fd4260426d90ea06ec13645b190ea16c2113c1bb10ea1fd41138d588b9706ec43a85ca893321d40dd849892d706ec43a89b084e721d4139426790ea06ec133425990ea09620d4c8750351259643a898c8c1302c4304422f90ea1fd40dd822e8d3f164c34f443d8b2610f237fc5930dfd133e2c984ce8cff164c33f409d813a159437789648d971b2c4b2ca9f0d89258e01e853e9007239c401495f93f2023c2818390929b1a2c3448202924f27cc3dd8580922b05dc3f7858e921b139c4468170921338446fc8dfc91e7157c49348eb9c0e21cc70448dd9c0e38244a2894b0591230e0dd887512190d461a88353140d02460478091090922be4f880e9144a03b22b7c56f0ab60372455c089046a080a0afc6c70dde057c0bb41238a06048a450cd2b13ee35346a78908911b26743f08934816302c443acbc70d162f22439c94f129a05da438c3d507ba281a436c8ef07921622408c5f70aea0372343c68710131f7c49a415f82a21a4c2c7893282a3057c0a8888c8f9310243e4480782ee17443f2843910852016326864f1411200e2d584848fff05840ae854c8ffb2564344837a8cab17142ab40998caa194c504407f813201fa3ecc7d90af5048e04787fe823b048c08e863c8d0337f470544c38d021e9426145ff9c0e253c70445db8bb6131450443599b1e17fc6c8412d825a0d642a447f79bf20ebc33c8dff1c1e0e7a3faccdb0fda337218cc88d063222123f9c7e9127d024e04985ab0a7d14f629e817080ff01fc2a147d59b3a36ba3e5c2c311110bd636182f50d911d7e6f88772873f1a7c33f839f0d561d7a1a0c0c9020e18f20cfc341033d1f26003888a8f8716a443b43b1926a0ec449e4795949609c23c6c3f1073a1d3a3c1c645152218fa3b1c7e901c51d564fc87e9135e12123a3c56b12b220ea2a9c9f10b561e942a9472f93f205dc16185a909591cb64fc85a90cc91c96344895d12751c8e343894f12651be63f38932833704a4096819a8d5b27e42d189af0ccb27e43f486ac8ba324f449d87e50d0e05da211c93b084624d22e7c7df0af516de041853e8b670b6c2a5452789da137a28fca8313e215b447788e30a7e13a604789f889cf245c48c8170834723ac0d187a70a3d13866f58dfa882f377c6dd841689a336546d3422f845e3612264cd6b1afd13061078d2e84db132463341af835e307a117c22f09ce35b2117c22709c2356a113c22709a2351a113c20f098234c2107c22f044e09b41078ce2845f08bc68d42278932089c2e78ca8893316cc2748c92838b05f400982a3093103be37c81c501dd0f862cf817d0e4217041f0435b82fa16dc1ad451b82fe246439685d087df1e9c0d188f312be26b44ed42b593a61fd2024c2b500910eb61f783ac84a7146c12942518a4e094221ec43d0cc91bfe21e86fe8d3f1a7c37f471b9c0a385238cce031c291c1e6c68da28e07358c6bb46659c96199237fce490cc91ba672387028d573914381443d9c4210f234fce1f0879)) (q (ReplayFast.packedGroup 6 0x1724224439f8bb208ac1cf42098412080a337cd3f1a8219bc4278a08880f1ba420346998d321a724b5cd8316b51f1e4ce87c692cb360c53a493b992a08aa493cb7913e22e3c116826c8933126410749098b8e0f923b9c6791446180e3b9860291cb1fa44ce87d68603381c1808e0891bf1bac34186c691872d4426444a18942089c34e8b549173139426d48b58e261c540b8486795421612430c6ef0aca1b1242bcc1313e6172c5a448038586169c31546e78dce05da3e3c7e909091b862cb8a1e894b128c252857315221912155c9fd06de1b82096c2ab025a05da355c7e1100511ae3558406873f355458f846a855b2c7c2ac839f0f8e0ab212ecd55163e09720d5cb190356230a301cb1f0c0506ee58c81ab13c606ea3ffc1ab1632262a0d7c1ab035d12860d58b19094109b60d58b1904d916c60d58b190b61172e0d585ca893306ac58c84988f2b06ac58c896a84e706ac58c827284cf06ac13341a9835606a233bcb1903562592304cb190c1102c658c80b1166908be6aa8b190356278c1174227963235540d58d2b044d0c0633b819310e504c64fc87e9000605c41808664800704c40018934876b0ed4274c99d09d11a5e34b822a8ebf15a40bb4735885610b41c94127824e080a2a4c7e90a91127e6fe8d99093d1c0e45c84448df322d4222469b8a3a111234cc69b0c0b1a6410745e9853e03543ca45958af605c22c8c1ab171e08b41334259835609644e0456198ae31ac5b8455b8bb234da120c29d04820d4212cc22d04b115264fc853d91c6111228dc17d02e1134e46088cb0c750f2e1e083ca898308ac582449f94e237b2213c49f0a6509ae4f888af0a8223bc048422b93c608aa12ec9e30c2231c41358c850c52326431a825d084e176432f8d3714fe353433c8d5f13b2180a107c9e3041d12864f184c0844f278c113449f955214c224ac4f50a6111d625889f688df203c237446b9a3a34e4235862f1abe1c0c6b9865f1b0e29fc6ce8679155e1d7c301446b9a72228222bc12510ba215c50843b589ea267c0fd42ad9bce37b20dcc46d08d5069617a83b50d91047630386050d9501c6430885d126500de08e8373006e019c26684d313ee0614031806503061a244f989f90b461c7415688e310360694377856900e106964fc85a30e3a16a421b86eb106a1ccc45384b102aa115c2a28872806f132c08e84d3006e133400b8011058e0dcc4fc806300ca019c0c18095050207ec34589f715b212c44ad8187034a260c0dc41a592b612c434581a50a4a25fc0dcc52f147506963458af7123104761b9863280e31b1c4ad8ad8806f060c1b9818513e600dc4f8817b0c6627e42d0871d13f2238c4ce859712b21fa457081cb0ac2164201bc17b030e0dcc0c289f300e227c44fc88e7133a165c570811d006e016c4fb84cd0996134c031806500ce229c56c8155094216040e587c50d061a2c50f809d05221e6413881fb0bfa025425182cc823b0dcc4fc8067099a134c156807113e2239c2d58549112a0aac4fb818513e6019456c84a1093e061c4198689039501c60c289f300ca27dc56c849f030e0dcc4fc899d00ce133403188a702aa060c03885e9120e226424a801700220b1c515407193ee00dc02d86a700ce018c26688a702aa019456c84a10962115c0c381b9030a132c269801700220b1c1b9818300e2146c30089cf13f226744f989070f76249c14088d70dda1bbc378853d012a165443387ff03f501c64fb80370d4e019c03184cd114e05540328ad9094212c422b818703720dcc4fc899d00e206144f984cb09a60a0423a89070ab6241c4fc899d00b61f140d286ed0dde1bc429e8095023a07ec0bb88730df1156e17885fd0e6a26044bb897f0ab6208c23587e912791cd600b8011058e1cd224ac98112ee25fc5638823092a05c23ffc873132911ae23589088df31a2c37c453d93f20b0c483899d058a153447288df0fce155441181768a7729ac29d4475850227dc51080bd069e0a74196832b056e022407841b986e627e44ce8683129e1fa4499415f88ea14e201bc9f7099a018c033803700e3229c258807108ad00de4fb806300ca00dc14e834880f3170431d403793ee06144f984cb09a6005c00882c706e627e4031806500ce26740af817b037201e401b89810a7a29044f8828114d614ec05e87eb920e1d3e2ba81b4806f0194031801700220b1c1b989f909a6132c0c289f3006e057c03389f702f606e403c86b3133a064c266874f12ee14f42ad89f10abe165c41986cb0522080434581cb12ba2b623a7c37313f226744c6459793f222443ff455b8fd602241408a990496156c05e82710f8a2bac3a7455b920e1efc49d453d93e6064c26684958d121acc56c86a7096212840e2842308ae21cc419855b0d8d01e6359899d032627dc4bf897915b212c41a1891114f2234c4f882cf00f20a04344868b040106e6033818513e61334265837313f2018c0c18b3b15d606e40b886af13bd06e624a87bf037112562e08ac70b2e1fac4f8415f8306057c44c872882bf17f44fb84cd00c60194033818315b212c44d0832d065611340c38155046e057c2fe85e702c9057e0b885eb02c901e6250849502be1bac363407580ea01e4357867d0d2214f24efc171046f24642e6403793ee13340318067030600dc30084b1046e113201bc065002e) (ReplayFast.packedGroup 6 0x10a44ad84a514aa0b0c4ff452989ea13a41c943d987b214a221ec68b132a2adc49c44078b42295a14bcd2b0e4a34dc31788a1166e2e446c3870714fe19e46ce8aaf144637fc707867f087a08ec20382971c1637f46f68a711b3222746c143858b8a1ee41c249578f7217144ab4385928e241c1c28ad092070bb451040f389462a4a05bc29d05d603ca01cc9f90076023401c80b6897327e404784f30971190632789030c81227668e889c8d9b1a24366489d937a35ba20fc89d1b21107620e841f03f528f64ac868914792ba62b586c2823f25644994107823e18fc08381768a4f0dbc2934ae38ac62aa23fec56b0ff9280615383c514011b964f986ef0ae21b92558c0c1044a05ce0e18c1302e5251e2e289070f7217e432041a1928e0682457c8af13f929464df89b9081522be273899f0a55210641e8ab110810e464718a26835b06b41c8454d8a9a27fc04a853e85bf27c416f40bf817e22ba500c0d515110cd619a80e68d67061435989f28dd31ba46cd45b5811e07ec1da84f30a6113664fe8a0109b10a2e47a856b12b22112091c28b0245166e2cd85b50a09238605680ab17591a6e341894f127d08961128c270182070c52843ab93f2225c1d54697879a1a5a1a2c69b13f1013e02789f684130d144fb41e383c608221a7c307069d06260c489f884e709cc47040b3816627da548ca9113f122e645c89fc85570aac4fe45a78b4e27e22cec59d13f11ca605687288f2b13cc3ca45498a9227e203ec37500f9269e4d389f886cb1ea41b247678ed61d9a26bc1db09ea25cc26b44b3937e12ca181c7ed05ae0c0c4fc4aa7954e36646cd84bb1ace1322570c799157d12e625c89f882a305440bb4ad38d06072a568c88302ed183630686ca959b27e40478393072e28340368ad6834b2a540d24acb90661b1a25cc2d7072501664fb83170972016236ac05b0da92b1e4a685030aed2b0e3cc86b101392afe35889c2952b1a244cf842292a327f44e78bd9156e2542508c4e713f9274e4cf853690b3274c0b7407d810a01f22a8c8590aa224f234ecc1313e6300428a869c932f129c257871a90f70a0427981d910f5228e4448a95110d227644e88a314110b9e4df89b90afd0b6e25d8d6680ab27e4471899d12b215243ff8a10809f28841a3804f00aa05d4173816e80831fb416d893512b100e601c80408d37079c34d48f78522031c14d439593f2265c1ca404193f201044cb804100720e52470c2590ba630745b58c570cee2e04224469791ee0f245dc43d187a22382224c2590ba630745b585c908922dcc626822b8b6208ac59386969573241c4f4c9bf0b8a2662340c68113d23832559c5690d952aae09c87ca955325645134345821a0adc42682eb0689214e52b8afc909f213c4294aa18ad61b12426c3671099255e483899886cb255c1b2434f879a0b1c5da423f869e0d5411f49158f1a245254fc48305d6113a364c67d14ad09163c986890d9108fe122823e940b16a45024a9585de0d32059cb6904c22d640598b450c09269e4d388930a912a462ff880311d52a3e195832d01cd28463f4899d144e28442b184e710b117be47a85ee950f0bac0ba4a8591e605c20a1c143173528964fe899d14492a0e4ac867d123214ba53bc0c70a7d1b76538896b1b310a2640786dc8463281c118828903fd0e7e314839e8d0337e41d7868094e7295c508424192b612220c4c437058609020c0c189030122e620688b894df385c33f485390a62822268c4f510e90b662688e06808f15b402341df83be0b62531c50f0a1219c252cc0890a8129563418a4b126515be2b7817094970e741f88748948317044424a3f85221e6429f4a3b85de03ca519c2ef110925764ae8488830306040b74a3187c619c23b3c76715e22c6a3acc7590b49249e5bc89f1171e249c116860509e2278a136c9e304da13c4302425184a2093a513c7e9107521163f48844923f247c41d40ef8ff2255407746fd85861bf40f34a2589ce2ab250ec68f0a89167644a859d12cd129605384a493db1c9469b412982520f924efcd9b154d07a60c882c280fb07a403e4323864a0c8c07347c3912a1f0a275c4eb13d9169e2d389de940b1c443ae873c8def13d44ce84d68deb168424245838dea1bdc504420984122a1a155c2ab14ee160a500ca7709ad27ee1838a8893df06a42e446e99af613222c1c36f0b05196669b8d4d0cb2197c37449ed89ca1c6a45cc50911711ba66998b9116d2361c37449e99bce13824f2c09103f5278e626820f8b621814593820e84832a34256423f848208fc1a847298156028c50f4627853a0d2a077c0ef184d127e24f8e0a8a33381c0dc8e0881430c1428c816e80eb0284394807484ef189c13b48f9960209da314c6270c5123965808628844b089459740c181822cba1ebc49b07ad0af64ad82bc900320044fe47c78f8e27e23ffc8e513f109d613a89fc8f5b0a443d641418d160502283c2ef0a0d15862b08b24873f326464a8b03073d1e5627a870084030a44100436591f20d92107c795041d0a366c4828c894b02a4252422b8ffe08aa2f3c5e70bd605c22f4c1cd0bd1180e33c860293bf225425649d991d20f6c315480193ba20024e0c5c107c9263604984848c8b15cc32244a18cc612824c5c5591bfd1ba66ce8d6f155e360c1498a75055903be0778c288d3b))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf2142cdf913be2c5438c8aa50476160c33f8e0f1c22381c70485ff1bfa11b41424a858b3e2a12142cded08960a12581c679160522766fc8e0f1c22381c70485ff1bfa11b444e4afd954a2bf247dc583047506be0d488fb035d1dce32f878b14fe1dca581caa51c1e2bf657e823a96031c645684ab98d3e2ae257ec67f0b052bc63c58aef94fe2abc575c679162a2b4634f8e0f157308ec342c67f08d50a166cc828489c3138470645598ab21a1230fc5591c0117ee2fd861e816302c430f46098c12187a308c5fb0c212ace058861095631824308469f9c821a7a37fce410dfd11ae720846a954b390c34f49bd9c861bfa2c1ce4308d5141604a85048277006c09d42118146084201cc88f0b0500ce0198a6b00711c864de89f88cef178c33b41ab8bc606aa2cdc7210b351c1638289f68bc709642f14a7185de33120d7c1af16d529666948b68940b0f441e68ae2822b04542624211815a281203cc90700f107162e18884834b06940e2409985b2265410880988f1b1e344994a5399d618124a5c64d016a128a04cce071c120b64475894b01311dce5578e430ee5215e16187e704b9174643985d084732e0c11c475d983a215a2d2c75d0b4929064d787e110e9159e27885668b4b16940bb470593da32ca331c7050cc5288e68e8a229187230c20b4a238e0e339a44ec89d1bd908e611c84c09413313447440cf819e29c2500c959138620cc559817693ab27c40868a5882bf27dc184832f02bd1ba607585410af215b451346039a3a1ba20f6c1ed130917264ac87f6819f180c2e44081819e075c04049bd91ea1f1a4cace07129638224b1c10906850476419811c929314544f78b5e8deb1bd44fc493b96de156a12cc25916d62cb452982ac83ef07d40fb853e927311b444e4005800a01a422748e99706228626086c319712276538844b1b31226e5c7822d0b95215e5b588fb0351213620782ed114d1fce4ac87f28dfb13d42a445839126160c37e484396de107a3fec7a50ff920f61568b5e8fdf1fa447188428fb715ac476883c835306a45b58b2d14a627ba3d3c635188106f62f18b610a2a06f460046438c12190a0d7c635035d1c963928c328e0f1c9469c45d98bb230ca374c5d91a711b0e641893a844b089462c46a1844a316a058c225016103060608c588d3b030462d45fb818202c20d5c1ab0bf51a560d586948bc706ac62b425984b2178a2e9c2590ba506a60d485e28cf7256c63140d781ae05c22a6c30714010fb645a83ec84e7153449b422b84e608aa2cdc5f30b3514a64ce852881db03b44f84427884e27f231fc05b0f8a042431f466b920e290232cc5730f05190e3088c3f11f118d60d485d28af327c419085788c5f00dc55a451d94be112a164c51d05921202027c84d009d180e350889a8bab27f415186e2840b15b402286c2827704ec24182048b93359c35086e8817f02fc4f841bd837a27ca25ec3b117710fb60b8867b1549097e1f684bd04bd164e30283b88ac305dc344899f09ce108a2a6c67d10ea1f7c0b844dd93e2023c1ed828112c512be047866a877b0fac06a836f07791256184881a83a727f40e98c14883f34ac4fb8c330c6a2d542ec42cf859e0bcc3634415894e12bc50343e791da17521cfc8570d290ca620f8d8e855b09642e44263811e07fc5d0849484bb27e422288e90a9906d604a83e6831f27c425184dc81b70a541508a0681af1fbc3ed8594819b1bbc2a340b592862524504405f93fa017c131818d081a062c56d405f855a379c06d805f130a018c03289fd156202c40bd8515030a304c60081c3183a2dac62d861101ae164c34e8c57045232345b7827713f2103413185fd1b4a12ec6bd818f1aca385c6fc8e4313ee34ac2588ad912ba06d46308511148e229c26d821309ea31dc194834d0bb234dc317839f0dde21546a0825d0cb2382416c8d1d129624ec5b9868905ea1b1c0e587a70f4202d406689f1059210521cfcde718ae08a44fc86110976359447187e9073e27e447187e90e4606221cfc7d716e60e7a0dac9f7096234ac0e18c1d16d627e425d8d651bf2158449d87251a6e18bc4508b371722197c6c38a7f1b3a2abc51186031c0e38242ff846d1786196468e8d15065e06d220ac0bd0c850e7e475839e869b0cbc68a432993ee12c40dac349069a288402d81b4855b036c02f898500c601944fe8ab1016205ec28a8185182630040e18c1d16d6316c30880d70b261a7462b8229191a2dbc13b89f9081a369425d8d7b031e359470b8e4313ee34ac25886a715b2345421288e30fd217645238d3718c22c94317893b166e3474450865f0cb22e4469f8d4116fa361c42a8d9d14522abc14982ad14e236646c18d6f04c2181434a8c4d03121d5439d883481b7098c5f8817b0a2a06146098c01038630745b580d70b261a7462b826313fa0b2c26c84f5164a10342bf8ab118b608a44fc818b0bfa36940588611097635ec0c78d651c2e37e47218c8d1bce1c1c05e80c3018e036c48387bf13ee17fc428841509622ad4176839f0d6a0ca468a470793f227c447385970e5220cc44e89f913e2165c47386830e0e1b8244ec95903951c1e48387bf0b8a128c214c5730c8d036e3df8ab881af27f44fc840d0316098c0c680d70196036c06a831f0f562e9c16389f113ee27541738ab515b21efc2e284f50fda) (q (ReplayFast.packedGroup 6 0x34407489fd13e223b40bd89590ad6178466b890717f620340c289f3137201d42e283891832261c549818f0c1e28ba068c0e913fa05ec4f8818513e6062c20383471372034440788cd101a0efa1a3c9f101d227f40bd818513e6101c07489fd030a27cc4568383119a203421440d181d227f4160817b13e2256403a89f707d6035418b88ed0ad61f6c3a387f510be1fb41bc84670522301c0c68187068e26141548299054e0d9c1ae80d1010e2a240ba83c7141a13ec1b0446792b227c42b589fd06f6198c490892d0e3a1cac29b440791da25642b589f9080e1ffc1b9867d0d5e2244565442993720efe6248389075f2adc2964383920e27c42f089f702f625640c2818b13e623b42b5874710be1fb40c7837905221eac13881870f8a237c25286e686f30db455a414392b227c42b58acf02861f9450042399b06379c11c828516a20de453a437d94462ea45048d3b16fa28621b9c9f9133a1bea066c64b10aa03321b1c2b31a520c02142c86f1b060a1210ccd670d86288c0798a7f1bf234ac05982191ade381c704886f1b0611b42258aaf15710d461808af085b727f44dc871713e2167c47685e1110217140bd818513e61e942b581a3135a2b3c6298a49115a0df4250875b12a6272c40242198ab6359c68e8a2304310b064f887710ffa05ea142caaf12fd08e66f38d7110de360c557897f14ea0b6c06742199a660b02074c0e90432061c4f88a3c843318544f889f719ae0c7440d418189c61424632415d875e379a079cd7b0cd103a60bd89f102ba1e6407988ed0bda03a4567821913f213cc20684d908160dcc1ba89bf030223b43cc89590ad62b84561837b06c605dc33e885f07e6295c17d8886830327cc0c0421993e21e642f782390ee1057670b80f31a2a2de42e98c4d1202030460082590ef618a462a895913e215ac6468b6f0bb208644fc8d650bde1fa447a8b3713ee34ac41c855b077e10340c2818b031a35ec035818713e6304c68884bb09b20e0c37b8515055a0d44630865f0f16379c5c18b5f0cda02cc6b78d83050a0c744fc88f50fd225642b580d515121e542d3815d0b4220cc52b867d0d8d0a1623384c905090efe68a8b790ba631340608c0104b21dec6468b6f13e208644fc8d2b120218a42ec8d65166e23d470b80f318aa25642b58da50bc212740c2818713e6304c46f8515055a35ec57388e90976197c1decd1d1a662da433f423992b227c42b586b90d920dea10ccdb309e61364079c0f30f7227c43938799030e0862079c0f313e208e42464249989a300463086950b26278a11cc9f1047210a41b787710bc213cc4ac856b0f7e31944df8907094a061c46f837e847310a44fb8317077a0efc1e383eb06de13cc2588c65047226fc6398ad905de092429c4347896214e41a382ef05da016c404898510c6146a11cc36f09e63194287850901aa08e4311c0f9160110a621489f101e612342d9ccbd0a4f00dc6d8418f831e1a0c1bd442993e210a43b8448d93f22a0c20344298bc21efc67d8adf120e17144c0835b0716192c21440f3830a27c427789f30a4e25642b5818711be01d4203836f0c4626fc07989f113e613bc4fb852700ea101c18b83bd077e1232079cc190b8a03ca293c075080e10040c6818b0546137c4df8c7319ae0bbc18e8a570b662c12246c4010a4e0c5c27783fd15b214242878985085e1234043812a8cc727c447689590ad6280442485eb15f914862f78ac114ad101e4fc8633080e17ba141c52103cd06fe5bc81ab14ca31345bc8c0104b231544748283015a06fa141cc4d16f2300412c8c5513e206ac33188e884f309e414143839a0e27f205bc9f7016e05d211cc1d906de08e20d5cc4d1802096462a81ab04ce13044aa8c4d11d213041c142c18582296458144a1920e214a233cb8f1a5627dc49384a0816734ac3618831016507be63b8c7908ce28a43b681ee92d731345c18db89203030430848c38a2a23a46468aba8bbf347c3838cf30582177a2f4c5bb07c90b06672866915de2b4416044a1989a2de44f88b5111862df40ca8a5f09410d466468705113623a463585e918c10a0e1418350918731345a88d3b0566285c5a288c291372ea46598d3b05662d14260483d982620f44f945e996f20ab444d85e91801230e532822691372de444d89f0913b29d45e1896a90072f1467984f7120113864018176893f29d444e8ded027e37f424f84e10566230a01cc039088920f6600851510792c160be898496030a641384ab994ea2ae228ec51d14e92ae64bf898b1bce0ebc580461f9bde187a4bfcded0c3e248c44e8ab88d0b2abc1498a75131625fc38c83af0d3e379c11d889d0d092bae3028b5315d508e65858c6881df03bc28a8238924737e438c491f9246247a57ec07515f92c0e3348d6715a22bbc6b7878b16d20acc6084afd86b605c2575c605183228a2568cd7b0cd2360c6b08aee81df318463584c101de23a24efc5d3188125fe55782930ab2262c56845c188d608ea255c5c1095507164dc81c491a7360c5ce8bb70cda2baa255c5f309550f8e4bf8919122e226446943bb8776096209fc4cf13bd002600483e3027d127e1808c11093d277e4de88fa8cff37e46bd87050f162abc1498d6f1b0619fa2b7c8990add19fe33f8a751bce262c1d78b028cff35ec6fc8d831ac22abc58a8719113a) (ReplayFast.packedGroup 6 0x27cc4ad806b03b2239c37b826081e7369447386a7092a086c0c38de71802256c12c8c550ef606144f98c130a2a0ab44b58277083e2cdc07989f913e2239c0688799157e098456181d909ea0b0c5a681c081e73234504870503ea1dcc1a68a910ad6288437782ed0d8e261433e817d01e504fe6fc8def1bfa3844340813e825b26bc4f889f911ce16ac3d28689047222d439e8757025a159404e83870e390a160ec88b901aa103410d806b091e13544fd850f0782188c1e542618f32027455f86e0847f13844fc423993f226bc35541f59af6288c3338df9077a0d8c3b941bf80be136c0fa8270837b1e94473810881a303444f8818513e627f455d41a18e2e1d5c26140d181a227da0bcc7a5047104264fc85ab042e218416240ff93ba1ef2077ca5717a221e4488880906961c7436a817081a303bc4fe877100ea27c40688ac101e717845f240ef82f2234446388cd016627f4184817b0ee201d425881a103161a9c6f389f101a22b044e589c511ce26744dc822d0b8a1efc23486d102e2139c0c187e10a6e035c3d5857b10ea076c41982ef01de27c447381c1111e21944a582cc81df359424280ef07d60d0c02d81090c8e061c603860c81df2de40bd8c0104b2174c34e8c8d189a190c3bd8b6f083e2cdc695851518aa385c4f88b8f0b2203bc1608705065103466b389fd137232346fc80b316f2174c0688da51c2e1a9c18484b11bce05ec60082590d3a18440de818513e6304c28a82ad16c208a45b78277034231345048725166e35ec1428d2b181a1c1457580f3107a31844fe829f096202cc184817b039a061c6bd89b9030a27cc0c586a71bce385c6fc89f118e603fc177809d14420d546088350834327f44dc89f10d1206ac11f8413034106f65bc85d3016627f40bc80d102f6300412c869d0c221a9c6f38e17139627146d28d67191a37e44f88b8f0b2208b42e285e1037a08a45b782770ee214546278a93083e15d404c8b37047e06fc16d8ad11ade09844f188a8847f27f44dc87170b3e08620d5c9fd0e2e274a068c9f901660c1c1e280d101aa2a241b6835c81a32de42e9823f189a030405983071ace32344f88b8f045a06bc321877b16de385c0bd86a70356379c3928b370ee21efc28a8d2b0e0a0344160cc01189a16c445442859ace2cdc69587050cd229fc13085df1ade381c70485ff1b0624e4142423f93fa267c38b80b3060e26e44f883e102f612c434485370826139c0d0c187048223ca0bcc9f105822ce44fb82c106ce06140d080d501660c1c4f883eb11ce27cc0c5817b13fa267455e8aad03b61cac2098187144a086c4ac81790abe123c24d854f11be165c3948a1f106602740e58291180e1a2c4908299055227fc2428897012a080c0fd823f050e0d2c50383cb01ee0fda0d0c17b058206144f9837113e627c41b289fd133a26e455e8075155a17143df8b470e821d1448b84e7030e256433a855f0aea1e0c31d84a50c82237c2c0890f09460b0c0d083b686e327f44ce89f11b7e2ab45a3891709ce19d43f54367816621ac16089f111ce16ac4fe85e107c20d9434482cd0aa61934327855f06ce139c5208427111a11c42aa436793fa27741f088ae85830b0467d89f085830b0406a89f901660f144fb89fb05ae0d761b88984869327f44dc871706c10b066b38c8d01662de42e989f1171e08b40d7869d0c2227dc69583071c2e05ec3538c011bce178c1148b6f04ee107c59b87710a2a0b0462681ab0e0a061460985b106531efc068c9fd137235ec4fb8df9016627c448385e110b62b746398c190caa23ac1778a2900b60d24302835504c2304406840cd8ae6033216bc2d706f106be0d789de86031a240c3895d11e62432077cc4d171e03bc0df42db9a561c1211cc6ef0aca1b3210cc9fd133e271a0c7c9eb0de503466b78238816702cc0ec80d08287173c1f640b38166073406840b385b603440ec895113ee27c406881db03ae07644fe81cd0ee226e40ea831b06020d746958da506c2272c4e28e1711da31845bc85d3189a240468a8c8d11ca03040c284b11826277c62a877b18d62dbc2ec855b043234544f880d103b6075c0ec89fd039a1dc44dc81d506360c041ae8d2b191a2de42e98c4d018206144ef877b16de156c48088e50bb2318462a8c6b096236941b089cb138a385c476899d1326359c59b889b01e605ec0c38985107a060c176856b12b201d40598a210bce35bc0a1886f0f462abc4278293107224bc0c742198a6e104c48b891904aa061c1208df90bce300441e89850ad6148415686c3016635ec17688df1ace0df44018d6f0cd20864510886f1b06379c0a18685124a1e8c0e4832886c327f41d7853286bb03444f8877103b607640eb89fd1372075418d88ed09620d840ec89fd03ae076c476899d156e27e429988cd06ba26121b0c52d0a6e23342098255130a101c1aec3790fda1d1a180c0d103b607644fe81cd13721dc44f885e10f7e241c51b418f9bce02cc6b78d7b031e0a146c181b30a3903a61808b6d1a52255434c40d181a203a44a842398cbe234a0c7cd2b1af618140598d6f047103464f880e902f60d1c068877113fa01d44ac89b913ee063c25888ed0ad60d7418e880f14ae0e2457e817d030e261446f82ed1442121c41c87e51066072c490892d0a6d0d764f88cd6868f25643ef86a8831f))) (q (q (ReplayFast.packedGroup 6 0x238c4d784451122256434486ad101a061c1f6827b123a2b9439742cd9772236c3848ae51286241416640b593f21fa447189af088a223c44889590d1219941b886ad14ae061c1c78a0104f61e84399872f0ede1f0405a419b8b7626dc38f86af0b9a1a242068af7163a0bbc4a2888b0afa1e8437687b503350eee34680b1133e1f5448b89190a490e164fe84f306a3076426c41bf98320e120a1c9f30dde1b942b88866816327dc1a88143037e267c05880ab014e25640c289f3115a0eec0c289f3115a0d440a180b1082625d4273866b05de33144a78ae48777174434380ff035625dc2068a710cd506fe0df89f685b7256416d80fe8743256427382db8e3a158c46f41bf830a050c058817b13e60d441fc899f12b222b40df84b107f225d4273817d0cd60bbc662842509120c544c241bf837e277407f8a0f0e760e820dfc95910121f7c177869b198903fe07f8170828702c41a88959030a27cc4fe81e5028631d44fc89af0fd21c8c0d98779157e05ea0d9c9fd03ca1034288818513e606fc4fb821f08a1050e1af80b186a206144f9868f016226e447e40b1830a27cc1a88df915ca304c0d98c61016217fc4ac85151a2a36945dd8c8d11ca05ec60087fd03862dec62082db055a325c35e85670982050c0c2835113fa27cc2068364828727e46b286ad135e238c3f484bb088a0a2433281430d1e1d5c43f887d0e961cc41d04143828624746f382159af608521d0c18713850d9634788fd03b229421a8c3a1030a27cc344899f06ca0eec1a8436586ca0e841dd899f0e5a06144f988ad0b36139c0d58366877f1ab402a43af8fd2267c344817705860ebc27387f308c21024404817110021c7458e852287430d944fe81e507420dc463a89f8874327f44ac8689030a27cc1d08365077327f40f28c74874327e44d788e30fd20ee421b8bb913ee1abc2b486ef063a0e821dec7bf15b90d960c289f306ca1c5c1dd89b913d50eee1dd83bc86a3166c1a843bd830a27cc1c1c9590dde1a242b48382877705dc1b282b8877327e4356854911c61fa453943af91c6168c43b436592b21a240c289f313fa1a344fc86ad135e238c3f4818917720d944fb85690dde0c7438e83a190361b1a1c3c9590d120e0e0bd86c7030d0df64d787c912650dc64d788e30fd21f0a1b3c3f903ca13b428884df0a4d0d96471880d0fba2ee2116c65b13bd08562ec822c8427085410988a683e31c5c4e589c50b8a241c5e58c73133207c445d85dc86c72abc11cca7f04710d166c18d5d068901564fc8a8314ae01521aec8af0e3e1fda1a8c95900ea22b43fb41c78bce0f9c0e341ab93fa26e40d5434d975234ac2ad4345976e0d12116cbe7144608b20bcc55902f104b60d0812d04750d163368239962a35d411c43439a762df46638a528473012411c85c08653012413c815d103d0c6626083b905b108b63c5822c860f089455943018d422aca16dc2970d410b6668288a0859b1ec41a242c59af60b0604b886f1b062a9a0a8c31902a10696325864481f312240c3895d03490346134805e810f02cc4f880870ee227dc07c89b901a2103424a821b030e256c60c829f8f7e178456e885b04cf20cc5698176845b2abc14981af8cf2068414f823a82f3012411488fa825b160c40f827881f305e44fc84bb1aca1dc404389f10bc2313c2ba87bf10b612944838d7b13ee0344059817b0a2a300427b822d1bf22de447586a7030a062c0c68de7182604b45c7867703b234ac2e981af0d3a03e4133840d0c2231342248db90e0a09dc20f8b9f0f1619b433c81a10476160c0248b15155e2edc6d28d8300d62e9c5ad84d518c22d744f481b3093109867058260853f2c5402485828457095418041bb8456083c68f81ba819b159406642978ba60eec4ef42858f4e18d43ae42799c2229ba130ce11099d08e670786fe8453383c4de40499c1e29ba023c049008d07d668f87068343385c552413b9c2e1a7a07cc5e3045103be5988d70812f2da46b84023804604ea043c771016603440d089f702f612c4184840d13e2257404387170f4a1a242cf899f06f61a9c0c387590aca157c10b8560810f27dc059830901a205ec20684b112ba1dc40d080ef13720c1427981d9043626140c3848f03ea0dd404385c7012e31a40c0850f181a098405989f1032a2834148827901f2218445183d3074208e2130c29d0ce628844888a3284730b0c1cb41f5831626140698868834303bc0bcc0d1081a02cc4fb86e3060a36c2084c0f7069503ce2f5899a81df034405989f113f227dc20680f30436061c4ad8185133a27cc2cb80ef0e2e1e9434481a102f103be5bc85d313ee034405980f3092a300412c869d13f210340c289f30a2a304c1568b61045218444f886a7133a165c03a821b12b6379c18481871c2e12ec6bd8d651bf231344b5827701de27dc06880b3081a086c03580d5067627ea077cda511ce2b0446187291066072c34186e1013a1e8c3d48109052e0d3439083730c0e03ba0bcc1790b4904264fc88e7133a382416c899511ba24ac1a284851396181c53c40f393ee02cc068840d13f227c407988e7092a086c0c3895b030a26bc3d2810913e503ce4fb80b3061212c4068840d1c2e27e425d8d7b1a5635946fc8b790ba627c462680c1120203cc4fb80b301a210344fc89f1050a2bec0c2821b030e) (ReplayFast.packedGroup 6 0x782096c9fd15b22bec206818d058e2dd44ad8187128227e447187370806135c54684b3031d03fe4fb800d062e12c40c5818513e605a41fc8187031a090439b881d17b6238c4fc4085801a27dc18b84b1031606144f9808502d20fe40c3818d04821cdc096818513e627dc258800d062e02140c383f902d21a9c12087370f7e263c4fc80ff06ce26aa07fc9b913ee1c5c2e2818513e61efc48d890701fe116a096c9fd0a160b1c4fc82c3080612cc0e04085830a27cc3df800d13ee0c5c0c5818702f60634344808513fa2b64206895b025a27f416385c5120e2f4c16181c1137e1352096c00d0316063404289fd058e103437189f8810b05ec344818513e6061c2e2800d13ee0c5c0428ad912b60b340c289f3030e05ec344818113ee003418b8ad912b604b410281ec810b267c4dc800d13ee05ec344818513e6061c3df84b1062e06ac2098241010a05744fc827b0f9e0b0c0c4418193ee003418b8ad912b617140c289f313f204b4166818101fd057638b818513e626e44f5800d13ee06ac20984b1062e0d2412087bf02ba23340f8408593ee05ec042800d13ee06144f989f91236057407f41898d2616620aec2d7130a05f410c40939316024a096c1850db227ca049c1790e3205740964085830a27cc0c388ad0962003418b809307f21224212818907f206144f9818712b21cdc1b8800d03160f241b383fd075e261441a88df010a23da0c4ccc50d5a062417781bd10120b6a049c9590d122a0c049419b891e129c24440ff801a05ec0d189f9031606144f98907115a0e9c4cf868912b2061c07f8737117e234446785f3036e1fdc27385110e3e1ef44c889370336201a0dbc959030a27cc456800d062e12c40c589f90792061c0c68737054e06dc1fc83fd130a12240428734836f2564344899f037e06dc1bc840f05da166c3f6826e81ff25640c289f30ffa22b40068907030e1cdc07f840f0d12267c1bc82ed0fda0104662811f04ae139a07fc9590d12267c4c280ff02fa0c42137ccc510e6047a0c0c517062e032c0f2836f15b21b6c0c08a31113d03fe00683c9019606144f9818d130a0a9c0be808504de139c07f82df0b8e2a5432b83e4837f2c140dbc99f06b9039e14080e681f3195c171409389562432006c09302f602c40df827d0d1227dc18483db030a27cc35384b115b20c14206818d0316256c24d848f030e26140db899f0546031c042800d0302171c38b8075137233044f582cd01ea0b7c3d28a85122e03e207ac113022203d438d8b0b04bd0b3638b89b913d61efc4838bd3071505362288cc5029a2a1a146c55b1062091a13ec9f702f606fc13e818513e602f404980b100ea1a241ed81ab122e08540c38959150a0cf4140862084fb05ec0c289f30f7e024c03a87170d1225640c385c5035626e448383df17a6245c44c837e84331c5c4dc8907043217dc3a74265813217a447542578b3621ca123cd7b1a1a32bc64f8362848b025430d8312837f02c44fb8093030a27cc35389f9115a06fa102c59b0d1201d448689e70bee1faa0f6c689134627cc45887bf00ea0814486883300ee15d4167885103d906fe54181be842f35945d489f9171a2d6c11c84bb05190856209821a840b108c349897918e507b62b78176837f1a244fc89a30d5a17220dec9170741062634489f912b2238c3f4827b0311024e0c289f301261eec2fc81bd13fa02c41dc840d0e2227dc0f68265177617142058a51037e144a0f6c9fd060a02f41ed840d061212c40f68187043626144ae840b0936123c3c9868904ae0214102850f0a12084638d80f080fb27f403e841b03ca261400b8ada83ef30044a441bd93f2024c13480b10d121e4c0c289f30d6226bc4fe821103ca1034288817b12b2136c0de821705ea081412b82c3042a16a44ec81f6842b09a43448793030a27cc35889f9135e05ec4ac824505ea081410a4211812605ec3c989f9135e1a24108818513e61ac405882691776256412282f5040a095c10ac857106506f60de89f8814309e46fc881e8127024c4fb80b1061227e41ed89fd030a27cc02f840d02f60c1456c818d0ffa26140c5849b066e0cf424781ed05460214050840b073203b413e82471615024e4fe82cd042a1fa44d788e3016206144f98689023e10341dc85490fae1d54003883300be0e1c2b689f704360cec1408092859b08543f489af11c627f4058818513e61a244ac840d13ee05ec0c387370436017c19d833d120e0dc42e2837d02ee0a041b2898c842b27dc35380b0816b303433940b1816a02c451640b581620eec4fc876902f602c41dd89f913ee12c420680b511c606144f9821514562d8c45685f3063a20340b88187048210fa10ac215077627e405a83bf03ca238c0c289f307f60e0a10ac17b077627e405a871713ee12c420688e3030a27cc10a831d030e09043be4215877602c43a940b582f602d438a871301620eec5f589f8836727bc16c40b5991a02d41af81b2816b02c41dd89f9030a304c4f983ef1bf20b3460081c30a2a30bc3508c9716de13c46308d15060223944fc84bb11c635946d28de70ffa26bc3f4868912b22dec49a8933055a1af426080b5177217fc10a41b3877627e44d7879b030a27cc3f4868912b21524499889110660e1c2b4887303650b364fc83ef11c626bc3f489a712b20a2416689f90fd2)) (q (ReplayFast.packedGroup 6 0xa4566800909ce13d428185010a62036c4df84a9000a060c1bc8959000605c2002c985188a01fc0f1821d000a05d403d8053029a113c23b819e80071fb4001420983ee234418585f700d628920fec9f911221a920fbc1f700d62f520fbc8d100d60d820f8c9f30a2a30040e18c4118260b6461582ac810b20c404241ed9af612ec1a241e781e2194429f40198032007c0108ad6824b13d42798665024a1522064ca4f01922d3201cc03913f1073e4fc899d0b2d0726157824f04a60ac20dec4af10e1069e0fe806d0a51050e0ec814313f9051627385308287076c4dc8360826327e427d81ff057e0e5a08bc99313f903264dc840d13f902b64dc83890a590216626808480171dc44fc88e7001602b4043817b030604c44fc88e70016021c0bd8011002a106c006811713f2239c056861d0c56061c0644117830e045c04a80d50c361bac37081d902861a2c4ac837a828713d409bc28103f504c64fe899d0b2e20cc0918187081e045a091c0d50b421c7208bc0ad13f218ac064c89104ce12c44ae40b7920e2702005c9f911ce021c0bd80a30152159405b89fd030a27cc5618833022e02f40d8818701aa1b2c31587a90f46185c00580c913f218ac44b89fd017a0bc414c82a903b2256445c8ad907ae1fa441c400b8b0a151c005846303cd045e2f083bc816f021c0bd89c51396060c3b889f91582159405480a311ce20cc03a871d02e2035436585710c561e8c30b81e70a8e06142318142811b27e404683a9072d00ee1cb802900762582057c8e3107102165ad8343149901c60ca80b680d7021c00681d90502032c057844700d6103403881d9022e048c0ec840d0dee27dc4ac87e9096201c40c28cbd010a27cc0bd81310d060ec40de811f02fa253c0a28984822f04dc09181d9081a1bdc4ac87e9022e069c3f483b11372260c0e441a78afe26fc2e28a54826f0b9c2e289070f9504c63f482c30a79048e03882d1010e00340c289f30802045c3854071810e048c45980711515048e0c3807113e615cc08b8907101627cc30a86ef022e01c42b98777057a048c2c08087015e18b2091c0710e71045e0438434815f27dc18b80af010e032c038818513e62a042b9817b094a1bbc2b281870c160af436240af8ee2045c0ec80af05560ae2057c117015e062c0c682c7081a07644fc86f711ce1b8208bc17b00e2061c4ac82670c9216ec54940d58c3618743654071810e01ac0ec828101aa0614091818712b204dc3f4843313ee0fac47181cf0246045c09b87e900d627dc4ac877701aa0fac4718289086601c40c289f3030e076440681a709ea1c0c098840d059618542bf89bf15020724161856904f620e433e885502e205f405c41cf8bde1fbc1c887630ada27dc4f9840d09621bdc5408445058609ac0ca885100b608220e4c6830f19069e035813700e20d4209bc9f9086501c614080d50fd2267403881370ada26d42b482c304b904de0388123022e26743f4877712b227dc1f58b8911c601543eb883902fa121c05cc9f7096206340c581ed02dd01c64ac818513e6061c05c81d900d6045c4ce895919ee1fa4341893307e20e744a783b1130625e40ca8071081a0a0406a856d136a15ac2b1882109ce1f1c048817d05f609142a0874b079e0adc4cb81368173237c0bd4071822e2674091840d0fd2256403581d9050203542f781a706420f0c1e483cf140a1a5c0e780b90e02289c04887d7032a1a0c4bc898309ce01c40f886e9037205f417d839d07e2044415b8cf70e96105409b41a78fd225640fb4137930a0ba4523412380d630e44fb4117880201ac0ec80d5044601ac0ec8401022e27dc5c489f90ded045e035800d03b210045a781170e4e26e406a818513e62a04277828102461ac409b8433022e01ac00681d908022d3c4dc818513e61c9c52781230d62035454087fb09fe13bc14089f9096a27dc18b89cf176a0f0c3f180a7015215a42a481a70ad21bbc39386b108021f7442e86cb0485069e50d81fb0d1633fc17e81c90cf614d209bcba109f223fc23f89f9012a020c09b84b512ce0c7c44a8893111e224441989690f1e2fd4358856904f6072457a867b034d048e00681d90502048c5c289f90fd2286a102c9f916fe285c44a87d7095a13d442341f794360a6c1c8410d93ee03dc086862683e315b430d89d483db0bb429c411996da04640b0412793fa26744e3407b80f6049a07cc5c50c7a195407c404d801a021a017c02f009a1a8a0d9c6170a8d06a60d489f3182614540d941e591da15e20f0c0c11779073e1e883c9035706ac4fc41bf89ba00a43e9853b02e906de5c78c4d05b213042e58aec835f26744ac81ab8fd212f20d1c5fb0c2213c462680c0831f27dc51183091a290626047828f0a0207fa056c0ab015a08fa0aecb1502b906066f385ff035d05e658a8719034208ec2c1804904f2381c70485ff103e11b444e4169982607dc4f9415d8452207c13088fa82a3288c0a8406180c20a8a0a8c8310f162d6c5578d8314ea0a4c4c58178825b17e44ab40ff8b1e054449f408583ca073a006c18513e602143478757001a062c3c8818513e61164042c00d13ee0c5c0c5818513e602140968085001a27dc18b818b01fe05740c68b75069e0efa0aec00d13ee021418b84b1031606144f9899f0356104c1208255030e063440e89f90e6e) (ReplayFast.packedGroup 6 0x340bc4137801a0542049c00d012501f6006807c826700340d04131801a04fa068c00d01a104be1b989fc8253003424f411d801a0d7a089c1c513f9044600681d2820b06d44fe40f5887a27f202fc00d00bd03a600684d881b72a0c4fe40d3801a22e2062c7c713f9030e3ff89fc817713a44fe40b9876a27f2058c07513f9029e20289fc813f20244fe408d801a1352040c00d09b501ee4d989fc80db245c4fe405192fa27f2020c91913f900fe55b89fc80770a0404180c30a7d00ce6bd84bb12c900360c2800c804f03a4264400d93e61efc00689f9009a021c43d868b09e6023c54c89f3007e26e402880270e4e2aec4e782ff149e04b42fc806d00f5009e4f9804d03b2021c140803f001a27e404784f3153221ec3458051030e26e40bd82f1008206340c5898305460bfc5278c650a1e00ec019895904f605dc4fb87e509620a24273817d0b86261418d838b14920bb448880270ecd010600689f9009a021c43d868b13e605ec178895904f606340c582a3009a21ec345808f09e62a6401f89b9120e027c639808d13ee25cc17789850636010442c407b8d16256467f817a80db01340ec84f3011e0a04506806b00ea065c4fb82b712b215e407586a311aa235c11e856d14ae24443f2883902fa212c05c4051937202f42fe8add120e171415c837f149620643758a1c806b15b42b586a2806727e415184f3011e28341ed8051072a00cc1c9816f00da150c2488034807727e40478a0d11de0e4c476803a80a704a4444403f801a27e42d9403792b214ba006c9f7030a2564006803f030e241c01b817b137627cc41388de801b00fc4ac800d030e241c4f9803702f6267405380a90ae6014c4f987be80a7021c14085c517a6220c31e85570cfa17f445b8657113203ac3f08090801b01ec01b817b00a600fc18e81d9081a06340c58ad90336126c006803f063a12c40c3807b016227cc01b817b00d6239c040830505da002c31781cf11e204741814081807e27cc4c2817d00ea295a006c9f10502003405e883f010212c401f831d120502064c2808301d604440898b0b010202ec05e84e5099603d462240bb941a31945c58a97056e0a8c0a082eb028e0aec1d683ab081a086c1eb850f0552097a040c333066901ee05889f3006e05ec029840d12b212c401f831d03b2020401b835313e612c401f831d15b20c9c196832b0c5e021c0c580d3081a26140ec8281001a01ec0418abb141a03c413882a909d5020614e8075031a061c0c58ad9064e0cb4195862f130a034c0be808102ca132c151822b039e20cc13381cb013a1a2c10040b1814602ac4c7407f920e17a202ec0751132313a01bc06b081a00fc0c280b301620c7440d84b100a62a0c407880d02e205f44c282ed006e061c4f98281036a1fa44ac81d900ba20dc092807f0406084a02ec28103b218dc4dc83890b8602f45248a81146a05544268cf9098e07fc0fd8a4f0496017203fc68b087a09ec4398cc480bb06e421e4053807e0c7403581d909de1a9c56c80b3016210bc0da8136807f1dc4035803f120e26a201fc90700d60f8c03589f700a600fc4c08b6280a701ac4bb8b62807f01ac5b189071046017418484b100d62ddc14081d9030e2cfc006840d12da22ec12086a7007e17dc2f9800d0502076426385111b7e31cc44c890d02921a2c4f2403f807e19f43de8dbf046e275c0bb815500a500fe2fb85f30bfa226448687e10d1621d42ca80910406284c075803f03710176483806b16ee0a040ec840d11c62d8c46c898112ee17f40fc805d02f606c40c3818b031a27cc4fb80bb00d62d8c0ec8b770502241c47188d908f6003402e85fd02f627cc0c6818b030e06c40fc8977130225b4521840d13ee0c5418d808300fe13bc27c8b8b0d162ebc04684cd0f3e256205dc4b100fe09045ee84ef03b201ac5bb88e311b201744f98b630bfa06c44bb898112da290c00682810ff600dc151898501062e2c27c868b0f3d02360ec8c65020a077a03fc90700d62d8c4bb882316ee238c46c85fd031a062c0d885f70be626044b68a43035e2a0c13989590ec6330448a889880f70a04244818b130a0cb406385b680a715cc48385c500a627c42f0864b0c8e1efa029c9cf13ce0a040e6890700a6030c04182710f8a134c31d87810aae18f445d865d01d62aa2029c07b00a6279c043407b920e01ec2fe85f90bc227c40e68281030a09c44f9817b130a1f142b9818703061e04062863d0176226409789590d8d014e23a89cf133a014c22682ef137231ca03dc907110628e2029c413081a14aa028c037097100263cc8ae8800b262423c400383ee1e1400682810006023c0fb81db000a2d2a001c00300d627f40fb81db030e17f41408271000a161c00688cf11a222fc464817b0bee0e240c18985010613e41fc81d113f232844dc87c513e6076c27a896f0b5a07ec0a4868b13ee0c5c2588c6f14f6090413d4005800607dc18581db11a217f44fb8317000a1e140fb4005801a0a04035858704e227f40c6818b13720014004808f054e207444f83e90bee17840e084e7028a2894171802904c616d427a81a7011a04c40998b1b00a20722004c9f90bee2892002c3cd07920152001c5f90bfa07dc0ed828104e20a840c5806b031a1b6c4fe800d0bc217dc18588d113ee0c5c10489f90792023c15384af113e)))) (q (q (q (ReplayFast.packedGroup 6 0x1346268c010386030430888e50b0e31043bd8b6f0bb235ec5f38df90fd2238c6d28c7700b6002401e80b302f607640688187031a00b44fc84bb1aca323468a806b009a313460081c301821844472858718821dec5b785d9081a35ec5f38df90fd2238c4ac8da513ce04742888b8f1bce02040ae8a7f09ea04945118549012202a457f82c3155e050202dcc610e1e130451181af15fe2abc149805b09ea0374044820516b606ca02dc9f90fd200f403588e309763594059828103b201346d2809109f2379c09f402d807a02cc016403d82f60634043840d005a27e400481d900be03442c382f1030e062c0858891112a20cc09e81eb007a224444a8833027a1714035890711c60a044ac817d010601842c088510d220b0c5f28a570ad21784374884501fa0d0201ec9f7130a0c340c182ed007a016c2b980610d6a0b0c044835500e100f6035890711c616043488987113200f403c406183d60a044ac857313ee0b0c18488df05360cec244405f8012017c540402d80ea03cc030400983b200b44fc84f301d20dd401689f9001227dc1828984807b27dc18484b115b200e61978a20805b241c03588e3090200244138825007227dc01e804d09e6002404383050362023c1ed86c10d621a2c3658a15005a077201ec06b11c612044068009104e203c412803913ee1bac043808f07b601f418281b106f61bbc14882c3007a044401c403d88de00b40ee803d0f6e10340268ba108861d9c17784730ede170c0aa819b114d00f6090879c805b00f451f802c80fb002401c806b11c61204406882513ee1a2c035804d011e13cc0048309081a12c40d8867d0c02076446b80d302560204088848901d2143c03e838107ad00e60bd806b134e00244fb83090fd2238c3588959037e2a6c4e489cd0192236440b8827010e2b6419e833b01ca103435888df0012013437886ed05060edc2ed80390c56067427a809501be07641bd80810d1604ac53140e58ef21b2a06fc613012a0a4433080e4819327dc4d381bf13922bcc48889590d6200241848ad9067a0cec0af82ed130a1de4550803a80fb10343dd8907153629440968a370eea2afa004c17b00fa06fc3c4877f0f0e1de4059828104d2076454d804d12b2032403a8ba10d1625a4004837b0ada1a8c06f81110191037e13d8121189e17143b386cf0ea103260df87790f1225644e1806b00fa241c3bf80b3050209a40ec89cd13922a6c02689f9134e238c23c84fd0a9218ac27a80950b5e07ec5068a010d16065c4b4800906f60edc2b688150a82046c262407d837e1e243bc80b3050209a40ec806b139a272402680c902f606344ac807d13860452064c1bf0f121de4059828104d2076403589cd139201340bd8959138604540bd81bf0ef21e244ac89c30f0e02cc140826903b20134279808f00ea2e84345800906f615b418986a301be065c0648cfe822b27e44d388e308f2152431584f5012a07ec345896900120dec37886ed15e60edc2b682c90a82205408a41bf80d628b20a8c08f14c2297469d82b302a106de4c58719065204ca0dacbe7173e10445118a5f098106ce0358da5012700cc04941b18bca206a0a6cc4103861f4209dc93b113502866b48923014204ca024c61f009104c66268d0d06862c4a094c04d189a04ea013cdf9162a35ec6c184bb006604a40a68027026106be68a890a810b313416c8084800b042c448850d0009042e0e08b4d0df90236085896280c70bbc031808d137e31ca0d4c56d0ad62752054c0a904f62804148894c834f288c63e41a19a1a2e32090c10f0242251a0cfc08f07b603c209dcc0104b20ab409d409d839a027445580190d1615da011c08f04662834011894d0aed06265e1844b0db905462418189046104ee3878318807700ec4f8413382a204cc09d419b937e14443a64181809a06fa0bcc4270b6a27f2086c0fb021905ce14b81b6828b2f540a289fc82330464043416581962c3207bc2b913f9003600685d481e700341c240e7809a2a5a06ec04d153102fe52289f6815f29344fb409d809a31fa03ac04d10f5019e07e8b8e80cb013462680c1044a05ca02cc77b0c86210a005c08702f2018c02c89f706da01d41bb8bd513f227440c186bb0a6e2844005859d0fd2170c296817900c6019403388e303fa031437a85a313e612c412a818714020fac5ea818317f2016c05787b7013a21443af40af892e279c52483f50f5a1ebc15a8507118e2212005c07506ee2f541b689f913a2060c35d85371422170c296817900c601941e689f707d6085425888d1001614e4282832d01cd01d64078074813b27cc3db809c80eb02bc03a818702ca02fc1bb8950817f0a0413886d303b607da057c17900ca27dc1f58c0480eb0db44fc8075101e238c571409d8fd227cc428883312b205dc2c280af03d6215429c407581ba0b9417983cd0f8a27cc1b689f906ee05e4031806500ce060c0bd83b313ee2fe4428821b096203dc29c832d06ae02fc4fe8075133a239c56086e102e21bbc04e856505ca06ca06ec3cd02f2019435983b3180a03cc00180dd0ada02fc07b8bf882f3021c032818513e6000c5f741658196021a08fc683129e047a0aecc010351009e20b8191004d054611d846b001a160a01bc03713f90536006815c815b02b44fe4147874627f202ec05d13f905060068180827f) (ReplayFast.packedGroup 6 0x25644f988df08961e2c18388e50bb22e7c6d28aaf05262b9c41e8281005e121c5a280470c0a0dac5a8836908ca012201ec4b1120500ae0b78ac902f605f40c38035029a1c3c64b8b6f0bb200ac0438125191a011468a804d189a0614609830711ca176414080bd13f2007415b803502fa00446d280211af6023c6b3811118c202ac05181930ff216f42258a1702ea13041a680c5034e1e2c52b8aaf052600f4008817d140500f65bd8541005e20f4018803d0bae27dc0c480a112b2379c41d84b1123e24c44978a3b120e03fa015c0a712b2237c52b844b15ce217c5f3834d177e27dc695878b098220c45578189052600aa034c04d189a318432d883c807b0494646811115d500ae41d885f10661b1c4988144804b021c08880a712b203a452b88c101b602541f9883301a900460c58025002204f2012c087003a0adc4fc808f07921d94092818b004200ac01281110ab900ae043810280431ddc043804d13f2023c00e82b7050202f401e8541005615b44d883dd07aa2dec0228125191a3454626818518260c1c4728225063a08b464b8b6f0bb2359c6bd8021031e2e7c6d289f318c227dc695831510622b245058299055205ec5578293030e20f44ac885f11be2efc5e1844b0c0a2d440b08048807b0c7459e4021863a01346268c61024a06146468777045a1c3c26080f3177d00760c58087003a10446bd8d67008a345469d803d028205ec6008185182604946468197009a313411281c30c622dbc1a6878b00420c1c47289f517ce3694557829318c231043878133030e02f414089f71a5620c45ad8d8314ea05140a1806904e105166f380a0807b00f40a0c18b031a04f609b89f6807b021c00e80451a2a104401e8d7b1a76359c05e804d189a0a046308da5024a0614646827100ca05ec609818703162ac4472814d0e1e325c0998b6f0e4a288c0d389f70f162abc14980691bce028453a897b1b0504de043845c80d3021c25882eb12b20a644f98021003a01344fc808f05021c3427c841d09161a2c13d876708a61b5c0ac825b04a2056a01ec03d031a075c0ea8493008a007420880871af632340268185032e313460982250fa627e40bd8c01038618c45b78d151ace00746308c410e1e04cc511878b060e23942ec81b503aa023c09b808713f20b4c1e482a700d2103c2a541379b4a2abc1498d3b1a5620c45ad8d8314ea37e40db4045981a021c09e80451802070c19c833d064a0cc402181371b4a27e41ed808f017a0a042488b45010e04946468c610346013462680c118362dbc47c841f1ace299c6bd8be71a5627e41ed818518821c3c26087050f1604fc28185f101bd04fe55789f71bce086c2588a21088237e470380f4827b021c2104137831a021c19f413393e60494646804d189a3184260812903e2053a097c125191a0134626830711f2107a07bc0870c0a2bb41364019810e023c11a8ac7003101de03b857501ed04b632b807f02ed012605f80cf0992156420b8049026504ae22f8afe824f021c01e89e6815f2d446b380af16ba21bc06782c500190016002843a824b00144a84121800a2f8a01bc005006d047600281448237001409340ad800a02b208bc005028d04560028be0822700140f6405d800a0172088c00517a9042e0028246820b001410b40fd800a0a3207bc0050c7103d6002823880ab001402a89fc81e7001407b40e9800a0d82072c005025d037e00283fe81bb001456a40db800a044a06cc0051891034e002810481a3001407a40c9800a05e2062c00505f227f2061c005144902ee00280da8173001406240b3800a030a058c005017502a600280b8814f0014058409f800a09d204ac005014d024e002809e811700143d94089800a2842042c0050c6627f2040c00506b627f203ec0050d7501ee002807a80db00140364051800a014203cc005073501d6002816c80e300140b3406b800a045a020c005008100fe002803e80c700144e84061800a14da02fc00501b1016e002808a807b001457c402d8a5a00160028770804f17643018812802f2abc006c293036d002613280990cb100164fb8009007a02cc14081d901a209c40c6802d13f21fa420684b100b6001408e8511040e020422a816309ea047c24181e90a910016004803d016605ec0ec80d1030e063401689f9097635946468d1500d601346268c010386030430888e50b0e31043bd8b6f0bb210346bd8be71bf2304c5348da518c21c3c695855b1136042c57f8891112a017c27a817b1802070c035804d001200f405981d901a2161c6208c4d18c21c3c02d8281030e063401689f9097635946468d1501821844472877b16de17646bd8be71bf2304c4ac8a691b4a224444a88331a56156c44d8aff155e0a4c0138009007a02cc140817b03b203440c5818d005a27e425d8d65191a3454035804d189a30040e180c10c2223942c38c410ef62dbc2ec8d7b17ce369447188951a5637e43f480890106081428c8985063604dc0ae8b8f010e004420c8017030a27dc25889f300c60a040ec80bd001a0234138817b0d7e28b44e689c90ef20904002402783f61a2c13d81cb058628a440c88eb16f61a3c2a28679055a20f449480850c0a379c013405f955e0a4c419866501aa2dec15680850125016e004803d01660a040bd81d901a2063401689f9097635946468d1500d6)) (q (ReplayFast.packedGroup 6 0x2e3c3d3801a803f021c002801113e622b468a8c1318c201346268b8f0f4e1c3c0928c8d0c6a030464b8b6f025e29a401581db00ea01c403e8beb14ae060c4fc8d670b1221b44768b7b02e6288c5518025180205a400f886f010e00442c488ed13f221b4026808f0502044404480c904c607cc01387cd010d009e0f2802914d60404013843112be0e9406f402b822203a2013c0111b4a379c0134025810e023c1408111011203240cc813514ed007e0438005171e01345348c6102e603dc658401b9a5627dc0268c4d000a2e3c31a80c118c21c3c64b813a8023063404380050b8a032c1408a39009a04440928c731832000c483818b15ba0dfc51b8a4b0022076c3a48587103227cc03b81150306052c0a4816f010613e426880e68023021c51c868f011601ba002c025003636940028195002227e4471808501ca25643f48457051200aa008c01b1b4a06340c58025002204f404380bd031600e418e881d13ed006e043804d000a297c0928c8d004a345405e8281005a09c41528011007a203c406807d02f600c4630806518362dbc695855b13ee0c7401789f911c6313430488e50bb2007c00d819516da02cc00e8ae702fa37e40008033020900f6012802f13f2238c002819512b2002a01cc087011e0a04471838d006b0a6c554402f810e001400d801f0022013428184fb024a02f4140802d04e20a64154850114fa379c0128d1518c2313452f8609191a23940328c1b16de1764152817b0062053438784c10c063434017402d805a27da013cdf9004d00b60928c8d009a001452f8c61189a044400884f503b60614609822518362dbc030841303ae07540128d15063605ec60081c318821c3c2608603000226141708a23006a021c0ea8111002213d40ed81d700c2104c0c6802d004a0c6c2588241000a065409b881d119a22f400540359b4a00c40088033000a009468a8c61009a313452f8609024a323447281851826089460d8b6f0bb2007c00d802e806710ac6f3403198c201346268c010386310438784c1121500be6bd8df91762282c013caaf16da03d2012c08713ee12c401289f9011e0c240c68771024a02f414081110f7e009c13881db03ae1f4c000818305da045c0538899144226945474025810e04940c289f7061206340028771191a013452f8195017a31341408c6102f60094302883d16f612c401382710fa60bb451080cd0241009e4fb84b1061204446c9808c804b27dc353800513ee0494646804d14be3184626817b030a30040e18c410e1e13046958c13044a306c5b789ed08be2d743048277083e006c00f8b6d1bce37e427b81a1031a042c0898da5017e062c2a68d648023021c4fb80d3010e00440318005009a0a040888a0d00ae012c0ed81d700c2104c0ab4011810e0134002824c800312c4000840f0911002e03187e9177100160438005002202f41408185004e205c017803101a627dc005802506ae076c03a817b006601b402881c701d60c8c07d81088067021c15489f706ae013406980631052205c41780bd0502027c01b893d00be016c345894d087207bc0fd8287006a126c247833b006500d66958125191a01346268c13044a29a460081c3185e325c5b78c610e1e13044f6805913ee13dc1848da5102601a409f8605025500ce19e821080630014435402f985a021c0bd818b00220634002818513e60c3c013882d017a153c07280b901662244419818701aa276c05a402b919a0082013c087004a002c00289f70612004405e810d010e01d40388a570502034c14580ea804b021c005800513ee0c2400880bd0502044403180d300c20854086833b067a03c2005c087000a04940c68011017a0a0413881db0fa627dc184811100c6018410a84b105da00e2002c9f7000a06340058025010e0c5c038818b103a0152012c08700220634002800b12b21fa405e83eb062e238c140811101d212c40c5881d119a0154513879702fa06a4027400b810e001400888e3031a0fe403187e90122002a006c08705020134217842b03f5002e0438281009a33d4217842d085607ec3e9800b156900160c28011001a203c4068025119601f44f988e302221efc06f8005022e1b7c25f885d12b21ada012c9f311c60092006ca39010e004447180bd0502044400681db0fd2034c0a189590bde2b8c07186e902360adc2e1819702722aac0bb88c50b1900360bd8087024a02f414082711bf232340268c4d030a304c112822d192e2dbc630870f1af6345418388e50022238c6d288a514d2300403486c30c061fa406989590bde2aa40718b7b0dd206a40878067142e2d5c1138249004e06ec04b8b1310de00cc160800c804b162451580dd1225008603180c3013602b200ec1110235004604380bd050227e4047801d056e07940c5818d010e049464680451a2a0134626818518260c1c472822513e600446d28d7b003a0adc6b389f9017a0a04630802b010e06144f98011003a0adc4fc80bd0502060c01a8025004202040024021810e02f40108193003a05d415b89f9011e0a042a0802f00622682012c9f7030e00f40c2817b030e0114008818313e62cf4407807d004900f66958087008a27e4047801d056e0a0405e8541004205ec0c28d67002226c41ea803d010e304c0928c8d18c22dec0948d15106201346268c01038607845b78a231af6) (ReplayFast.packedGroup 6 0x494026800b024e2e3c0c28c1302f630044f98c4d14d2323400b400782f600140438021002605fc4b8800b024a0a040e689f7001a0c5454e801d000e32340268c4d030a304c1128127171e0a143bd8b6f1a5634540ae8059003e379c3e283171b4a27cc02d805f120e002400d4021810e00144fb800d024a0a040c281cd062a2a744f988ad14da0c6c0be847d022231cc10f8221014e1fc40b8401f801a00140438125050207344fb8315153a013410684f90c490076002808713f2238c0928281039a27dc0068315153a0c5c18e804d120e23644c285f301060154070400d800a27dc0068021030a27cc3df8005010e002c09281cd003a061c140812703f209c40bd8959120e06144f9805b00be002400f80251a822b9c46f8a5b10560592012c005010e00340928281001607340268127003a07e402d8907030a27cc02f800904e2032c6d28d151a562e3c6268c8d1bce05ec0ae8c13044a0a143bd8b6f00b2006a010c9f911c6018c3f481fd00aa25640be85f30022261435b82ed081e17d408f8cc4803f0014043812500160734140801d04e2032c6d2804d024e07e468a8d2b171e06146268c8d001a379c0bd815d1062241c6098225050a1dec5b7855b00b227cc02d805f00fe16ec329805300f637e4337810a803b0014043817b12b2002c0938907050206144f987c5003a36940658003119a22f460581871082237c42f8107014a15cc0968ac4803b00140928c8d009a31340058185182608940938b8f050a1dec5b78d2b1a2a0164003800d1bce05ec0ae801b010e00140928c8d009a3134140800b030a304c1128127171e0a143bd8b6f1a5634542ad8059000e204c0068de71af605ec0ae8831172619b455780a105420a543e2890701a627dc4f9805b00be07347038e090bfe1194004846d037a17f446588bb031200d46b3401b9bf203f200bc20f053e2dea008c0050016049c0c280b713e500364fb84b1001a021a005c087002227e4005801700060b5200bc01113f2002c5b14011810e002c13f8087000a049402681cd050209c4106818513e6279c088826301d20104036889900fa1faa006c0d3010e00140e68281009a107400684888017203440780ad007e0362003c087000a0a0402681cd095e0a8414a81510a0229f2002c18513ee27cc00280070306002c03b807c8017001c0c18005003627e44f9800b00e60452005c11113e6001400e4007810e006c0c580c7000a27cc4fc8111130a05f400e8087002e0a044f98187003627e4031800b00a21a9c00887e710ea001c20486f904ba1f642b6881100f9007603b811a8023004400b800b0d4e379c6fc89f302f600145c7804d189a0494646815d18c205a400d84f700b6017c60987a70c6a030464b8b6f025e1efc6d2801d0ae61bbc2c0873f0e8631e430281f51a562d740828099120e18f200ec125191a28a430289f90022304c0268c4d000a2e3c3d38125191a18d40608c9716de04bc0fa8da51a562d7408288eb11c602ca00dc08700160f6c0478011002e0c2400289f30f7e0a04088801b00ea01c403c8a5701e631cc2e2890700ee335c17781710d4e12c40c581830fbe031c4ac8a5501f214fc19886b48037021c00583db011e27cc14081110d4e05ec0c589590036060c03680930fbe031c030829b09ea061c0c687d30152039c34580d10d8e09ec2048819106616e4524401b93e600144568114802f021c08880e900e2050c005804d000a27cc140801700ee008408e807d13f213d4058818307b6283400d87cd0301006e04389f907b60b740d680de802f27cc0438005002217842e289071526186446b400b800a27cc4568115010e27cc02680d312b2006c03188e3115a1efc140811101362034036801d03b6002c008801f00b6024c00d8959101a1fbc0a9805f03de00144f988ad013600741a38b7b00da0494646804d189a2e3c31a80c10f4e325c5b78d15004a180c3f480631826318409787bf1b4a00a45d6839f0b9618142eb813113c237e400b8125191a34540028b8f009a31345348c610059005e077886f002e021c008809312b220343f78153000a2eb4471876306b2016c02f81ef03b60d1c5bd804d01a634540928c8d1b4a2e3c626828114d2318453a816513ee34ac0bd803518020e341178a0d1785002e0d5800b09f231b200dc005002227cc4568d15182631840268c4d171e1e9c0928c8d0c6a030464b8b6f025e36945348d6700362a8c012802700fa0d1c5bd802b0ff223841cf8605196221bc55782931bf206dc067802d844e1f42015c9f30f7e007c4ac802700a201e4456807d0fbe00a4053802a80530444341893f0b8a292a013c5c5010e04444f98d15000a0044456801f00be016c4fc8d670036304c630804d189a2e3c3d38125191a18d40608c9716de04bc55180a7004a00a4036806100d613d43ef880d0306009c5bd8959011e1efc6d282810e9a04e46fc802b0ff223843b58761073e039c30281d5018e147c4278d2b1a7e02ba015c9590fbe01b4406809b000a035c0bb8add1176038a014c0050229009e04380a7000a22b41a381710b7e162c3098a92804b021c4f980a712b2007c00288ad18c201346268b8f0f4e1c3c3df8c13024a323453484c102e62dec1a3856b11da178403e81710b7e162c0d2861314520f94460885e803734540928c8d000a))) (q (q (ReplayFast.packedGroup 3 0x31346098225171e0a143bd8b6f02ba27b44fb84f700b20734483818b1bf21a9c6f38001153a031c4c287c5052a0a840c3829b02fa237c044800d07b200640218013175a00245ae801705ee195c08c810b1b4a000c48484b68033021c00282810016000400380d3024e062c0638985030a27cc1ed803b03ce2a4c2e24017800a002c0938907030a27cc2f080a48027021c00281cd050201340cb87e5004600640ba400d800a021c1508295000e0f6c140804d039a12bc4fb8309067a0cbc338803b03ce067c2f0863f02d60d2a000c005000e002c4fb84b1024e061418489f3002a060c1768001065e1ad402e4009800a) (ReplayFast.packedGroup 2 0x86c17684b106760cf452380ed023e195a001c087000a00044fc88e3016603943f48063024a25640268281030a27cc45680d3000e27dc0e68a9d130a05f404486a70962027401b88750aa225340dc8191040e082c54f4001800a021c00383db02f62564092804d0016049c140818513e622b40698d2b191a)) (q (ReplayFast.packedGroup 1 0x21c002800b030a27cc0bd800113f2017c02d88e301ca223c4d383b7010a000c0c18123002a018c0fe87e9115a034c00389f7017605c44b8840f0022) (ReplayFast.packedGroup 0 0x64fb80070d4e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 7, ReplayFast.get4 done.1 0] = [0x45008846000008020008000000004000880004000000820080000000000, 0x46008846000008020008000000004000880004000000820080000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x45008846000008020008000000004000880004000000820080000000000, 0x46008846000008020008000000004000880004000000820080000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 7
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x45008846000008020008000000004000880004000000820080000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x45008846000008020008000000004000880004000000820080000000000 (by simp)
  refine peel_all [43, 53, 59, 86, 103, 107, 122, 159, 173, 183, 205, 206, 210, 215, 219, 228, 230, 234] 0x45008846000008020008000000004000880004000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j17.mp hpred)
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x46008846000008020008000000004000880004000000820080000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x46008846000008020008000000004000880004000000820080000000000 (by simp)
  refine peel_all [43, 53, 59, 86, 103, 107, 122, 159, 173, 183, 205, 206, 210, 215, 219, 229, 230, 234] 0x46008846000008020008000000004000880004000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
