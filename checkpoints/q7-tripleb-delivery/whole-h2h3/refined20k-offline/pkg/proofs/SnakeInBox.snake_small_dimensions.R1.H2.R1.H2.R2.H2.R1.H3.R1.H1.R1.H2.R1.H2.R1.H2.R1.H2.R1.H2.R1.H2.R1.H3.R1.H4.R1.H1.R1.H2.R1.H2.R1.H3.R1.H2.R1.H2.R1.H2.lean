import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2681d) (leaf 0x120890))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b43282d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1a433847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f19b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619431823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa25449815) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea35462895)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1b43584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x2022043f841) (leaf 0x128649276))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb956b236)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14224447889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xde19c2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c32829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca1d434865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1722644b889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c698c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec59893) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1da2f45688d) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea39471865)) (.fork (leaf 0x13623445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742681d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1131ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc35863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc70881)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c32863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5563234)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11f88e)) (leaf 0x1121bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc21742a81d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xee1bc33847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1be35c678c7)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19231c62889)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x115195) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xf61b43582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023fc778df)) (.fork (leaf 0x1722a453889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbc5712e0)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1021842f821) (leaf 0x123816))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16224446889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x108a0f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d21c434867) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb355f2bc)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d636c668cb)) (.fork (leaf 0xda19422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b435865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc3d802fe)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x2023045c8b1)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0xba14426845) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43b859) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59833) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2c45688d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e63ac71863)) (.fork (leaf 0x15226444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac32863) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456831) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a432849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x102145) (leaf 0x112a23)) (.fork (leaf 0x1111a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021fc3d85f) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11b806)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc2a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da394568a5)) (.fork (leaf 0x16a2944a835) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10e18d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc758730c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xee1a433847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ba354668c5)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3544a855)) (.fork (leaf 0xee1cc29833) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d459893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15229c52889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023846e8a1)) (.fork (leaf 0x20220430841) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xba56d236)) (leaf 0x3703e0600b91682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c631c61883)) (.fork (leaf 0x1021842f859) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a224447889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101153) (leaf 0xb255d2b8)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1da2f45682d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b234464889)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1161ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f478881)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0xce19431843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13625449883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235462895)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c678cb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc32835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2d44a835) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2c45788f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc6d8623e)) (leaf 0x1171bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba1542681d) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x106151) (leaf 0x1da3ac668cb)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae2644b893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d61b43584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d6394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbd5732e4)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16228448889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb4561234)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d63346588b)) (.fork (leaf 0x1ca1b432825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x6604c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc4d82302)) (leaf 0x3783f0600bd1682b04e03c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d81f) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11518f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e42c839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc728e3)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0xea1a432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238460881)) (.fork (leaf 0x1622b44682d) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239471865)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1aa33462845)) (.fork (leaf 0xd619431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x107145) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2a4538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13b846))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb8569236)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d239464869)) (.fork (leaf 0x13e2444788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1de3b47586b)) (.fork (leaf 0x15e27c4888f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xda1942682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11419b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1b43582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16e2bc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846e8d1)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb9d6c236)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16224447889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21a433865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19e3346584b)) (.fork (leaf 0xd219422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x17a2b44682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ca38c62865)) (.fork (leaf 0x13623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b9)) (.fork (leaf 0xc217c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3344684d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b232462889)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x20238440861)) (.fork (leaf 0x1762dc598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e6394718a3)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c32863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1da3ac5686d)) (.fork (leaf 0x12e25449883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1d439833) (leaf 0x133836))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c658c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc32855) (leaf 0x13683c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc658523e)) (leaf 0x1161bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa213425845) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba3446684d)) (.fork (leaf 0xee1bc33827) (leaf 0x129822))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de33c5786f)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x18622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xbcd722e2)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e851) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a224446889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021c437851) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11a804)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439835) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d452835) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21b43584d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5d03a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc4581300)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x202304588a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11018f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61ec35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21a432829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x103145) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb7d68236)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d432835) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2d452835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10f18d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc7d8830e)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12222408809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xee1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3946a8c5)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ae33c63847)) (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac678af)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d61b435863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846c8d1)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbbd702de)) (leaf 0x1101b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842f851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224446889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xea1941a825)) (.fork (leaf 0x1822c457891) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de344678c7)) (.fork (leaf 0xe21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1181f5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x12789e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644a889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5602c)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045e8a1)) (.fork (leaf 0xc217c2781f) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e635469893)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23746d8cd)) (.fork (leaf 0x106a0b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1be36c6b8d3)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d234464889)) (.fork (leaf 0xda1a432845) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e470881)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431823) (leaf 0x124818))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13625c49883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235462855)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc758723e)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x118a2f)) (.fork (leaf 0xfa1742a81d) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a3144684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x107151) (leaf 0x1de3ac678cb)) (leaf 0x1ee2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1101ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d61b43582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d6394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x102a03) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb4d62234)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca19422825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467851)) (.fork (leaf 0xfa1b435865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x6704e)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da39462865)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11f80e)) (leaf 0x10f1bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18e31461883)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb0d5a2b2)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x13225c4a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5)) (.fork (leaf 0x17a2b45288d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619431843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61d439833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456831) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1bc34867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646a859)) (.fork (leaf 0xea1942a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43284d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239454869)) (.fork (leaf 0x15e2444788b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14aa29bc55f15e10bb617682e705b114d657782df09d2210446d452f88e611ec058849f05b912de17c84b68a5b145428b8708855b258c15689688a572acc3cd452982a21232293caf10e9e142e5488a788a131cc439b84ba89fb06c457444e991ca237c16f44e58886137e2c7855a899b269c4d88afc897725c425d44cb9336265457e44c388020f9c260c39d073e0b6215bc2b7129a12ee4ba82de896f0bc416c44b58b1e16443d044af81fa12a607f82dc89332a8c5488562890f241c48582da871710041c5448191b22bba15bc949056e2532235c39507220b62232c39b07320b6222fc35f06ca0b7222bcf6b1ef50dde1bb8daa88ab0ddc6d4444586ee369a216c3771b4910ae1bb8da2868b0d146614429868a3302213c345197d10961a28cbc88130d1465d434b869632d21fdc34b19650fbe1a58cb087c30d2c65743d5869632b21a7c34f192d0f3e1a78c9487970d3c64943c9869e32421e2c34f191d0dd61ba8c4087870dd461f43af86ea30f21d2c375187506460c88c2286df0dbc60943a386de30421b8c37118090d361b88c0286932fd41a4834d17cd0e5e1a48be2871f2b8435b438b8c8a0e2a1c6cae90e262db4388438b808a03321c4c7170d5a1bb2051c0a305b10dde6cf80011b410dce0d68ae886db27544eb82da831f063c377436b865a013c19a434f99160b94646434b995232ac0a9c6c302a62ba21a3cc99164a326a1a2ccb7064632e2005cc4500160da41ba8c75068a30cc6208c51001631dc62b8c60868b319c6148b1d1855002e1bb838906ea310c1b48c3506e6309c1b78c1906da0d1c1a5834f06d60d140058f791eee2ea2005c00b176d0d161a28bc486d70dac5e7434f869e2f721a5c34b17d90d1e1a38bfc86db0db46054389988a31521bbcc5718c90d261a48bd105c22f4a1a4c34917a90dd661b830318710da60c88373184906461ba837706d20d341a48bf717f22fc45f28be717c22f540c88bd286ef0dc4603437586de30521b9c37306e20db4604437386de305a1b8cbff000630021b7cc0d05c6303a1b6c34706d22fea1a3c34b068e2faa1a5c34f06962f6a1a7c36b069e2f321b5c36b06da3ddc7ba8ba686db002c5da436b868a2f0a1b4c347069a2fa21a3c34b068e2f621a5c34f06962f2a1a7c34f06d23dd47b98ba486d3002c5d9434f868a2f021a6c34706922f5a1a3c34b068e2f221a5c34b069a3dcc7b88ba2869b002c5d8434b868a2efa1a4c347178e0d241a58f6f1eda2e7a1a5c00b17590d261a28bba868f0d1c1a48f711ede2e821a4c00b175d0d1e5de834595c62ee2005cadf175500260048b6500150d0e0048b6300150d060048b6100150cf60048b5f00150ce60048b530015001e0048b3d001500160028b0d000d0c8e0028b0b000d0c0e0028b09000d000e0028b07000d00060008b0500050b960008b0300050b8e0008b0100050b860008aff00050b7e5728ae115f10b765718adf15ed0b6e5708ae515e90b6656f8ae315e50b5e0058add00110b560058ad900110b4e0058ad700110b460058ad100110b3e565800a859b297c00542c794b6002a15fca5700150af64e2800a8577270c00542b990aa001a15bc853000d0ab64268006853f212c003429d9056000a14dc82900050a664138002852f209400142959042000a149c81f00050a4640d800a851f2064005428d9026002a144c81100150a1e3698006850b1b4400342838d9e001a130c6cd000d08f6364800684771b1c00342398d8a001a11ac69d000508be34d8002845319b400342278cce001a112c663000d088e33080068443197c003421f8c72000a10ec637000507ce31a800283b318cc00141d38c5e001a0e2c62d000d06ae31480068353189c00341a78c4a001a0d2c621000d068e30f800683431794001419d8bc6000a0cdc5e1000506462ef8002831b001c2ee8004830b001c2ed80048307001c2ec800482fb001c2eb800482f7001c2ea800482f3001c2e9800482cf000c2e8800082cb000c2e7800082c7000c2e6800082c3000c2e5800082bf000c2e4800082bb000c2e3800082b716f400441598b7600220abc5b9001105562d880088247166400441218a56002208fc42d0011047621480088237109c0044119884a002208bc2e300090426170800481f70b7c00240ef85ba0012076c2d90009037e16b800481b70b5400240d985a60012065c2d10009032614e8000818b0a6400040c18526000205fc28f000102ee146800081730a2400440b78506002205ac167000902ce0b280048163058400240af82be0012056c15d000902ae0ad80048153056400240a782ae0012052c1550009028e0918000810b047c0004083823a0002040c0bb000901fe05c800480f702dc0024079816a001203bc0b3000901d6058800480e702bc0024071815a0012037c0ab000901b6041800080d701fc000406980f60012033c0790009019603b8004809f01d4002404d80e60012024c0710009011e0378004808701b4002402f80d60012016c069000900ae0178000805300b4000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x171c57740bd860602f2386c70d15d11c4e3898ae89047158c578455b8ab62bc22b2c56515e11c3e3878ae88e231c4457446ef8dde2b9a410c0011059207e0028858903b234c57745b5868616d23e8c7d115d519be181866e903700041504631800618c240cc3391391205e46e8aee902b235c577481385ca0492217c339085d20461718086901f0b8401841b383662ba2406c32302d106be0d78ae89017065c573407d800601f20c9c19315cd1a7e172869e8517001c145435386a62bba375c6eb15cd1bb63768ae68dcf1b9c573480586862b1a1adc35b15dd0d461a88aee8feb29f457847f380122b323f4ca7715e11f5e3eb8aea8fb329ec57847d594f22bc22aec55d15e11f4e171863a89571f4c57544a58f9e2baa1e5c0090b7d0ebe25284ab15f50dc61e58371190631ec0828c7886e30ebc62b8c5b188a0dc23e4c7d115d506560ca8ae685fb0bf418282d88f77101c4cc83e88f6f1cf425d47b599f21c7c67d47b3887a0b623d8c103019d019e03382dc8f2328645c68a108de31bc45f945778aee3cfa3c5c5771e790ebe1d78c708dbb1b7460f46d38da630b23c4c03f00d20cba37cc2f305ee0ba437c8a108f0320ec4d289488e171c2c574477b9e32148c78d4777842a2c9c10c47758a3a143457d4771826e02d410b43679c260d9c70a41b185c60e540d8476f9a8e1ebc6a4476d9cc225dc731476b9a8e1ed46a44763865a03b4197475d88d60ff41f6473f8e5a077c16f800505b91cee6c282811b051ce66aa8d471676352239bce1311ce3852398c8010f9d1c9e33c87ce8e471f843e8472182a21252383c33516220cc2382c4c10acd1c0e51486ca836b06d45744701829a1fec57446ff95de0ba420d86968dfb291c0318a108df3291c57746f7856615fc23946f592e625bc57e44df9212243426f8af08de70abc24f84768bcf035458880d08bab0acc2b9847286d3242453d43578a3605bc273428195d60a044028ae8869f1754578434b86ae2bba1a3c43909e211ca1a2c2e10bcd0646489890f05b5002e1a386f3068a0d2c1b78ca7069e002c6228191189a315c62f400b98ae0da46308c7300163222379ccc5199d0d1e6718ce10de633441a38cd28de70dbc65183fb08520f3e6628ccc86df0f3c37983af18e60dbc1b48c628de7321c1d78c6f18ce321463d8b1f18f10ebe1b78c5718bd0dc61a48c4886df0d240c88c4e86930ebc37986f506de0dc437883488deb1b7461046f38da630ba378cbef00c22fc2374cd91000e364a372cdcb000a3732371cdd905ee376a36fce9b083e3a72310cf0f0a0a3c422bbc6211e7615dc79c46218c422bc21e1cf5b06863d721bacf6300123d921b4c19118a60dd43698369186506461e186df0dba064236fc6d318611b7660d809918391b6636c8dbf059636f236ccaef1b7a211c6df46d7886214ba36acd4704be3522369cc290cba30aa0d8c091010d06b657481ad014e06c2368c2df06060b72367c57714ce1592366c00105de0aa415046cb94322e3c50946c788021b1a364c85f144e285a363c87510f60f9a362cae90e1a1b0c0e982de8d872ba4316823b0e191ade1c3837d05b91ac657488070d8218b2354c1df03251a765788a77172a29f234dc06f00e6084a34cc08100f6084a2b0c56115e11a5e577845f05ba014c1ac4693939a273c16d46918dd22b9a343c05906a11a0e0f081e305b119fe19a836b08f611cc084867e8d0312bc01e80ce8cff02c416e426b8fd209ac573467781b20b72339c4eb09ea2bea336c7e10fca2b9c02080ce8cd7091409982188cd301045734667895e0b7401e80d68ccb078c043406390e621e416d406180c60184574466389e610ec2394661893e128416e444f88a2113c16c44ed89da13dc57d465f929a2e1c4a74655815202d4249464f88be0cba325c24705b919265178a3305660cb2323c7e9081a18f604b80cc8c7309bc3e8463785be18f425d894e8c6b289c4338a128c67084c58b82168c5f04d42cd462d8e122ba2315c4a1026a11da314c4a1026a11e2308c49716521242031c0630c222bba313c2df000a12ba312c9311c71188e39d873715f9188679c8a931e75187e3db87b115f90d561aa8aee8c3b33fc68a424b9a8e092c6a4461b936e264a30cc82f129d185e4b68b7112cd175e21985d68c2b25b45b9896a836f2ba40db8b2909f9184e354869e867b3c8c19e8f248bf709e407c45f985be20d44a845f7963603ca2fac3e9169e0f922f9ce371c9117be523885f1429179675483391d55178e5238a1c8bb73d142ed45e1887215722efcaef0a360d522eec91b12460f922e2c5c51e9d176e2e28f4c8bb310cc2e745d78ae615922eac565166e156a2e9cae70dd2098437345d18af215822e7caf10b1e16422e6ca471429172e5238a148b931c6438e8afc89473bbc2518ef08b8f23745b688da8b8b3d241a08f4a8b8728bc42f8a148b831d843af82da8b6324842d845bd84520b7a2ddc75d0eb60b6a2dcc21f05b516de36082da8b6726bc4b545b1923e0b6a0dbc1b715d116be47088e315f9167e5548aaf15f9167642188d28b3711dc5a184788b232bc40f285908b332bbc46a8b8b11a5165e3eb8aea8b2315d42b1458d945e161e523855790be28521accaef06b22d141aa454f90d228521acc35915dd152e3ab8af08a770d042cf452b8eae) (ReplayFast.packedGroup 6 0xfac5a483e6935b349c69d49a993422e245778607148e12024d0caef0c0e291c40a499f8c86254a4c3c5ed05b5261642082de9307126c287849493031eac32987a092fb12ec16f884112d917ae2f583448bf31afc3d487a2856f0adc25d86430bf125ee2bc855c92f313cc1ab49618cae1f4a4afc2a905b123be47888ef15f92566550878092ab13e4020832c928b0d1416d42cd83da07ac46b42c794861fca15dc2bb15fa0b1c1668a14928707a40f388d692832b9c27c8139128205cc0ca494195ce13e409c82a9032a24fe0b882d8927b17b41a24937886e10d416c444d93b211345784935825a24c60a68812925f291c508492b865e2d0419949299076233a493c7e10fb516062c085730fb1249654787d4924328a450e47b385e6236a21dc43b0f6518f6133863c88e304e428182b30dee2d542384917854e206a489c03502da203a2ebc5d715e1243e578857903d21582481c1ed03d60b620a5c14b10252406225844905b123fe5738503027223f60c98b2d032923ee0dd81bf05b923e61598503065923de51786ca91eb15cc2b348e795ce099c096819491bb2bc454689cb0fa9236e01b8177101d236633887d291af0c1c18482d891ab27444e982da91a72744468c8431041233e4cc894891972bac3f087d691932bac33e84a49183035458c80ce917f025406848bd9d963b92222cebd1d221112426ce671cf5212e36c8e56909338f472b483d9c7a394241cce191c5d0e961d28e02906f37b470146e99bda3822371c6e90dc520b66a68d62905735346b448298dba34da413cd231a6d1fae6918d3c8da31b4468a43c5878a33c23e3ccd719e11cfe1e28cea8e77335c67546e58dca213473e46e58dca212c73446e58db2212472946d98db220f471f46d9885620e4718442b87de1cec70d43ef874a1b9470243a58db20e941f7842b1b691b6636c8dee874b1cfc1d288371af51cfe391882d1ac91c8e378882b1a9d1bc636e88291a711b7636e88271a491b7636886f11a2d1b4620486dd1a0110261e2840919d90f161ea83c519b11ae6575816f0e462b9a340c01d00361a02018c00f001a0b8402c82ed00610e1e1c388ed11e60df436846218e4a075c39f457795d6200433a87ce86871fac1a189a314762a7c563445795721ae21cbcac10f8d0d261a48c6b072e188464043d586920f5422b8c6c867b0cf42bb484f909e15da429c33d10a522d6427885291673bac77f48af9dda3bf2456ceeb1df922ae7628ed891533b1476b48a79d0e1992451ce5f1ce9228672e8e74913f397c739489d9cba39ca44dce371c9522667078e24912f384471248959c1e389a444ce111c4d22062168df886ef35bc1bb487b9ae20dda437cd451ab121966a18d5890c735146ad48599a3a34ba005c00b1a19215e0058d0a8693215c1a48c4a90af311c62e43759ea60dd2214cf5106e90fee7a98f56879f3d447ab436f86de33d21d1c36f19e5002e1b7800b19ed0dc61d18cda86df215c1e7842907f60dc41b78ca490af0e8c66f4855874633721bacf5506e917167a385c48aef3cdc2bb48539e6a15da3c5cf330f152146798878a867b3c3419e484f9e160cf2369cf090da51b7e78386d28cef3c0c33b46659d32199222ace9708a9179674a85e50dbe3a8a2f2c5e51d612136732884b9c9e212671d883d9c5a20e670b873b9c021b9636c8dea885b36ec21644279b72109a212cdb708491b8e6d983ee8db310ac37186e51b621b646e046e58dca373a371c6e31bb90dde6c0837687c335fc1f043c99afa0f22374cd79074910ae41b842b0dd235dc39d8d868dd31ba46ca48379ac220b66a5882b9a6a20a669088279a261bc667e86dd99d210261e28cd487ab31fc1cb43c58c421b7420483d5193a31f41e246dd998a331a310cc6908af311c62c434d97c20d321e1cbdf06990dd622b837507863d821bac3751ed1115e22b862107863d7a310c3751ecd0cf619e8f210c423c5a19ec33d1e551b4e3698f1f0c423c52369c33d1e5119de33b8f1d0c423c4a33bc33d1e4d199633286df1d4d19962f28eb488ab115436f8ea488ab17947594445888a1b7c75044458bca3aba216c42d088a1b646e444458dca375a216c6e31bc9109e213842d0db2371a216c6e51ba9109e3718de2884b109421386d91b89109e3728dd2884b1b8c6f043ef87de109436c8dc2884b1b946e843ef8dc6377a1bbc37707de1cec6c743ef8dd236721f0c45507c21cec6c643e18dd2366a1e4c44507921cec6c543c98dd236621d2c42d074a1cec6c443a58dd2365a1d1c3a3084e0dc465083ee874733146654397872e10941f083c9193d0e5e6628cc8869b0e9436986dd07460d341cb86f088473a342018e8a866b108c4de8aee8543000419a836b0cee0a821b4c5750b060da2320c2e301421992092c2e502ea052c092463b85c6190431d408785c602340434557945e155a412caeb10021c9a20fc41f130e0faa384c2e5086e04bc09246a985c60284043403f95ce00fc354461385ca184a317c4a10c5d16fe00082a9086a0a822b1c9af137a0fb202dc05715d2016402d8aef148e1c22004c009159914662d68a1487130e2457344e589ca2bc220cc519001210642d585be833303b4084847682d30c8c2508147037604d40b4419795ce065c59081988abf2bc42b18b510abd17de2fb80f68b8f))) (q (q (ReplayFast.packedGroup 6 0x193a5d5c2b5068d2ea601e8afe8c33266430c44839026120c23c4ba7856619fa0dac33512d906ce57481b3162606d25d2c12d1747099c1084ba1881a25525cfc13108e52e5601e840d01a52116422848c972710345b54b8d95d61d343f087c8971728bc50e4b8784de08425c1c65d01ed2df657582810eae12925bcc845092d2dde01e82dc8b7316e4575429981fe0a625b8c27906e51f963fd88c88b731fec46542998fc21f94573803b019d01c6079807101e106860d082990b712db66fe8aef1c3a387c39b8de9106d1656578859512361f620efc0cd00ee033a0ebccf919f6075c0ef82dc96d70acc278832c90170654056880a815f0844057821496d3054c2484b658202040c57d4b638252050c4094abd822e0b724e4cae70d6628a437345e195e215cc2f049c789e21bda487c07f00ee083a423caf1121e1144423844e921f2bc42bc88230aca079c232484788ca243a165c84705962bba1eacadd07a926f62ba8abc927b19d4305893c91c70c8c16f48a7937a0b7a39fcaef1482238c24046d194f633941a68c570e7e2ba430e8ae50da10dc653d8ce715d22b9c66981c306e233bc681477b8ef6271a427c77b109d108e21188a6888b272421184448cef1dec33b45e58846179242aca7b10a91b8e50686e2884b2834212472394f60d343918d68884f28342134881941a22021d1ca7b07452d8653d8370878b0d3453d83c486df29ec1b746d9869a283453d86d91ca10fbe53d8a0d069a0fba1d2c34d14f628341d2482994f60d3441446f194f60d34378442b869a29ec506842b1c5d2d7e1a68a7b0e7d2d5e1a68a7b0e46358a5aaca7b069a1b42204ca7b069a10221eaca7b069a0f521a4ca7b069a0d2236eca7b069a1b7469e485980162162425ca7b141a0d3442548b58ef622d219ec77b0679214e3bd88528da71dec36946df8ef61b7a455c9c9115522a64e488a888ab108c22a466588463a243324b5393923b025a7c9c91d852d262c98511083a09f42d583ca968b03fc01d80d49687053c4094b3d85ba198415884748e631cc45754b2f85ba198415784748f87287c5128afc8f831f0c3e082de961f034c58780d09653252c5c2894c964b2b9c3778b790d2123fe573804104ce23fa58fce13070e385258ec401006e033258dc03712552c666a3825d1a912c463ab8596961b0bbc17a82d896172bc43ab8ab30fd12c2632989668f9f2bac3ab8aeb0ffa1f3a583c34d14f6102430e86d10f6a339a1b1c32f06c30d841b18afa960b26bc4c94b0388be0b0c1ad4b01812e02644a44aff819e2c5c06945fd8bfa17a41a242198126091c10c463d8082103431e4a598afe296257bce1d06cd2bd62e288510bb62bda42bc85b10c20b6a005ca7b10ae2bfc6728af915ea002a57fc3a300152be60e18cd093933adc2268eb88ef71dec5778f1b13922b3257bcf5906e92bd61b8836e95e701c403780d095db144c2734ae58f6a334a571c51309192b86573803509e604e40ca4adf95d21afc39287108a4b149428a8a1495bb31ec0828c7895b707cc0cd82da95b301645694ad793962a0215ccab3156e159214fc2b9053e25b2164c81b158e0b245778a4710392b5657382db0d4e06aa569c035101d2b465788ab30fb12b3e28a84e68853289c2144acd948e2ba2565c50514292b261558ac68d772bbc523860f10391a8e16d86bb0d452b1e162881a8e1700e4407423d847a1c2a562c5690acd2b0e57487170d7e1c4a560cae90e2e1afc1c64abf8a2e205255ec58f0acd0e2657387170d5a0e245b386ee957702744fe4ab9822a1982004caaf00112ac638b82de93f3258c4fc896d044a0b7a553cab30cb6258a52cc09714b12a967718ef6839f33e40e78cfa9547351c3dc8d48953b1ed4673873a952f051c406434998ae0d22233c46709290f0e02280cc869b0f0c022834c952737c47034a8b99f21cd467d4a7f81a2012406641c399f2070c67d4a7d95de23944d44a7b993604f464c4a7985c20b62351c36d0d4529de2ca858f0fb129ce2488b45092929c657386ad0e6a1bb2328c9750ca225a2535cecf1dc5299e049866094c729a45094429945e14145298ae6879f0f3c2144a6199f21cb467d4a5f9a3e349a52ecae90d7e1c4414287a494b72ba435f87a3050a1c4252cc1390421295e2ba8566949b27545264a559a8e1ef46a44a53827211e2528c7a1047a1e6a004ca430011293e5178a12949b20bc4104a378a4a2ba251ac6f512d928ce18082fb05b128c604f80bc89032bbc40a8b890901181630288148bdf28bc2f74a1b99f21c9467d49c79db6128c4568ee71df2271a506cdad056a36ba505c65312d208a43d049c5893a27124fac83b13e91eb625780ce8d431a8434f47a78f4e1eb2322c6450199043e63d8c79021e045416e4a098d3e0b6a351c2db0d461a7a502c6930d911eb63d68afc93ff396473749fd811220424fdce6f1d051b160be8179034e1b12489c05d122527e6577884112da0ae440b49f793d227ce25d896893e32bbc27482df13d7210440b49e996e6194c4be49e787fa0f9a0d5c6e703561bb24efca23145a2bf24d4c9a915dd276e5bb869093b33b4c7738ef893a3106c1f249c99e32149478d49c7916a1b7c2e28851079e176c21449c589362bea4e1c8431062273441049c18f560b7a4dfc153091926f63d5866e936b) (ReplayFast.packedGroup 6 0xe92215c6e508551eb640587ac8b370b6409789370cc2166a55fc513157d325621d84f109cd324e02b880e8adf15bc2da4c91807623025dcc91b17712f160a986c1178a2ba2285caf11222142a647caf112361fa260ac9cf1829323609b84a108f1297e6aa87390ede297a609c9cf0e0512ce2bf8210896312c425982dc94bb2ba43038c1294b729745b98a5a99171fec5f682db0d821e9239eccf90e7a33ea644c84112e21852643ce1311e63852143c1ab050e1bb2642c5710b69320e3a085b8844325d4110896899031c4c38880610a2e0d425b3c6ef16ce1bb263fc13d08e531f638d838c98ef1f7c3f38afc8e3b181c38d870c8e331c6438e84cc98eb001416f407f80fe2fd2571c09301ad02ae57185130156125a639c0b108f531c65758757189928c60498a3093a7274c3094c6f82a22f12636c24904862bea635c01700221302634c5230a512c5604f8bf886972bbc1ad8b15069531963ee87f90fad1d465108a3f14391d3e3a7875105b5318e7678aa493532bbc290805f06a11b1636289a898c303f45fa440b8822102a62fc0790ee20b7262ec5210a51316e57889230fd11b966ba826f1ae50dbe372836f166633ba1b7c36f1a0d2cce67c8cfb19ce2ccc6724c598726279a5a1c1e1088e2d0a62ac09704ce0844629cb35041d3146421860b05b5313e1f8840507ee2bea626caeb0ff61292160c2c11035272657387e1139121ae27882a9065914a62c785288bd721ac2f54c4b82e62b62624c40d008203325fbc6710cea0b6a0e0caef00be106c1a841bd838206f457d4b9192c62e444b2407b80fe01ec5fb80bc988f39647738e6f185a2f225a9ccd30f8e2b9c6818d050386339439d494d929a100a5a7cae70e2e1abc3764b3b93660cd41f443ff87fe2bea53dcd4704b235222ddc87d10fe16ea437c7fd0949218e43788631a8e352469f8b3b1a6528364cc8911132522ae2c18a8d123922a6338867506d9199624f84a10cc212bc5fa43638ce60d8a2f2c6650bc9109633288a887930f2421243a38746341a372c36f1a1117965a788aa888b2d3c76a442d8bca399c740434d888a28341a68a7b0dc9109e2138a0d085a37ea525c4271bed28de2138df48bcb17945a944559d0a11520c7c045031d148e2918aef149628da613c693184d307e00a8c1e97cf05945f34c4382ce275403182b510412b2e2788aca95930bec1c88ac8981b24246064bab90662eaa2cac58f0b292c465888aea949b10d4564486790ce29324e1c8671385247e27885050d95234e48f88d28e971d2c31f88d8926b05ac49a48db85f2236a390c58f0e41300602b8c00873311241cc48e391da1adc47988e29263111c4984009937200223a4c7490d4e1a7a3e3c8550f8d302604f80f48e8b1d146044c4190fe21f416d4c3f89fe13ec57d4c3d95221f6261dcab30fb130e622382d8986f1d343ea4c3595622c92619c81b05b130c6578844f0ab930be5468af0985b3a0c22a4c2b80c62bba293caf113ae149a614c60f0c59309e16d86c10e863052612c03701a5308e578887f18430db43f44c1f92022b1a60ecaf112122a4460dc74715a130664848ab312d1303e4848c0e982f24245784c158d561a7a609c71b0e1d304602c80f6838b2a7c40241a5838a06943894c0f86da303209dc47508f604ec28286e6981b2a443a38bb8981710fc22082d8981318fc3df4c0788360fc2589c0f5162603da602c6931425108e21188a898072bac3fd887f17dd30060b68ad297ff00d406a4bfd87020e1457d4bfb88122d5430e81c319c92fe607a8b1501f12fde037807304292fd604985e697e739ac5f8cb531cfe17925f7cbed0949074667c81d119f501ee03d8081042901fe03b807f04292ac638d8ab08f6f33e467d8a8b0f6d2fb63aa875305b50a1e14382de9463008400f80190c9628c2087c021003e043a5efc07717bd2fae54d880484d72bac1358be989562e043e849fb9cb227ec22a43859c260e1470a48cd9bfe23346fe4be78d2620cc41043819c2a384c1c04be59c260c6a5a6ce13169a3852426c84d08892f8e5758be18ff61f5a5efc07f042527ae57789af13d51ef632987bd17bb1e845bd879e822712840a48a72821b271408681130cc101e61088079042d2f6e699876f1a76354210dc57f012e086a1eacc5707a9276636f8b4f13b100be01780ce97b300ec0df819e946312bc518464b848a192a5ebc3930af2159a06fc48d01be12525eacae90e2e1afc3884bd3947e291437a491d95e2163c0f2855e8fa7246448e82da8f7f247432c87d28ed7351c6a4876b0f7e2bf21ccc399054e0b9c5634bd189e20abc17c8bcf806e0cb25e6caeb05b6170433d84a4875f040408183af095d031e06180c70ec612ba39ccd570e7234cc69d4aa39546295416f4bcb825a067a3e0cd470f82352259fc331167e0cba2deca510f4216f44b346b592ee14ea327c4f10c9d04ee09d86b515cd102e2058afa8f131d8c3c482dc97932d3c7694bad95ce05c45d64bc7829e29ca5e2c51509192f0e28a8494978319f433d82da853f0a7c2e34bbf812e02644674bbd8cba258a498c17512612ec6575867d17612eee3ab8bb995662a025dbcb01170d2ec65d88aea976b1ff43cd4bb380a617da5d6cae709f22eb23f2c7e515d52ec63f087d0975f1d345488a80975b01040ca464f85d6)) (q (ReplayFast.packedGroup 6 0x13042ad8ab713ed013e28a8ae915d61fec26a84d7098a08e428a851315de134426c85230e3a0e1c503840107d20cd46b887071abe013c022842b0a2a2ba42898aef173e079c5b18665097627dc6448615156e0b7c16588b70606042429643878a4614542898aef0e3a135c26a84c5047235c426883871afa2e7a1c3c51515d2135c21584d5098a08e46b882e508020fa419a87071abe01142898aef09a213645cf81e716c628a433284bb070e197c55f88411086183416f82db0c9a25a455b85751045042616e810916d1199638b86af0dd508e611c8d7f1b0508e6575851515d21fec26284d70e0e357c0278aeb15e2144c57784d10a4608e45078a071a2e237423b859704de199211cc4d7098a357c022842b15e2145457484d10a4635f44c287170e2208e4377826f18c232824c2c52315e235f428a851315de2ba438e840109ae13541f48335098a1c1c26889849b07148c578851315de21d46be89af0a2a131426b84d11b031c1c2158d5f008a013c577871d15d211dc4c286650e2e09bc38882390ddd35fe28a8ae90ff62baa6bec9cb1241261657784771942128418189850cbd328620084770942328238ec71d15d135ee47689ea91b7015c46d4d7997ee0b6c30583449aef09dc079414b83d6052a018c037006117fe01b880e882309b42088c848bd717fc2f54d758eb212925cfc575173d35ce4cc886913252a7e54f8a9915f935c66af8037098535be16d874b8cae1d2a41cc8010e622dfc25543a5874a20e41b34d69880a16d26b2c56b1045358e41b88389ac325d45944d5f88020cb261bcaf1152230da6adc4af0bed32d6578839319691ebe6a387af1a913566575875717c5355e575874d0fa1353e09888129a9b2a143ec48ef9c2623bc70a4b8b90be2e2a3adc75b1a971b0434f4b0992ea2c2257bc7590fa127a66728af715d1229e64489e90976229a60ac6c118292bde5af8af69a8b18341a24d43920a27da31bc63705b534f63a9875500c62fb434988d19066234269cc6d315e934de513885f14392bde30e8ae5160d1fc66ff8aef1be6381c57b445788ae1fc2396c83312911c96392872d05bd2d0e0968b429a6b20cc4694d319a8e09646a44d2f9366264a68ec12d102525ee578839312f5337e18182de901b05244064c9382722fea11ec285047900ce0198c9299bb0e9441c48eb95d2183c358456991da0b7a2b2caf10ad216142b248518f561ea43d388eb05bd0fd642885da823704841fa8afb02360fa2622c5690ada2bea615c8430b8d2fee2c18a8d08e52c1e6158c4517f50d3666e8c4518560d32368cc4518561b4244dcc2b188a2c1a3bdccdf0ef520e666e88388e47311461587228dcb337444d45f399ba17ca1e2cc4507891b6666e8c4518561b9436c43a5988a30ac1d24829988a30ac41446f1988a30ac3784b5f988a2d7a5abcc4518562d5a5aacc4518562d52204cc4508110d2662283488c3b30ac30e46dd9856311436e485998562162005cc2b00163474698484b99ba30ac62286e51095171666f85c48bb7337c2ed4d2599ba38ca68dcc2b1a3534666158d189a47337471a4d218b0615d43ea45e3944e272c42f85e29a2f1d7c3b080631439345609c857508f9344e27484809a230b9426048bb8c0e22dc45d84bb0c29324e025880e96732bc42b28b390ab927063d489c0807300e46494d0f827215d4239410784ea041c60441418282204a215c40112a90fbe6158cdd188a0fbc41c8ce108552bd666f885315e934362268ace9a17092c6994d099aa6347c4134d079452284a680caf11222237267fcc2b188a2d7c30e8af916a9095612a8afa99fb2ba43078a470e1920ae41583c899ef1d7c4eb8c5a99eb14145094cf395e22a3c61b4cf1947e28520cac503032933b609884b299d7045c05a82dc99d3117c4954143907632aa093c143024e204a671c503065533866fe8b4d1bfd337e7a08ab71e853376714890d1c551ce66a0873899b719840388415083a271266cc153156e29ca12eca2f1431096612e825905b9052e097814a9857343c68887598eb22baa2f0caf10b5a0e4c2f04b2782be2bbc3068c2a88ef11ec593847699af019416e4cd5880232f2667cbc91dcd21de438887705b533362658950979f10345e74a17945e285a665c40d198d24fe0b9893e905b20b4371464f85ba00f43274cc9856615cc23d4cc7807a0cda10bc575042d330e09c8cc2998b10e42ba8a529987099c10c4b4b87da2d2c1f54cc18266067a65fc41b07d132f620d83ec972f31146338add081125964b38b9712c91f4e16d87d3104130ae615848099770e841f24cb9826204921eacc4507a932de51b8e0a996b15cc21c85e116721592529c4f314a532ce1fe83ea9963117c1298360995f04dc1094cad87d20f944d2892312a132ae4cc89509953026404b894a8cbf2bbc1c385c6844f089c32f4ca782ea05dc260441388260fdc1f44ca582e605c42604ca395e2110c48e4ca1994603fc65084ae99472bfc01e866107fe0b72650c66107ff0abc3798b2708f50fd61fa83fe80872b9c01d80430325327e16e82b10a5d324607f8c908d6f384c35b8e14993b0f246a88d669937384c4718e14993310cc2ea4c97825e11ca1e4c6e507910d36372834c8dc71b9437143e18dca0f8243dc6e510f50dde372837687df1b941f743a58dca) (ReplayFast.packedGroup 6 0x2ba43fd88570ea61b043168a5b1175186e33c861a9a3739ac22a4c339496382a354c1ed0d512d661378b448adf013c0f9851315de2bac28b8d1a84e309c42b747a98d7e1ea46ec499f92ea267a423caef09d227c43038480844f089c3ce4285850a0b7a2b8c39316b21744423894303d2079c2448c328ad715c42b547a596e61e926f0c607056d346e42e8a27143a27344e78d1a968705c45a1470f83a61c3a027c04f03e513960f584e488570bcc2154ddf8e8227043be4ddd8b062a342ae4ddb951a2ee26ecc7a516e617e25edcbdb0cbd375e5c48b089bab190c329866e8ba325ec5ad85d09ba72d6c2ae4d9b939a23420fec26703fa03326b8cb0d07cd1b163628ae896c70d2439d486d9c42341240fc3930f230fe41f345d18726174219dc81f16c6354430e80051ae10a6e6cd8e4083e7148c19d81f315de217c5cd41f38a4201f4575833b0a462ba45cd88690f2221b417b8a2718b20a6c20d87bb03e5310e020840101990cee19d8aef15ce01042918b9b0a06310a19dc40115ce0104281833a8ad715ac5b24d658b0a35923e0c9cf0ea61a9435e869e8a9f34246928c87106e1f04416407d89aa153a029c05300f9374668f8d270fd6207a6b6c84310cd348e72d8e6e9a372f046e54cd5886615d448e4cb190de1a2c3584ac78cf6372a371cd1f0de220b468586e28a9f2b9c5638cb1144e2d44291854f142a0bdc42f8cd515dd346655a82c6995726646558b6f129d32c62918ae71ace0bdc2818d7c8dab300c574437f8b0a15ac2af437998da0dfc1bc4251996209441b042559a8e352436a8254958f10cc25f46218c4233e2392ccf90e4a33ea440c6030e1921ee1ce8ac6884f21ec213437786ee109a2e2c37711010fee2e283fa8dcb348c3724d179a46391a682cd231c890e8e1d18d1a86df0dbc68d43e19ada0f8267bcd051a3132b62fa8cac99030e34640413b8b6a04ea437c86f15d51d3e4cc8335134a0faa351c74f0d4533ae13780d0990736bc57547278e4e2baa621c85f1a2d20e641c8aea91a3241c4684c1f99ee2bc2593c15d164d2f9e0b08be6982b004460f4ac982ca310a49ec43102de13cc56747ed84de1fb20a5c441029514062d185008e871d0c60a491599062baa0c7c13d031d10d621a8ac890c3218449e4867922a219a1c7c13d071d02060408cea837f00ec07f81bf00a201f24acc3fd12b110be20a842e9b9f2c342614dcd872632ca6e5c999160935de5b28d7715f537264bb842e9b8f2d9407a4bb381fe2eca6e2c0a105b1370e0f4808d0421370604686a8936b0e4c1fe89b4976b196c5da4dbf8aea15726dec4af01e536ee13787d09b7302840784c0b981600e617a80388c8302443204b5783d607b4586408b8136022a371cb570dc536de174840119aa36d65a88cbe807305b401c4db38cba1e8225ec4bd1ddd36c643a8a1098170e7c2608c0b029536be3fd874109492c8e1c98b2286f30de432547239c9a39521e4c723079136b62ba8c0b0ab936ae4d98d729b5318743f545db8dbe176a1b8c3711a312d4e5a98d189b4f1f5c5ba87d09a4b387c6924da58cda1f5a6d1c2810fad3686578836d186d1dee5e4877a9b3f11342198c369b3b19ec6204d9b9be236226ccc76f1aa1365e200833696470fe41f6478b8de60b721e7c5c5079d176e19e86770b8a1e2c1fd85db06e9252643f887d184d16d623d8b2308e915b62c1857312911406280856d080a09c42da486f97ee21ba318c6070c6136565488af0829705ac0a54d9390ea2e6a393c7fd0e4d36462228ee69b1f302c3664d8d9bd22bbc6ff83671ac515a67098e15190e15a26c5c2e915dd2db66698ae715d2339c0e18ca0969b34945a68b6c9b13381c6844d67973628542828d669b0f141450a4d858af6127423a481f903e092c6a84d7b8aa614e410841f3907627846bd81f312910a6e3fd87911736129414d886d17d9360e0538a72832b2b9c02081949b0304440864d7f89420ebc1b54d6b9ad60f82258ceef09623bc268ac4330cc2345210bc139042d35f60208d5e980721f44c88c029af71a4c50c4d039a06346219dc33b06592e6e50a8b9b142135c65308aa29acf10cc68746218c4233ea68bc2f71abd342670e8d2486770cec195437986f231b2650c73b0c392c860f381e905b109ce139828a897b12f4778421384262c8410a49ef8c3a34a24f6c9ef13da2522614c80118512da630e882696c7207c6a8861d1632075a1e7c3cf157f19dc533c78b0bb51f0e3e18a18940f37cc7034985904e20b2479ce1d1a4a39023f8c7f11a4922de69880051545207e694881e906b0f246948d67103f34cc5ed8d3b1a111abe72a8bf28ccb2a34540465f9ace0f22326c61d1a5234ea045c08b102109a61348c848ab715d409c8503181611ca25fc5031a1d12f625e84bf05b914b657784bb13e20b7c2748b89106a207a1c3cae90ff62b021b5caff0076299c587404f89ae013c2158ae6809f14545748aeb0ff6013a11ccaef11e62682084cd7b15dd013e2898aef009e26bc43a851509a2131426b85231b02135426282390a4614542898aef15d22bac38e804f135e21d426b870709a213645148d7d124227344e78bc10802264c6ba836b12aa0cb44ca899b008a00dc33283870e3a12ec5748b6313ee32245568ab50c2a2adc16f85c905960c0c0848710870f)))) (q (q (ReplayFast.packedGroup 6 0x1d34285407b8c9601ec16e40bd95e21d5c61d40ad85c20db204ec1c905b9015602a835480bb03b402e84310139017602e827900be106c07880a1015a146c0e38c6c815b030461c409d97ae2bc45c48bd715e20aa428d80ed0832017420080ad02a2242434180c3055201743418cb905b2023428d841904f610040a889090b061ecc327809d048e1ddc319826f04c609b42318adf035a2f0c53282cb0b12185c1b08977017a24aa061c0c317861d5c53b40c388c6128422e8633048e193a05ec0c3017902b6076831d015a10c45eb8af100ba0c9419080ed05521a0c65c82d9011a365c3ab8ade815b236c13c805f02a2146c20d80f11ab60d7405080bb18120b640dc8447016602b45e1823302490c664d183188b7b25bc25d85f10c45164e578874d1879071e0a8827900be146c2d285ab083617dc6c482a90206071c69e44c998a62e1a0e3c589190e35dc0e381b8883303bc06581ac86332a24402427b8b2609ec20c41ad82a2124a076c41b17ae2bc45598757121203b43ec8a8d125a13242c18c8f089a2d04157805f0a3606b464687d7095e09bc18c8bf506ba0b2c2de492d97ae03b45788ab30eae24243ec8a8d0b06323c22682af16820aa46868c0913aa275c5e08c8d0fa2023420084af19d513265788ab30eae24243ec86791366196c60c892d141e264a076cbd715e22acc3ab89091bde37d43ec8a8d0a36106c02f84011bf2017c28d8b4115e22acc3ab87d90b062c2c22680ed191a13226fccb4115e22acc3ab87d90b062c2c22680ed035a32343eb864f04de31826fbcda301e11326257825a835b03b414087fb1b1206b42648c8c9beb106c20083e89bdf2f5c5788909161622a43e74a0f941e2c2a6f6c2cb092537ae20083f08e8b19ec3a24aa59db6128c5524d6f890e35ba604c1771811379e3f087d686330c6418d8afe84b70c841928afe84af096c12b82dc9bcb1ccc37a4d658886359249ac1e71269378e54e8af91a05378663b8ddb8fee1f5a5c0c0dd19d50fae0a38bc2870b0e141f546238c461a423cfc79d17021e7a043c1e9010d19ce2c585850ce5376604980d493a30bfc4e84dbd9882264a6dccbed10dd01ee049807a9b2f09bc06644f584c6035a1abc4f906ad104627a8410953b1f1c6818a9d19ed06b60d68dbc9b1303b46de4d69826e18cc05a84789ab703b46ad4d4f82ea079c0a68d4e8b7b12bc16e8b13000619742de897112c93586165896281db032c076835c962b03f458a4d3d828e12845394c958eae23546ed47b3848a1eca643c17702ea36e416c4c6d85523254604c17505b12f5e02e82ff0b5a146c5eb839f194e32525ebc40105fe16b460347b3826e18ca02ec05d0f652e263a687e115bd2dd607e8c0895bf1f445ba87d6912b37f45778899112a384c70a8c871c1623b451b8aa314b735441f049c3889a2842105c20b03f614da4d8c315064e0f9a43dc3d510f5269610f819b0d2526860208401019d1e8632d87a092b309643d1494998ae2e5a474ce210dc922ae3718829115522ee39b8de891571dbc416487b8f8e340a428c98f094920264a48b9a8f7b295458c86208f5323a442847918ff609bc3eb478188020f9a3a7c3f713890cee68f8d3319ee26b419d472b8cb625a2387caef1bfe0d9c6c446c388d61e4231bc6070e561bd22bec9b1156a20243f942fb85f621ea2b8caa3000634c22b7c7e30fad0fee2be8d6886eb0fec1ba456b90d2285228bcaef15d22684303870e89a31b045e044c592d22e244b344898cf236aa0f9c7fb0e821ea2027cae7009e10e42798d0e809f07cc28a804e87d70954416423d91b6130a027c1f309a2013a109c1e517ad01f627c84c4809f07cc2b7823d00fa013c1fe839307ce163c1668bd6809f07cc2b7823d0a22141c573807d009e0fac65284d70912026413381e51686130401a8ad3042600d413386450801084e28b80e3020615ac1f48213080a31b228bc09901a913160208d9689132b9c65288ab0f02099c5a184c1006a2b4c1f480e3019d0fae0f9851315de08f42c7807d15d2013c2f1834e847b15bc02781f300fa1d3c5748ae703e615bc57582670a26013c28b807d047a0ff462c8393012e15e42b883eb05ee250c10a82b90eae0cd46ec87bd108d08f60f9804f047a144c57785e315d108f60f9804f00fa08f426b8de30aea2b9c6528ae915d61fec2898aef1076145c26289c314fa12244d287bb066a1b0c4fb8ab71046079c260803515a6038c57f448995d229f45778ae70082239c0cb84c115be0b84569806100b612043608636847b07cc26b807d03e6145c027856f0a262bbc573834f156e122442f83e510360cd445d8ae915d61fec3ac81e903ce282c16c884702e62b4c35f8061047922ee6ee83e7134a2b9c133883b1602310a3a7c5130a2e2bac3a782f315de2ba457587fb0e821ea4550839311be13a44ac885f15dd1d3e57487fb0e821ea43a783fd0af231641f582b905ee0cd445d472b8e561c324acc84709020cd430387bb056d22ee4c088468e9f2a8446f8ae90ff61d043d48aa115de13a445d82f70e9d22ee57487fb0e821ea457783e507ce0cd44ac88470c7e22ea46fc6431ac11d3e42384810e9e3782361cae90ff6296c361860d1a7918de46f86369bc7144c42f8aee847b08f43d1457198b20c242b84dd995d21fec3ab8a5a9177) (q (ReplayFast.packedGroup 6 0x21cc6cd4dc195e2374c2b046659212272c3324dbf88660ac616e8661056136be0a981510f351c2e030870a9b5b0db45274dab80ba2b9a627c393189d36262578d8905b92dae1798b6a8973092425c853a94b3099c52c49e987aa27a244dc89b160e2b9a643cc8d16821272598c5230a2628424a6cdbf15e108a611482250f3925164a682b506590da62ba836915e1182616d860912890e8e1d18cf906de2d846698cd1166233ea0d6c1ad15cd075e3fe81d68c470ba431147918f222baa563c90b158d26f60f289bc96ab2d5464340ed81da2bc26b2cdad15e1353e4828daa8b6b26bc2da409183d2024266ac7e11b9513262648aea882724142094b999aca2bc2207c44b1a9d0d5e175835684e3103c13845d18ba22bc203ec2f300f913962728af08adf15bc5754b7f9b5e2baa1bfc37f15e128ee57887f517321f52354cb7f15d50e6e1cd86a891730bdc45c42e785ce385a3d2c7a50f451a3e140868e863328ec18c48c3866a230a5f4cbe915d5244e180891295bf2b7c5754c4b83c63702182c3051895112666a8af085f7112417d474b92161d2a20fc407083d383e7078d0a9c8f16b4179881e9c8b007400c809c9c7f008c00f809c9c7b10cc3904e3b8082239a3bdcec70ef538de02280cc98cb1984390408981fa0224587435b98ca2baa064ca2f1429028e064802b0145011e1ad804706a138d609c85030ded23f647e8ae69c671d642c18a6d0ab91b3e55b86ce9c6311543b68e6a97472e8c5784ca18a4628624f4c9e9194138be558838c9c5b38b417b83569c5b21d4577497b95e22c844bd46638afe0aac3314e2b9dee3cb469c4b2b892e2cac249480390060022714c43912f116d619a8b4a85630ac42da4d8182de2b9a06bc0e301ad043657782ff1c51042e0868d8102161982714c51b0381344e20d805f00e122fe07e88be8d7b2bbc5238d128d431af43504b3f89f22cfa244c9050911093e257824f16c92dfe2558b7f09492cb659681ae9c4f0ff465e4e2594522b9c020435395de148402f83531351387e08286949c3b2c7416c4e1b9396341a685cd0b16a53866578891b017a2e7458546a9811e1aa245cc2cb11720d4270bc2c50b7d31761618c5c9c23289c5094e0f9a061ed45a94ca199ca2ba45738cd10f6a3282704c5070a222d925e3c58f178d381636c876d109913be27782dc85470a8c1604e0385ba0abc2974e0195d61d344654dfb807a03fc0674c87990e197a6fcc9af0c2937d658c809c9bdf0aa41a343eb85ba19841f54de3977a03e26e8c9af0b39372e137809704210e0e13c8b1486f701745774379848a091c1bc837b07060b726d1c2dd08be0b0c1a54d9995d223ec16e8147036509060a882790481238e47185c69b13025458745bd85fa16f20dcc145037127f604d89fc9aef13cc64b4d5b951e23545404d41989a2ba2697c7f910061bd2666c6f51999124624881531411198e09c86628b4b16945784d0d84de1f846248ae686a72d1c1a94d0b90aa2ba46738cef1bc5297e6938d4114bd331e13787590fa132e615983b6901b198416e864b1019323e0318d7880ef310c03b89a0990f0f5442a8cef1a0634a436e8d99079131ce2bd8a5298db3be457ac6df15e9314e2d6869c989f0ff46034c3d9452284a61dcaf10aea10cc2ae485790ae234213bc08d04ed307e20e841503792fae6338add16bd1cae218866114a5075e3a084a48123003423280911021073e4d9872a813b33e467d81d715ce1ed457481cf01391a3e32e868f01e12dae1fc8b6a97471d5c3f44b258eae283a570cae704ce2b82579c09704ce31224f9cc5718ce2b74371482b93362faa378c75917c50f261ea885519de340c39d861d1ba2347c37883c91a1620aa37fc0190036007437f48dd8eb2129236bc5f11649185e49f84f909cd16ae52889f280bb0bfc02e45a58b1e14da277c6610586125a24ec137094211d213fcaf1151a30ea036c36d1715017613f806d00be185c5788b7d083603cc07f8071121201743ab80bd15660da454686d709e1104e42e8dca80f71ecc03d43fb89de169413683fa84ff01b430b87cf15e101b6218806c84ef04e45d1406d98a6185c57887570836017c02e851b18da237403684f109ce11dc2d285ab0936128424e83af1aee283c58983f704de2bcc61e406d8836017c57884e3099e11dc24d849f0942127425780f3162609dc13f8c4f00da30245598001183e2f042098cbf080a2712636c61712122bc2629cc530c2e1d5c5784c538c2e2bc44548ab30d3930f6250845f198e198261dc8d50fa927462d689d0987304c43194bd782620b625e1c9051a5d2e266398472953b2a7416c4b87877a0eda54ecb21011529963568dde941f017c6d180f2925b0d5406c83508c2f16b428d84390c2e139c27848c38596230c1a84805895e2bfa376c2671885193e2f9889c8823168420846238802130460346178802329c603425186be0d9412843cb84fe0f2a264c7fd09910d76161835f06b906e60b788fb037116f662582d886331f9c18c44c98eaa1292231ca8b0e7a0b7a12bc7e10d661bb2128c25704a111763218dde888f1fdc37a4143920a2a544b9814288332ac438a4361864e0ca4066432187aa2a7213dc26f0991072638d86ea838f2a4415b41ad92e616f2076cb211b7d030e16182dc80bb0bfc02e40c195e2) (ReplayFast.packedGroup 6 0x204e6348acc88a30ad441d842a827f04a409f84511025398602280410dcd382e25780951849359e32d89b312c5086e09b864b043535463a087dd1d19069e0d3881c9a9b2bbc42e88468cdf190c3d589750cdd142e578836d0a152d360e18ae88e1f1c3c5a68d088967025c2594d2592462bc268ecaf10aea10cc0f285a4996315e42d684430acd20de6848d2519c220da603c401180d31b64168c439c8a1cf445b4b7195d2017c2908b70985305940ae816315d62f045f74c01811a1bb22adc0150ab52ef60f48b210ab70aa42ad4811977a20425b6caeb17da1c9a5aec2f30b5a139a596c4511a3919ae133866a94bb1c745bd8a5c960f2b9c51c85ed0dcd2b8e63d810518f12b6615984f108622e24297845f199525fe730897f1cc52aae57889090b250dce596837293d337fc577889906cd254615782dc926b2f2463647a195661e8247ec40105d232fa46ccaab1a99225e4e586ca9113039c67545df8ec22362086c0fd15c50366577810d05fe106c02f80d90bbd20d602084f908020bcc3b1482395d233943da8e16901f297c6b5476998522ba22b0c56116ba14da2d9c65d0b65111e3d287ff088d141e283851115f51b464f488268d77319c56e86d08d630b0c24f8b2a8d1b112c49a467187fa0f9a2cec5750866208a118c889112e3384705416d9466313a013c02715ce05b40b9867082db2b741188aef004e334c5738c5707aa2d4c41a8aeb16da2c1c52387fb18ce19c40b6859c8d170f5439d467198ae0f545a98aeb106a2db43fd868b15ce1d6456e8cd3160e319c59080011b4e12942bb86710d1207943b48c8a8d172b9c1ea8b531aba197c68f81e504ce349c6998d3b1aa2351c0f88c428b3b167443986ba846336dc6698add07aa2d4c41a895116d9009e1ea80268317196c4dd8694804f2d4c41a80270316319c56e86d083172d4c41a8b6d19a6009c672873b0c3a2b9c118843303161d64393418b83160bd459082ee83172bac0c587fb0eb21ac459084a50b3a1a2c338868d02ce2b6457786fd10e6203a35dc759094a1674508868d052e1aea407c29710391ac63fd80010b3b1d6465884a4891b168c2d48afa831702fc246818b0b5a0044261418b891a16b45308e451d3233e45758b2105c2167457680590316203a2cecaef0c1e1ac41f2c74b00c6167205fc00f002e2c82013cb53106a2db457583e505ee2b9c3fd82310eb21f5c13789431ace285405f81390a0a2c8401388fc87cb2d4c575883516da334c57381c30c3a315c5cb8c0116421fec57383e50eb21c9a1f2c39d08020f941f6826f01ce2682246c30706122c821b8c37115dd0f963ac87d686e3217c423433b80be106c078423195d608c41b8883507aa2db2118ce9b04622c8452380bf05f62bba118ca471d361d6411883d516a63a7441a423195de106c2918b21058a26a46728e9f19a62d846778b21073a00043fd843315ce1d641f28541094a1f5c32d83d51aba15dc24686710e76197c1188c8b0ed20cea74fcc6706922d4c41a8add0da13a766698ae718ae2b74583872718cd3a6e74d805700b22ba45238aee9d372b9c01a880f1d3a291c74d4e9d86022bba74dc371106a0f545b64b7195d205445b84e999a3e07946938d5d1a6634ec32f88b71aa1385e6778d0292a31d644128c6718ae226a41ac1e51aba20d240dc2f110351e9e3ff87a6880725442018e169cdb0084011801d0ae636fa067c0cf0ec639b26b7c3af16251d3e29185150e191016202874e8b3b2bbc4dd859d1add3a5e1ff864a9d2b291c43a8a149d2726bc42189629d070bac7414d55948e364a69fcd3f1aa93a463498c3c9d1f21a4708498593d22612397c9af13ed1ca667c8cfb0e521cbc57e4e8d8fee1f6a66fc73d19bd1fd63ab87f4943328a450c4e8b945228624d4caef058a26a20d3c1a7102d3a2632d89b3055933d622684c719e90156577845f0a4201543004e258a0a38941964e8790ea24ba547ca8f15e1029e053819e832b2b9c09c81949d0b2a1c55487d899db1f8404b8cec9d0713c45764e5d89e22b3a6f2c50509e22862026c04d066525864eb836d0b62258247cc40d008223e2256cab71566208a0a0c5091bc904ae0958140894f110c72e43af875e129c2568b649d03160c529466984de1f8433480cc9cff052424a454f9a12153c70a4e7d95d619e43e74c6d9dce22bc6364e7b8a0e126c5954dd18c5e0ac40108d8890e321c46e84bef8ff62fba71dce3b15cd0d2e010802315de0bac22f82c30a260d2a111c7a304461e6a73cc433138a11e26eac39311e90f0e1fe83c299af270425d8dd505bd02ce0598cd69ceb2bac3fe8de78e82379a66fca8b19be0272739c41d16c939b60ef8067125537466e88aee9cd30b6c42187d29ccf1a4c4904a8f93962a3a732cae9148e1c7272fc4bb108224146fc4cf391aa33ca72ec4f905d62bb269bca471a6d09fe578890904fd395e1848032951f2a3c51d4d378d2634da729c3fd1b110ac631782b09ca30db45784e4f80f21caa725c2f30c2d0fce20a83f3169506ee0dd8135033d239627c80410ec5181657788e50c09392657885730866169270bc94b01320332581c58f0866044a300cb0305b90d162f4860106890d5e02e835715cd375e71f8b1e8a9f34242a788ed1c25374e2d682ff189d372e3298975156624246eb8c189b37))) (q (q (ReplayFast.packedGroup 6 0x244426c8f2d005200ac008800f001a3b6c21884a3115a39343b68e551cde39ac22a8bc91dce133c77c8d39154a3b3c216883d0836363417e83550596219c29580fd01fe198423b831c8a57106c5758af105c230442fb80f30cba0a042958b0b045e2f3231dc4cf086205cc573817715d200a4012802b0022003c170800d15e22444575826f148e2e2c4ea836d13ae19ec5e6841b0d1e18ec70e4b8b95e224446908b8b191a100406748a39be637fc3f88e071c82345c72d88a3084a1db47374c9f991a327a41ccaeb0cf220e25ecccf315e12ede74f8d1f14bd2e7e6f88d0a96b315cc59c45d195e22c842e84ac984ce04e42798aa782de2f62215cae715620b7c2f886ea871302642f3432d96b21f5a0d3c8d71279058657387e10711020e4dd8aa680db2bbc036890910862b22036c90909e20bcc22185ad15de05840b2816708022bac3ab806d0a46291c5ae8ae9194e0db476083e680db2bbc2158aeb0eae100448484f105e6110c2d68aef02c205940b38ec315de21cc179840109e22bbc0b08165010600dc036832c810700042d682f315d6020c3fd875708020e7c6f587d7010e02345c0408388022424278844315de0b6404187fb0eae242400089150fae12942ba8b21173e04c44c48833151a2eda041c3e71aee14f419a8843156634d40d389f7068e0e1c0418ace9d872ba4567836d194e3b041f3442b95ce35b42154ec190862ee456389331bf1101e20383e8824b003c48181248dd337cc3744c0785f205dc60349f993f22bba5adc4f31a1d123e2478b5b092524964928af086bb148402f841b06b9234e010802315de0ba420d8054906320c44694ebf85e61e0275ec4f916b915a62b4836715dd3aee4748eb50dc93ae616e845f195d397e1ea882319a532be2008e5e979f0acc17a8bce926f0b6449b81310ded22463da8b6316d109161228cae911b22344488b009d6f099c0208503019d2d366728b4c9a0b21b46828eb599c2381a74ecab10e252ece20d8bb286bf0d7c74e433186be0abc1984eb3856a32aa758c0cf0cfe00f44a84eaf8a46291c574827902a201441b94e9b86da24ba74bc2470cc23a5a67bc43108ed0806100828a96671d6414084a487ab0f546818cf716661a2a707c3350ac62d441f4420d8cb6383a103c207041a0332749c6291c053a3617a84c118962c321b9c37315d13a2e17a84c10d1116e63a085b893f326bc4fc4a198b5a2862734c45f1cbf00f449543c3812e0f0a72ecda9193a197c712c24b1bcd388e6818af90691265e4cb89929c432da457c882698ab15fc62a49f58a262caa4b2ca3913e9095e12b8ae68d0f12ec4b242fd95de0bf434382d89963163c0f28cb09c1f26ec5c84e0d8d162da23d4c7a91381353657789af1a99379e6998b688f371fec3cd4d5388f22d0423a4abd99922e2455e4d2d9a76296a42bc85705b50d261a48d0319ee2ccc5b14d2b99a22d8a5a6cea119de33dc4118cd316c521ee5738cd10f6a21ea42cc7c713de334c3da8b4d19a1203e42c880e878b3a841e24d059c46341268bce231a2d1b9671186e49497388468b4231949608c2694ca4b1c1928de51b82309a1728dc70643e19aa60f8232fcd530cbd0e8e1d18d2a99ff0e8c696400b8746002a1b7c36f1a5533b61b78d2c91370dbc00547eb91361faa413c89b104d1f1e44d8d2887ab0f543e3485587aa21521a4c3490f8d2b661758ad88c0318045774c0788623972385c2f50e152fbe6f38aea958f21dc73447f997de2baa304cbf70c11121642e8ac682eb1fe43ef87da827f05d409f40c5818a02ec242847a94bb297457448d991b22bc2596c2e9180d26f60b88b2c92332464749459d8b3a2bc2449ca271c491cee1378cec8e13272c74544b98af612e235dc18d1cbd1a2621989bc82d705ac38444d785ee135a320c64115d519be329866e8ac31584578455b8022156a342c89311221b9a30ecc570d0a1d0430e87e115bd187647f861c8d0b35741ea885506de319c7468add1c1e3a6c1bb87411ad6342c67f889b0b72334a30ec3d510aa0dbc5748ce519de383c74d8d5d06ee1d046b585b91a16334c35d873b0c3a2ba43a085b915ce099c5bf86850d12318433786209d5b25c441f8614960b21745824eab89320ada11ec2f30b5a08f267fcce715d2319c56e8cfe9d53160c53b480f90c6203a753c85f125d203e40783769d4b21a450946c9948e1b22751c44d13961bca293c52713aa2f02750c34910a9342e6968d290e712d4e4e587028b8b35742e28ea100163a6c4318d2b1a3e342c57587fd07aa379c5a94d0b98ce0d245a989151a153a861b783d510a93a7e699876f1a7d3a7615787069d37002c69688629d1b319c56e83c49bc70084011801d156e13ba6c0c4310d61086e10d82dc93f701746c04709829a1c223bdcec7113e108c4fd877a89af148c26b8a149aaf197455b84c48c831f846ab4395872a19025b3cb6715cd024600980909b5713cc49f84e6844308844a747b383ca1eca6bbc40105e60fa24bcc9791b5527e60d389f897bf03cc19a8de2974b079c5d2444188822e7a2a8c3ed0aa20fa22a6c54d0aaa0f9a150c2a905411a6e17984c284ef00540068b2104ed02d605a86328c2f2f7c34d8b128bf701442fd404f88722b9c0278d77096e185a731c0ef08e5012e16e84af009617da634c1e514ad) (ReplayFast.packedGroup 6 0x2f6c62b87c6830f36640c382b088bb10cc42f8a2f0aae14947578c6488b732446e844539cd62f245f88ee71d9e3be455285da878b052c23382d884130f1468142039b6a32f20fec9a7132d06f651e8d38818f031c01c8041080234d46ac81fd0b462d442d4868d04ce1bb46308c011bc62bfc16c86810f6208241018901161a16141d782a3037a2a5c16e41fd818e00e402084011a6a356434681fd19c50e2e2f9889e859b09944d041ab99a60f52063c0c715ce06ac3a082cc835735640d58db6859b1f843e88bb1132219ec3498d0683572b9c3f080c715de304c38189cd15421d044e48a290d6606ac3e887d715b626943be8ddf0f0e1e144b884c4850f01143228adb0c71031e06385ad1ab10a1630289f084af0b346ea423d95de26ec2cc412596ce06ac14240c79ab210e406385151c7a049411e8ca708b62b3a11ec1e50479049628a858f02a20b341848307047a13042298124847b145471e858f08c2159a11dcab71ac22caa063c0c70b5a3562063c0c700ba3b2457340c7818e2bc45598aaa818f29945778965018e2b9c51c86b30fc22a8420082f3035618fc22e823b120a26bc143423b9d7e383c4868286818f2b9c35987e10a2a0f2c550840105e628a412b8e6103561b9c22e823d0fc21acc550845d05e610042218741120a26bc41586bb05be27046ef832304761ccc223841115fe0e2c30a810302020ebc06382cb0ce6125a11ecebf1c1e08f44868ca7029a322416f8ab114e206ca4b2ca6515de391c57386b30fc22e4c41d83fd072616d4550890513321d144cf8287960e2b9c51c8c890d260a1c4b24b9395ce1acc3f082f3145239845c947f394921fca22ec18508b93b5633c8b149da72ab44c04ecd91561c3a765c65912c52ff65fe834111dd2bce6fe8e0718ae2bbc579837c9d932e0c6ac40098ffe0022696cd330ede34b25acc87917351906578839316b1149e61b85270c813b0657885751d813b1662b8bea83f707ec6f74ec395ba319c5f58e209d832bc429b820b1bde2c8269bc7e51a6d3af66228e7884e313dc1384eb59346071263acce716a91cf6545873d18e918d64e686349d17292c75a8d169ca7008400f80191ca524d61188d810be624d2093c44b024d39965238b9a849b09346224e2985de119a711c575191a380a3bdc2311b021dea361c6c30ba1378e020840115e207f460082071202157a6c0cdfd15de30cc6c044678082140c1548d5e88a7114c233470f9be6381c3874ddb8aea321a3bdc5f30ef532362ba8c8c99bb22ec66e4dd98fba376a6ebc041080204d406747b99a921ee46a34d978976242a6c0c86d117620a26accaf10e9a2a3a63acc75013922c63f18a251055229645288b1173534e637a8df899c7081c2608dc0968f010420682b311f22d1c6714a658a2a110c532463f8c7e242c4b88dde9a6b272c606490b8c7e242c5944d219782104a532c16f1d7905ee0bd818d14c934162198ca71a0112d624c86530969340628a84f116b933be2608688996b36a40144caf906e3902627ccef1c452f463a68af080d30ba41b28cae809b01a402641b983720b725c1c2ff0b5a38a2361c017002a2c343614b719a12345a0e3c909038d2b8e51386931425062669e84ee82ff06240bf81b6922f0bbc48b43cb8b1610741e54ae1986605da414cdf1105129465de894c91db3a2c261479593de36a23c9c7930f2a258a414cd291a09153e51e8a2314290df66f48c6719a22b9c684854f1c263854571882906fa23b466f485b9bd2319c1a48d051be22b8c3e38bda8bf7007400d84af0bf520c642d8830898f26e43f94049889a131c28286ca805b00b402485f693f72b9c16c893f15c1228e57489fb16e11fc6413882d1bd2358c6eb83ee8c3313c42828a1289c715fc65c44d98a46144c508442b8cc233da1aac9091501029e09980a6868f16b465a417790da0d9a015c7b51aba2454685402984963272007c4e306aa00943f8817302ee2b9c5748bd1001a003c015802515d60d5445184d91a0200a400882e115ce10e42898a2f0aea241457587fb189e106c17e8359125a0b2c30c8347064612bc57f83cd1b820ae43ac8d67170629421a3c4bb02f205f4215813d063a0d1a30ccaeb0ff618544c684ab0ff2237430c8c3b01320f346cb47f1880210e42ba8c870fe124d672c889f1cde108c61689349a17347c72e4d01887215d44828ae90ff60e1c73289af0a2627dc25d8ab70572378c30a83cd05962bfc05584ae89b305cc0bb8aeb15d22b9c1aa8aef070e217421c8575120a26bc2678a7d148e0dc44fb8303095a0ae437883cd04de1362679ca471a992f461aa88a30872173a5c5cae70f6a3574668891513e5228e0bb8ae906aa00946ac826f08aa15d421c840109e213666fd84d890cf162c2c28afa8fe32bfc5e884ae86ab05dc5748af106aa356236bc2cb0b8d18ee5738a39169e2ac436b82de8a57144c6c0435595d60d543ab8af086ab34042958aef06aa00941378455118203fc2bf8431099e327a295caf102e62b9c0bb8aeb15d2009401582e118e219ec278843104de2bc4523836d171513666468e0288ab03f46ec43559aba2bac0b98ae70fc2347c0bb8cd116c2208c6938ae90f6a33943458e5d15e220944f98df30c7637fc7038ced14be35ac69487f11a2e38e47208e5b101e08c475d8ec71146)) (q (ReplayFast.packedGroup 6 0x155c5218141120a26bc6b9867d15ce28bc3a283fd1b3e1f841268df91086348456a86a70dce01141e18aff040a03fc0828b3d0646335a2f6c8ad1c82117472a83751a3617b2356c44d08662c2a0d9c735036500ae6ae823b005631d233bcaf91c2d181630280f88ce700f41b2832a8c7f36743df8c408c7310cc330852f0e421414292420986922be41044187886615cc73681868c0b0a043eb414195ce06b4356814116cd17b64ec83ca8bb7128c2dc45a19d9e16822e7cdfd15de226445d8a36885b39ac2164445888a3ba22dccbc9115d16865e48ee88b33396c73845699cb222822b3c89b10c914a644d88628017002c43144ad9e5a22d2230cf2d10a50fd679683f488bb3cbc45a43cf9e5e214a1e5cf2f07e90f165288af087231d046ec435d8b520f2a1a3c2e906b90d0e2188e8284e31684138433d8722245a18ec34715e10c462dc8aea827f079c09f42cd84761faa143c1e7137909360be86ba84832b846c0423b87aa1f1a0f6c23b0929071624a8ea91aa5052e5a38ae68013002460e4145945e1f8475a413b8fc628ac0e24009801223fa05fc10b059a2712004ce75018e02fc200813b0012052c02085030072302c2948e8d0ec616a41e283ed03da028455d84150bf60b740a284330b1e09043148983049905ee0288bde80132b9c3f0813b017e18746f480c708921d3400485ad16a21f5c78084330aea321c6ae8c671d4233441a48ced1b6e2b747638c570f8e1ce46b58a371aba11244848aef18ce39dc5f18ab30f32339c0bd8401012e0cf465c417b9c7217cc7508cd1069233b456e87c70e7235ac2518edb15ce37f4577876d1c9a131444e89770f6e108c5188b55115a1adc6f88d811c0e39646848310801304ec0f280c7086635746338ea119a20d246768add18ae1f1c39c8d6b15ce11243f0874d0b2e02fc54889090aea36dc577861d080237a43b68dd917c612b460680090f32339c26289d713aa25cc4b787b713be1b7418e817b050e174a19ec97709890c762518edb1d8e39dc7268a37067a38e42f9889d084622b41a18f011b6e37f4577831d0052372c6f88d810ad2381c72c8d091cde0f3a19ec58f086631645ab8dd4827704ec01c80c70a060104200843304ce04e4346855b191a043437982d9011a199a08bc5750566025c37b8cc9171232e4102811718c2199a09dc0bf1bd236dc6fe8c671d4233441a48ced1d3e2b7462b87c71a5a32dc30e8a3715ce1f843a08d3315de1db473b80c71d8e3b6c21984a308ba16b42d18b510b521f447808d5d17c62f6c6738df11d76381c1be8e8b113e108c4568575067a031c25187e108021db473b8ec70566025c65c89771c9a39647378c2d17923b9c77c8af51e5e242455984c50cba1964607819b0276042c6b780d1082a118219ece391c82396c7378c2d17923b9c77c86df067a0dd45338677154a3b3c5f88e6b1c9a395222ec0c709463b6c05f8de91b6e37f46338ea119a20d246768e9f15ba315c3e38d2d196e187451b8ae70fc21d046998aef0eda39dc76383431c9a3c042b38575086636dc5778401072631646e6809708ba0bd41778cb912122c844bb8dd51aae1614043893709f613fc1898e7315fd159e71c85f3113a108c4568d5d17c62f6c42d8ce71be239647038e6f06fa0f3a230c26313890f3e6168e41179239547738e6b1df22fc436f8ecf067a2a941e7445d98b2114e17a86c2817f02fc13c84330b1e114c5d98b150311114e05f84610ace166447f874d086616b4577885f0fc228bc28c8a4f08ba165c292881314de03f439082cb08a5166622480be8acf118405f814b0a5300e44764461817e163c219815115ce28bc577885f0a4a037c39084a1095e14a416585670b5a293c23084488acf02fc573856715de1d342c7843302a228bc42f852501be1c8425084af0a520b2c3f085971566114a2b3c4330b9d11863f0874d0b2e29bc229c90904f22f7c028866116ea0cd43cc8b908687341475f431d8866173a188ce411cde39546168452831314840c440bf91fe0c4418e8039098202fc0b5431d9b6e2bbc517885f018e0c446828a151486153c47b8f01121a0e4c5a88e4d06861f8430e874115ba319c73b8d5d0fa2376423086f51e5e298c6b689d716522b6c3bc86e68623031c2198401037e319c7508cd1069233b474f80c709463b6c6db8aef145e10cc1a187e10c3a1cdc6fe889910be10043a08add0eda39dc7638e4d062216b42d185a917de3c042a7858d1aba37643ff8ce71ad61bd418e8e390ae60acc04b8c5719721f1c5ed8c3311d2227421188ad0b32242455984c50cb2303c2f686e7027604f42b345999d420d246768e9f1ad6315c3e38bdb186615cc64384a31db634cc73b8ec71e5e2bd477c8ee7179230b47378e5914961c3c4558cf919f639140e881cd0416219c1dc83bb01390c765f787ff06862bbc42f854f0e82376437a8c671d4233441a48ced1d3e35746b58f011c9a031c2518edb145e10cc3f0861d15ba1db4763857518ae1f1c5ed89351e5e24245598a63098a196460785ed0dce04f43bc8d530ace2ca2188c43308021e044d88311062e031c2ba8c8708ee127c40241bf8a06010425f8267027215d418e810d08f206fc330420b8abe082c0fb88bf1679159e1d78c9908cf0ca457f44619c723a843b68cd1069233b474f8d6b0ef6) (ReplayFast.packedGroup 6 0x192601c8bbc8c7307fc59746058a060ffa284c5090de917ee49988208be70a8c16c43f987f211ac1f645578b5a10e459c42cd90aa347c1b78cd107aa297c6938ae70aae296c39e810f059917b616d8bed0d821e922ecc91b1566073a1a9c4f10855030e6d18aee80e32bbc02f835300e2030a2ddc5bb1845174e68f8cd107aa349c57382cd0812327458c8d1f1cba32742d9ca550e7915963ab87268aaf347c6d4844680e711ac271406f921e03dc039806f041d14d64a881370ee2354a299c1391c9d01960328192848b15fc24e83b30489149e09884c08a1f176457843db99ca0f6c57444718afe11c227eca21147e15aa254c85f1cc9114e52e89f6888f296c71283e0888b297416f43db95ce33443da8e0c87871c3c72043bd95d2291c52e43b995e2114c40f41bf9df206fa1b9ced10889082e5148a1c83f707ec1058cb515ca0b32142cdfd15de33741f7420b805207ea102c76d17e507ee6998d3b193a1ef472e41f790aa397a0ebcaf1156624243ec41bf8b7238aa0dbcaef13760a120d7c3651995061e4e58c3c8303319c56e82cc82ff2acc765416b98362bc204ec3f506e901d667c8cfb03a202740e68074828b2bfc5fa8b76828319dc1ea41179e021b7a075c00915d5039677c86d2818f241457e86f5155a073a05fc7a913d5025648289f880eb0ee41de8afa805720f421640098e8200243a280c7005624146cf8c1d00ea19f460785ad11b6341404a894d0e8a19f46078c1d0a6607ec07640958e8a19f46078ec081131ffc68c40758d723402026caf115522aaa015c009005619e40eb402b809a00ac689874100ea2b9c07e841b162601bc587840080eb1f841be402b818e00ac60e85010012241402680fd1b3e01d400489050056367c60e80c7080206fa03ace290802140c4d0803901122c3c13282d900de04bc0a6816b1626105420e8e79188a14cc4c1402b80122b9c01589050a4e2bc2015c009009a03f4015809f04f203d41eb83dd0d1100ae063800918ce3a8456e8c57041233b4668823b0e722b9c3f085291bfa013407e8ec71a5a1d0421385cf06fa02fc6f48cb701d6015c07e8aef120a26bc05f84011bd22b9c010824d19be39343a287411a66367c2518edb15ba315c6338cd1047625246fe8f010eda00ac5d881171be2303c7458ebb113e039471c85730726025465c897700ea185407a82cb07ba1b344bd40eb818e002402680fd15de2b9c3a080bf080239343f0837d18ce3a8456e8c57041233b4668823b0e7214a469684270b9e1d142518edb1bfa3c043b68ec701e603e41eb807500de035471c85f3113a0396573876d1762303c10240d58ae632e205fc74515ce1f845778875135e0c0c48281450aae104c5178a430cfa05046d686151086231456a85350ba6024c02280d501a607dc1e983cd1875013660e88ff00121f8405f804d120a367c3a0837d0a42017c063841b122a082a06ec5031d2502fe063804d15de03942818009120a367c05f80511c4502fe00489050fc21d041be80c7122a2fa44c485010a061d1433e8c0f1b3e037420080c70a0201042818009120a0f6c20a841d1afa1d8c05f82b511f624540db817f0302354c322856c81bb05fc06e80f30a1e147c08081031d790396004890510ea153c0638d9f009a28bc2c681450aae149452180eb00a2061c33080e481d7002443a8a2f0a4a031c28087e10e821d145f4867d181e24146cf80dc81cb24142ba8139072211d437a8eb281bb0df4072820b07ae0f7406e80eb0aca268460f818109f9039628186051bee03fc072837302fe06ba1bec2810fad082e281837302fe03cc0a386f3095106be0a3878a831315cc5d3404d809a00244828d9f03122c0c62e8bb305b906260d7800915ce1f84026805f0e8224146cf841b141e37dc07f865d03122adc1a982cb172226345f441af95ce013420d800910ea153c4d787e10e8214844828d9f00be283c6fb80ff0cba06243308ab712c625a416588c712de124c50a81531b5e28b43d38446822f33445738d5d122a00ac6738ecc809b0134573857500121d144828d9f15de21d42a789af022e19f46078448822f1d042c787e1120a249c4c98d5115ee1ffc3cc899b0abe1bd460c404d80121d140d7867d181e045c0268e3918ce3a84668834919da2b745778c5704761ce42948d2d084e173c2f980c709463b6c6fe8f010eda3b1c726889d040b319c7508cd1069233b439c8d2d1bd232dc6998ae71aba24545ed885b19ce37c44ff8e07084a0df42f641af8e822b9c3f087d0822f01340048aef120a2b9c3f08a2f028a155c5218141195620bc69086a70dce223a026c00915de0ff4063857310ea2b9c08b827902a216cc159863900a203fc01e85f707b619240268e95035d045e726876d1bfa2b746688c6700122bbc62b823b1d420d2467687391a5a08146f48cb70a52109c2e780c715ce24146cf8573190e1adc474889d0e8a0f0c33e8c0f1a660e4c1fe84a31db63c047638d5d122a2f6c6738df115e6292c4ff8425115a11741ba83cb0dbe3be46678d1b1caa390c6b188ab012e045c2718cf919f639140e8809d09fe073410583b910cd06be29281ae8b67163c0a88009120a367c43a8ae70fc228bc0a285570a4a290c409849502820b2c33085b30bf50f0e3a087e10fa10816063857300122b9c3f08a2f028a))))) (q (q (q (ReplayFast.packedGroup 6 0x16b434440338066023c3ac8e48811f023c090803315e2023c1cc8aeb073610343f088cb0f920a0476a82ec82432d1c573403395222bac3a6808f024e00cc0478121168e2b9a093ca3b0df6052a090caeb081a002457482b31c022e3437d8187050219ec76a8b03086615cc3a48672806704840198aeb15ce1f84093812115e2023c57381490eb239220a4caeb0a260bac20688cb05023b544c241278e821f22090c08f168e2bac3a6808f0a260bac2068ae7171a38041408ed5035e261439a408f8312166c47c808f15e22d5c724403395e20e6c27284430b1e103401982f105f212dc26984e11206053c09385a501be12bc1da8b0e80672bc41cd84e50b4e110c2c78271008210345d088e5167e0a9c1d883ad076624fc2b08903006603345878d8904ca040c1d78149092a0484283824f0a7513965788443167213941d884b71741166e0c4804116d50626575800915d22b9c3f08aef081a166c0c48d1d15d62b9c3a68b8d176219ec658850a83133a1c41c844d1d2a141437d8af11c92163c3ac85d70fae0a041f183dd16ea062237dcaeb124a2e322cdcaeb00122ba45778d550b362b9c5758aef0e9a2e345a98911176219ec6588bd885db2c0c724845f03d6240c1768b1a830f2bac3a68e01171a1c240c386fb13a636722cdcaf10886163c2d6834e811f2bac0048ae915de35545778aeb00122ba43a6840d1d2a3a1c28289d513ae2f3c5e087c9171a09bc3348ae71bf622fc0478e290b35276650389c986ce23ca4e0c323019d21c6327886d10e126f625d82df16520014257838880ef01dc4dc416d873605b24dcc40100820ba467445819922394c2b982b088b72bbc42f8a471236270c2c0845a9363266448d8bc116092696351836d108621cc410499f82260ba403489351d72148c6c3835e932f0cd44d78d76928f0fd4251882a908f128473f441f92122a4457788df09d2211c24086070c1a071c6cb82db1a22107a403c64312ea251a25ac7ab096a237a0bcc99702f2201a4cbccf315dd254608c8afa835f144c175843109e20acc56c81af0b0625424c2c58f0866044c7348934930731ac1548c14826b04d42508d83032522be327882910e3108c4ff8870840f37ec10380dc90e330b404ecedb0946027242dcb7110b622ec457484190e22bba14fc29f15dd02fe57780bf13810a7e420829e913b011461a481b98d60aa440d489195ce334444846738ce6380a28bcae915de291c3628b7b0a2d18ae4d78d428933190c24c456d886618a431582b50ad9201e4828999086622723bcc50506bd0d9628180ff0ef212ba029c0ff007a0d9402946e395d2201c5ea86e292e32b044fb4789896e1e2238fc71f0e2125961a5869692a3165449a4937945e10cc49b8a1483932b9c2f8871b13b607224a2cb63005124de2918935822613ba493c0ff01fa0ac20e4c1c915cd1ca63108ed30e51249633d867d06d9245e6338b4d19ca2ba45f586f715ca19320e4c5f10391227644e82b6921f30b4486c76d1a4523b616285bc91d3299457344998b1e12644a548c589761b42095c43b127e04aa45ecdfd18661ef22cccc9d188600a2072cc6301c9002e005814119fd0e1641b8cfe87032dc41c0838480531e540148de70cbd0e165b88385111d081671c83c31caa166410288a091771db44ff48a1985a22821f2c3e515dd22d64ff88ae9143179442b47bd9bfa2bbc3de87c111762a4a447cdfd15de281c44745a18b72168445048af884630b404e48a188ba20ac1e5837490a7358c3a2456996e215a421188ad0eda214a44fc6e9195d1ce63b68738813b333c2dc809c913b163c24c489b8b42176c22e889b06e90f0e6fe83c2813b12b4415809c91370f2c251882a8f8725cc4b78bd30f85223e5b888bb0f6122063a288bb0f51219647988bb195d218e34987228da73bdc369485b9c9a1b9242cc449176d1c8e5f6872290af3644459845d06ea0f2c251882a90a727fc22e8c2d10a60dd20fdcd1f03f6174a429cccf10560f2a234c4691bad213e00f8e0a802b004400a8d8e8acb1594575414190aa05040fb4837969a3a8462741179df6045a369cefb0da5118677c8460879f3be41e7482b9df2045a40fced11dc5204e76788bc8fd737cc69447e99e022afa22ecf0108b912b678084ac8f8f3c04427456991d215a2372c6e50ad11f06474889c8f7b1b9444e47398dca227a11dc23b0e711ede4f787388f6320dc68b47a9906e390a3a2cd091c850e9613787d0850b0e9414241fb8f5207ea0e1c7a903851b4659487448aaf155c578451f9c421b421c8c39115d50d7628f835c8f53082442c47a7884e173a3d2cd6b101e173a3c5ca8315522a023c3ca450af9123649f84a683a333e467d81d1039a12323c2cd1f021e2c644c2477d920a32ea396caa10e591c8e39182da8ef724244e58a8d17751de61578d148ee33a1457847499bca186437d874918811d1e5788a910e8e075a3a2c9451295082610481f68e6b2bc44e58909124902264dc80888e67272c74741c39a16070c2e947238d82184a387caf10fd22e743ec46f7847634ea371c88109751b7e0e18ae68dbb1db45f946c38866163c26f8eaa8d77194c3d58bdc8d73273c50946b38e461662353c7c110ad19de02e8cd28b672c642d945359a3e3344699882715ce31b43714079827215d403c8535097d) (q (ReplayFast.packedGroup 6 0x1dc3a087d71ba605ac1378c9107fa22fc0198ae9063a2bac3a084a50cf623243eb87e30fba2144221858f15de26bc42e806d179a15cc2798661056223546ad86ab0f16124455785af0dad05ae575800900662b9c03b87e10fae1d640b58ae902c2266457385ad0d8628bc0e4416b80ee374c0b5414b940e052a0b5c03315d600245748ae70fc21f5c3ac816102f22bac57387e102d61f5a0bcc5ad02f105ae3a6831c82af0904670886c82972dc41b341358f820d9a084cce511222ba2069ce49149a240a03bc0770a26110c2c78aeb00122ba4400828108362ecc5ba893480ef00cc577885d15d600245748a7d00ee266424284130cfa1124047cd6d0d46071a03bc5ad0886163c1094053879e29ac0294033811e2bac0048ae90066034c578874d12461fec18887d715ce09bc020850300ee164c6cf8ab70269034e019839307422d44200808f15d6002457488fd0e821fec48a87e51852320c3eb8ae7131209bc02081570c8a1cb4613408f811e00cc578892315e22a440b5408f8066023c1c9876d1c7239342008e771db62b740c8814b15d600245748aef148e37f430e8de919ca35743a087fb0622369466981ab18ae03fc08280fd0d1633fc3378c9b0c4222643db864f1ad632dc43689ff01a6155429e877b01b9034e4508bf31caa23cc5498b5518ce23ac2bb80d2811f06440a5804115d600245748aef148e21d46aa8e9513861414047819102121122047c7410ff60e443f2879118521f5c3f181a1011d06460c88c1c834309bc020803315d6343446083ab124d0646575800915d21fec3a0814b09f2010401983110fae09bc2008ca5106a1eb20c4c3cf00a71b4c02941878e822f820a5caeb00122ba41888ae68293346c7268e54817f1d3c4df4033806602fc20082e9197902fe575874100122ba43f28c290a162bac0048ae90066245457380410e821e443fd86a907221f9461487d70fc602fc0a4814b120a055e28180410802262403b86450ad9052e3a18aa110121a4c6138191148a20cc3e1840282932bac0048ae9122a2b9c5a38032817f0484019c03305ee0bcc05f840115de2bac0048ae90ff61d0460e843317de1f5c2e68ae704de1414020868103be388a05fc03305e60bdc575800915d23994577408f95de2ba45238db10ff626bc04486c5120a052405f85ed052a210c20185c716de2a6415d894e8067023c0c4808f029600cc575800915d21d0c2008e771db637f457787fb0e821dbc699861d1bd233946ae8add0f0239341f68b7f06220e443eb8e650ac607cc0448a8f02ae334c0d58c570fc619b433481a10b4633fc0738101020a026474f8c67122e2ff46b58895193a32dc5498b710dca1db469a88a713fe22845308bf31156061a0c4c40115d6002457487fb0e821e041f683110fae055c20a8ae704de19b402085031afa033c234810103261d1c0ea85a31d79061e4298e5482972bac75f85ad1ab1023e0a5840115d61d040048ae90fca30a448a8ae711f2142c219850300821fec3eb826f0532077c06780dd0646160c047414b95d60024574874118521f945778d9b184d052657487fb03e618dc25d412f8082100413384bf0aea043457f8193055e02cc23c403380663072093c64f1169034e5778a470c1e0f92019c1490066034c68e403380660524200812707ce052c68e40d3824e0bdc57580331b6e2bbc0048ae9125e140c7468e65025e3a8c22585d50a02242454880410b1e100463485a907b214e43148c9708f212bc15a830b1342034c1328099138a37244a5414b80822bac0048ae91b6e10043a6854d0a72140c3b1814b15d600245748aef0a0635f415a80410e9a0d6c40189091522225c4e58a250f8623e41338402829718a4257866d0ff61f5a0a4caeb00122ba41888ae6824f00cc20082f307ce049c2d68af115222bac3a684d509b6242453b88471d6d049e2d68af115d61d340048ae915ce1f845f140a19c9a1db4718883d085a226a018c00f0061014e1e5837480673474019805305d22bac0048ae910721d345488905014216546cf81130a06010419884af15d6100420d89b91b4a0a045ba40a195d62a443a6859515ce1bec7008b8d186e0a042198ed51322267a029c03300a604845784053824e2bac0048ae9107200cc3a68a910b2a10c40eb852b022612bc17383050a260bac2d6848d1206028456289fd17f20b744c2827d04ea014c0ee840a824f00cc093812115e1049e5758ae7120a00cc37d8c37024316b4596403380663474084caeb00122ba45778d551d0e11343a686fb13aa275c2008ae7178201046dd81df040d023e57789af120a21d4523832f0472042425d82df0c861b42019cd1d05e6023c0198121008210044358b43189627ea090ca9115d624443a686fb0fa900ce1798aeb00122ba43a68911024200cc04784f900822a4457789af02922bbc4d785ad09f22bac0048ae9148e24442188041006619ec33e887508022554472832f024e0ad425781090472269431484bb05be14fc24c4149880236ec19780cd01321b4443a8239138212ea093caef10ea2bac33e867b135e13e40208911152200245748955065e2c3c15a8239013226944624121811e2bbc0198aeb00122ba44e58a4710ea287450f874d06b622c44888a9110061e2c2288ccc811f2bac488874d15ce2e345d8867b1b42) (ReplayFast.packedGroup 6 0x22c52b89430242321c1c788db16420aa41608def095e07d4207404395ce099c529813909e618a40ac8c93093612bc1b583d1078e0fdc49e80a90a92219c2998633016e010c07940a995d62ba43fd87d700962b9c05a85ad14ae079c4fd800101762f045e28d4b19021e8c130828f0151103e0fc85e681172bac4c8898d088e1524575867b0cfa0db4025875715660eac2ba898d088601742078aef00da2f0435084f113ee35a40018e0311b6022c16c80c51035111e1c78120887f2bc44e582c887572a3455983aa883f319c56e820888171ddc10785830eb21f6212bccb704ad10164b5896905962adc33084330c210ffe28283fe88071b2c3308505145211dc15743f18a421ac21afc505145e0d7a17dc909097627dc262833505f50f9648d8af087bb13c470143d98f6a2ba21dac6bf0c3e1e721d9cac118fa18aa1d8c9b30c06196c34a43ad95d21fec32c85b70c5902fe57482df1562181c05f838c87571d5c56b427d9a3e09f21cdc9870c11032651780c914c62f4c59443919376362c59d435f85d20d7a114c43905fe25e457540cf806e033a113c2290efa194c113438f95de145c17c42a185de10fc15043598f2a084a198cab71566167218ec0b1026e354a185c5fd1d210bee32e86530c4e03d217ccae90ff62b0455989f685db2ba42ce8ab70ff62b0422942eb95d2291c5608a5d0e5d0b4e00186ff15821cba168ca49156a131a070c401006e17fc0708afe85932bc45598ba2856f0adc57842bb94be1e9215bcab30fe90ac657887571566244438742ab98520db2153c26f17c502a61c784570fd9029605480a5041d0a6633d867d06da1d5c559869c84f7252468f8d5d13e620b46738b6917c609ec699429586922ba467287b5128909f610986df088d09de1378596805f0064577845f007a1004017835884eb2bac3fd84a484e31f6c3fb84ca84cb0dbc52f8d3f1bea385a12bce3910e1093e6c888b3095a251c1ba423994aa1c92115c7b914aa22dc27485f10e3618c2109cd1f14b616cc223420782162bfa0f5cc7717d106861ea89ad0c9a347c0d0868a83bf159c294876f1a3e0dba033c9a103be019a0eec05d19c9019657382670076019457f41d595d61f9c5f141c9812603f406841c798c20d4a0d7c511086206bc6bf8c731c1106be2188d7f161e3a04580419795ce099c02084f91c76202c3c4819683570ff406841a595ba2e5c63381fb16aa06860048ce4832322343764179990e033c01e816a82db3784575416b923e388a05ac57504ed02c605880b481d703ac1888ae882b333140778b5a801300245754123824605644a8416188722532083c5750aad014e667805281a700cc5758aef00122ba42f1843900da1d3442f8a7d148e16b4083803315d62bbc0048ae90bc6034c0b085ad0d122d0c662826719de329401a8e5708aa1982083c1f30ff62acc18887d713022b9c137837109e6023c19a81c7083e0c243dd40d3809600cc0368aef10be2bac0048ae914fa291c2d681070096163c0694107838e107c4848a9109762e1418488df195a0cd41b840d3887216b412b8c5880ef2b9c13380411281012e0258aeb00122ba448a8ae70ff61d0401980d300ee2bac0048ae9122a2b9c17f85130b5a110c18284f309ce05c431140d389fa21a461487870f221f5c42887e507222b8c21980d31ca632442b980dc81a71f8c3fd86f5195620bc2f687650ece2ca2047cc91011d01de575800915d2012c0198aef15d61fec3a08a4707221f5c35487e300ed023e317857302d901de33e867b15de26bc42e81f30e8235342be86bb0ca61eac5568c8b0b5e30aa025c44900ee2bac2c7800915d200cc0bc8ae7011e2c0c3a6835b1522012c2198905133204ec41c84fd08362ecc28080d315d6002457488391766106c3a6835b152224140198999027621a427e867b0cfa26341b681a11d4a2ebc26c82d106720b4c4b784ef199a3b54083882f110e0a0413e89c50d46206466c81a5056d034e6b986a9134e13341408d2f06822c54655890b126a198415a81a10a1a14745e382fb05c237146e3408f95d60024574803300ee21a45778485082619f474d8448809706440258aef1606163c2b98aeb00122ba441c808f17660f8c0d5839315d60024574807710722ecc20d8573006610cc4348179126e14dc069816a835705b457341a195d61d341b6835b0b3e2eba0b5cb331629012e575800915d200cc03b84330b1a26bc047816b07262b9c1ee83e300950646575803300ee002457488691c2218d44e78bc116fd034e575800915d201dc41c8bb30ae600cc434867b0cfa2b8c581858f01a605b402c8ae70bee03f449b404b80ee2bac0048ae9006621a42e685051cca10cc2b988391ca639247368629124e012c2fb890300c20aac164417990d21bec527416d9ca636fa0b5caeb00122ba401987330e9a21a42f78ea70b9a2b9c4eb89d50a0a2f046dd8580811f10cc320839307fa2bac0048ae900ee00cc434874d0e66163c21988f503d605b457785ef1d4e173457389d713aa29bc2828bc1198e116a03bc08f0a26163c0b584f3087201dc575800915d216b417f841b16922bb441c8171194a1aa45d983f1126a3b54083840513ea29cc476822b1575023e0198aeb02f22bbc4d7885d120a26640048ae914fa35cc242867d011e11220bccaeb0012))) (q (q (ReplayFast.packedGroup 6 0x53c2d68159009626444c6858302b60b2c41f84430a26328c1a8804700b21fec1538b2101da282c1e68ab1039232040a986010162124a018c03100022bbc20d85ad0096263c4c482cb05262c04221851306a2016459080ed079a1304055834b025100c64108be70aea2eac09080310a4d05a65778aeb131e19ec33e80d7024202a45738aef15d6263c33d867d01ae01745748bc105ca13045778723006104a625782a701a102ae2898443015604a432a85310c65056e2fd896c829f263c575867b0cfa035c0ad814f0cca05a44c78aeb0cf619f41b68a81131a06bc0ac8aeb131e19ec33e80d706da056c0a78665001e110c2d6898d01522b9c6e586a112fa13c456783bc835f2f045638843126625b20b4caef0061056e4c7839d0085053e4c78aeb0cf619f406b844306da2a042c1815900962644590815b07ae151c26082e5178201b409885130c662eac56387d3059621145bc804702a61c040a7849f12b1056e4c7804282b3263c575867b0cfa035c18483df060e0f8c26e804301d9035e6108af0816f37ec64383dc81532bac01dc1af15e200ec2d683cd016e0e741eb81d90152160c0b4865d05e6019c574865b02b2018406b82e1060a2bbc52388410759035e0d78af10152160c01d839d0b5a110c1cf84c116420a1c2af848b1c9500d60b9803501ae2b4a0accaf1088616b409980f701e22c8408081030abe0dfc283815b09da139a01dc1af15e210e40d78af102d21974043803b0152160c2d68ddd16721b3c7198159035e2bc40f381d905e6019c5748001164216f45698aef00c2291c420415980ce2ba43fd820f00ce2ba4360806715d21fec11187a302c6057c0d78af10fae02a401d8a9b152a012c0ac420f978212920ecc0a900762a6c54a8583035e2bc402585ad02d219740338ae902e63294043893f089e30c40008b390d9e38cc3fd8c4d0fca1f5c33d8bc10d821e8c11181598d260a3450487230d4a1fb43f783970f8a07c4376403b835e2bc42d68439007605cc65283c4807706bc578804b0872056417985ad00ce13cc09c8cc50152160c133890502d2139c11083cd073a00ec1128c5e815306bc578804b04ce16b4482816905e6019c10c8cc509e610e41308219035e2bc4025843916b60ad42ba80a90b5a019c5748139016a099c482816902e6329449f8d65167200043318e290eb2233c5df87e50ff6076410785ed065a0962130c4e704420f341ce803b00f2089602580b515d2079c2de89fb0ff62dcc1758aee844311fc1a7421988a20bcc10c8451120a2efc376421989f21004020832f120a06bc578826700821004086816900ce2ba40f18aef10ea2bbc4d786ed195208944ae88e283c716b40908ca5094d06e61238093081500ee01d80ff15fd06be0338ae9120a06bc5598ba30eae1f9415541af82d20bcc0338ae90b5a06bc1e6839d073e155405b87570cb21f9464a8cc51b5602ec1b541af920a019c57487570ff6010c25241a788023ada0cbc13918a905a60b48af10eae019c57487fb032e2634252419782d22bc448d82c91566258c14b806715d21d5c4eb8bc104e905c62008b811bd505a60cb817102e6019c574804b0b5a02d449f8001034e31c45e08cef02d1069e0cb804b016a24fc0008439194a019c57487fb0b5a2534083834f0eb22adc25284d10f3505a63608168832f012c13385ad05e6069c0dc8267035e1004020810d0802019c57487fb0b5a129c5778c291b36232469b8c010d261c8c0cb41b9998a13cc2ba80b5027210e405484e703c60f341ce81b9006a067c08680b315fd078e21c85ad08fe0d3a0dcc4390aea13cc09c82d91642120a0d7c1a70b5a1d645cc844309f21004020841116ba382457f41a7834e246c4e58a8d1775069e48d875700ce2ba42d682f309e6140421c84e71a1e09d415a8989035e10020b4c75715661e6a099c17315a503661b4872a816f13dc134406780ce2bc4532406f84ce05bc41a84f9080201046308dfb11f6330416e406780ce19f433d891b001201bc5c1836d161501be03785ad00da02d45e082e5034d01be48d836d1615019e05b80670eae2acc00482670ef604e42798369154e104c577841b00be01bc39540b7816e1d5c3fe87a100ce2acc48d843106d2036470c85ad170638b457789990c350366004826709e604e455384310cf202a412c88dd0c65019e27c82f308020104197883504ce05bc08688fb033e04cc03340b7837204e413384f3154e02dc06c81e103c6235c59a893d02d20f4c0e482dc837303643ac81e515e2246c559870e81b30bcc49e85ad07a606e406c82670442086405b813909e623ec553880c8443099c0b7883509f2010447d832f033e04cc033421995e220c442e89af141a26c4242867d0ebe09fa0dcc0091985036610c8aef0a362ecc06c805f04f20e0c0dc42198cf204e46a78041106a00cc13384f902de067c47d821903ca39f457840bb81fe03f4704857b0e5502de279826707f60074010883508622d0c24f842b0e560ad406582a50b0615ec4cc890516022cac70480b7079a312c5ff82d8816f20d4279801d004210ac15a8431120a0fec24f80cb165626640d740a989e604e47318a52811712ec11082de80872bac33d867d06da19e42d68443009615d41fd868907562acc3ab8a811512010c57585ad075615d44c8898d0886) (ReplayFast.packedGroup 6 0x19f41b68bb915122a144c8898d01e603e420d865d15de3064044896f1422284c15f86f502da23fa0b4c4010289056e575890907560534575867b0cfa0db42198021003a05ac469414d88662bac4848575005e0534577887507561d5c1d2827515d204fc20088ff0a9e12943fb87ff135e0d74340899303922cbc71184cb05ba04c427d84ff06822d9457f85e7006e0c4c04682d909820a8a0acc0b50d1a0b620a6c2e90299053e41e884d01950536484802f029a106c2b2887515d62acc3ab827515d223fc5be805f094a1f44078854f0fee1ffc3f3865d0dea13120a6c13f08362bac0a68521016e2ba20a6c1290eae0e94630413f88662bac48483ab1bb504a60618019003a1a5a083c0fd01fe380a069c45f0aea260c4958b1b007a2f5c59740cb8b720dcc409882b1dee1f1c3f4837480ef2a344e58354805f01dc0178aeb00ba2e0c573407780ee00bc2d68d051d7d02fe1d78103020215e45b28867092a125c0a384af01962e1a03bcaef135e246c00780bf15d61dec03b40bf90ea264a03bc99d001e110c2ba826b006100be5758ae9016e2acc3ab802f00ee16b447e40778eae2ba405b80d30eae2ba43fd87d700ee1f7c57782d1017d034e559802e80ef041c069843915ce02d45ad8076809f15d403b804e820f041c57540bf9b960e1c574875703aa110c3fd8909156616b44cb8ebf05f232242a3871d017e29041658a34820f272c3ab8a8d15660d52076c3090ce103161908ce51aba1a2c01440b795d61d5c04fc7fb0949025618284c0811731dc0d64085801a004c34d405391861a1a018cc61016d00b657482871796054c38f402585e600b457885ad01522b9c0298a29004a0c8c578802d0b5a00c4200800f187613c46038b2104d63184150402595e216b401682f300a6110c1a7858b0b0a02a45758401001e236c0128af1005a16b461d8af115d600b42d68443069e2adc0548ae700ba0bcc0078759120a21d42df80891aea1f4416587f70fce06f404a4025804a021c046817117d1009659089050886302416c8d9b159e13ac012405395e2110c1a78575187613c46038b21018a16fa018c00f082500b65788d04804b09ac4d788750a2a110c20882e5027e0534498813d004a0b6c5f687bf16ca0e22012cae7068a02c40e48b6505ba2bfc06f8045156e351437581b313ed003e018875915d61d5c57885ad08722534682803115d602a43ac875715e216b421c85750abe2adc33e8bed0f9a2b9c04f8aef068602a44c6898f006200b46998aeb0f9602143ab867918ce35743ac85e10cfa2fb40008af10b5a10e44a68ead079a0f5c1cf85750abe2adc5748ce515ce1f3404f8e4d1c722e2c5778c5715ba174c6ff89d91caa1db468f8cd103022d841b78349176e252428f83e10fd6055c4ff8149101e08c432785e501da0f7c1fd8989001e17947568af10aea04c45d58ae715d22adc7268af10b1600941138a2915622d3c34887130346022a012c4a31d8e16e40988af10aea10e476d8053099e00ac22084791b1a042c12d400f8982003c012822715fe18ec08081031732162c1b140ed9bfe2bbc57387b51c9a2b745788d1f18ae1d6466881530f1a1afc3bf896912c63b6c6a484bb0596128c28988ad050a000c17e848f005602ac24f805301da3b1a04fcae900860eca036ce2f15d1010e3c6878f123100b6016867915d500b6016852b00622bac094867d00da1122016c03115d6021409485750f6619f42578043176601b40168106808715d43d984af087216b457587590c960b74021809f02b216b420d8c11029d0566036858f0b2101b603685c0829f163c382412980622bac3ab8af0824310542fb40ed95ce0b742578303113a2bfa06bc5c115e102160258bd0805b0f341eb802d15fd010e0f08c38806300bc0188ab315e100c621c8aeb0cfa19ec0188693008500c62d6802f0aea02146828031054e2ba2042c5750571010e2d6802f156e263c221804301522b9c4c8802f15d619ec33e84431cce148c2788b5d156e263c1eb839d073e34145748a4710c620cc41082cb108a021417e404380860d3a058c0ff1751011e5738ae90f6a339466889f2805f2bac4c7867b0cfa035c023802f029e02a4573899102522bac4c7867b0cfa035c023802f029e16b40548ae7131a236c0ac8a3d1486110c0588121088616b4165884317820b94260801501d904864b6812101da00045e0897312de184c63b87930fad05664c880a915ce2484058412995d2291c10584390aea2ba42d6898f131a02a457382ed006209bc37841219322130417288d1178102c621c857511b616b46828031129a03b40fa8dee808f053c4c78aeb0cf619f406b85ad089a1a4c2ba804715d6263c33d867d01ae1a4c2ba844d054e00c2023cae909e2236c68280ed069e031400a402b9c721db401540318802318405b402f829e02a46688aeb18ae19e46338add16c20d24676823b131e19ec33e80d71aba35ac0258d1f101e174c118815915ce2bbc6ff8dd3083630cc71c815700ba2ba467287b517162764503890d0e7200c43498ec71db6112425184251a6622b472682a70eda395468d8053085a20f41428d471a9229ec017834b04b100c60b480a915ce2bbc575898f0cf619f406b805d15d2053c0ac8991006200040548ae715de2bac4c7867b0cfa035c02e8ae90836)) (q (ReplayFast.packedGroup 6 0x29f414f858f0ff627dc02787550cb216aa027c6bf03062bc457587fb009e1834316841911d1013e575804f0d261a9a027caf1073e0e741d085ad15d6013c68282ec81031004578855f09f613fc025831d01462bfc18f80b10102100457f8313006e141409e81311cc213041378ceb02d2023415182d88103354c3198081165e094c21788668147040c0808866813723cc074407f95ce140c09c812e80cb217c52384010b1a161c4e18ae704ce0104032850515ce04e4097406595e224240868dfb0322160c06e40578afe2cf2017cd5d19a221bc4f9401995d61d5c04d805700322a44484800915d200bc01985ef0b0e064457340579b6e2bba00cc0ad0a86026c5a8802f0aea015c47f80a300ca032405c8a6f080215345a9831d0aa20cd400c807f121237ec16e8661165e0a8c30881310596258c0bf865d06da021c53c40ad805e15d402b88ff0146019406480b9013610042a68b53063a154419a801900fe24241f385471bf61984597861102620b2c260817f0159032604d8db715dd02e604d802f0802153400c807f16a623dc48f831d1d61028e017805711fe006417b8e1b0866376c2ba84011bf631847118b2f062604c4066808d1619019604d84010ab207a4064405781361004032808d00ae15640644057886600bc032808d0126025c04c805715d62ba448480d10e622b7c45487e70fbe1be405180b915dd03462518433005e019404b8e3901262ba402b87b51a3e33941d1809b003210046ae8e7718ce36dc5a68aef1bfa297c5a985ef1ad61e947638ddb1bd232dc35b886d18ae37ec5f580790052334454989f311e61ce46b1890d084621247268c2d00561db40a740c983ce154c6b840b98172032412e888511062f4c4a740b995d61dec21984011bb6034a051c02f0df215d400c840116a617bc48f817880cb015c0178ae90aea00642008433014601942ba80190ab20e7c10881311c39028e05182f705d2386c5778ddb0b9a141408380d0814710cc0328ae900ae026c01785750032100405c81e50b1e1a2410882150b4616a4123837907da028c4e58a2916a611b42378ca115de0cdc01e8934814710cc00c8401014502e6219809b15d615d400c840115661fec03b80d114fe2c742a883e71bb6047459085a91af6085403f81310172380c70e8c3f010e097c6d940a3848609240688a7f023a30fc74b406580ae2bac5748909080231ac177806515de158c55987fb077a25c2032cc6b05cd015e00c8ae700ae03d402b8ae70a0604e405a8019032a0194051812e80cb015c57385030272026c20080930a9a019471140f58ab6032e05a8575174a387202bc9cb151a04fa00cc90901f203d4065813d0032026c0178b530aea098c2008b41123e012423a8a751bb6361424f84af15fe0a9c1898ae90aa20d7420a8c3e803300bc5a98575080210cc6a98473055205342ba826304da2bac13780190eae0a9c58880eb15be2ba41408cdb06ba015c4e28b21082a185a0a6c0b11c4503e61338ae6819700bc04d80f516a615d4131826d04ce09bc200816b005e2bac07a8b5304ce09bc2008505145a288c0658aeb13ae1d7c34f802f01362bac137875f15be36dc6fe8a2f1bd235740198d1f04ce33445b0836f18ce0d2452f8d6b196e1e945a985050866376c25182771db6275c5118a2d04c609b47638e77054e1ffc3fb813f0d421e0c3cb8ae9150a2c7c6a48d3306ba2bf44d6833912fe32744e28a9319922dc439c8e3908460532065c0cb0ec20e9413b821d016210cc71180fd15fe01143778ab30ffe056a065c02f04ce33445b08a2f0066347c1b78de9144628b4282809b15d603d45a9857504c609b4763826f1aba39dc0318edb0866128c0658a6d14d22a1413b8adf0dfa28441678c6715d2148c6db835d069237f452f8d6b0f4a32dc3fb88ef15fa0ce44bf8e79138a07fc66487211a8e38e4699886d135a0e2c64e842315260532065c0cb13aa04fa065c09b005e03d45a984331bb6018c1338cd116c228bc0198d1f06de37a4282857504de100416d80f914ea29bc50083a515be315c4a4819b033a0f540c086ef1b6e02c452f82131bfa380c65b8b190eda00bc04d8aeb04de2b7c6db8dfd145e37a4633803304ce357456e85d3152633441ea8d1f16c20dbc52f87a504ee0a2414080f516a610cc6ed84a3144628b4131826d1d8e39dc15387ff15d2339c1ae8bfd1c9a2dc424085090f8227fc0e984c5084630b417d8799151634cc29a83ef1c0a22040658e550db903e607c8aea82d71b2c73086e7089a29d453783a515fe066c6ed810301fe12bc07e836d020e127c59782e3043a13ec09881ff10ce2c342a884c50d6a39ca0adc5090989053645688f3121a30b4667882b0f8e0dd43f48ef714d62fcc7268e54827f2bac07ccab30eae0d5207ac09b1b6e2bba074ce4d0eda1aba04dc13f029a2644575867b005e19f41b684330aea026c5748e8714262bbc0748021093e0d7c21489b915cd03a6575809b15d21d5c25782a702d1026e575875702b612bc04d828104ee05a204dcaeb005e053433d867d06da24242b2899102b612bc1d58ab306ba263407c805f00a2015c57782dd013610cc2ba83c701d210541eb81c9010e09b413189c50c3211e423d813112bd026e07a865d0136258c48c82cb17820b9416c84c1002903e657587570cf6) (ReplayFast.packedGroup 6 0x3060a5888e813727641e1407380960302036c401012e01ca011c023003e006c60b843107d62adc2a58c870b061f62035cdb70b5a265c0644043849a2bac3fd896f12e625d425d806d14ba0d145208c770fae010c5f640478eda171444c8e4d1aba03ac68f8c5710aa0dbc6338add0412297c6b58cb70f8229ec5b889ff048e03a447987451c72358c2bc863d012e04dc668827a807727fc549809b048d001e6f48d5d0066347c62b885506de319c56e820914be35ac65b80b10eda15d472681a70d6e0b742e987c115262dc44ff824701d223cc3a28e391ac60e4c04b8cb9008e158c1df8404800710cc2c680eb1a3e0004439887910aa0dbc5f68be3054e21d417b8d5d0f6a000c2ba8c868007069c43d8a5f1ad6069c668876d1c9a3b1c62b8e771aba10046f485c51b6e02c46308dfd097a1adc44c8cb70f82108c76d8221199e30b44ff886d16e238e45498097164622240d240018b1a291c0758a111386285473285050aea00041508c67190e291c4e18e65000e357468f8ea106de2b7462b820914be35ac20080b10aea3b1c6f481a70ba6000c5cf85c5146e1db4726840105660abc71c84af0c9e055c57f816913fe2f94153826b084a08d45e08e771b6e30b46fe803a800719fc22087071abe072401b82a7000613045f686cd0ac61834165833f103900ee1468218800f1004058857505de0bd4590831d00060abc1878804800715d422084c1153a380a000c00703b602247328575148e270c5088a150a0a376c0838297053a0004516854f08021fec17a800308820c3c57f40038aea2c8408e8ab71bb605fc16c8a9d010e01ac701865d1022000c26289ab076a12ea003ce65148e270c2c68ddb000228542828401000e1d6459082a7019d001e0448e65148e270c5088ddb052e0a742ba8a15145a14142a784010ff6047455b858b041a2c2408381db0ac600ec5c88c890c2a168c32e8ab112de25cc37a8c77000e05b43c6806d1626105457f818f1cf1076e52380eb1cca285428289c308022d4414485751bb6041c0588aff1c0600dc63084c10352098c098844103b61a6423c831b0b1610bc4e242a18c1e291c150873109922fa411a86e1191d0a863fd867517ee2fb43608be30db61c5214fcd1f10aa0dbc66883d514be35ac2e98c331db6092440782310eda3b1c72688711c7224ec42d84c5140e1e6429a429b9a3e0d6214cc80f13d10a4e49c84c4851f217c5178a1483df351c58c857103de00745974269849209a2146c29b01d10a2627f826d190909fe668829483f733945748b5f03f509d66678221915a08844158117822e0dd20d4c1e7098102ae1d08d24814709fc32d8b9105960e84156827515ce0174574865115621fec17980a30d7e106c64040a384fe0bcc32d83a112d209d4573805d15d20ab43288ab10dc6280c5c888c70596144c14482870e820e7c1ce87fb08020b7c20d8cbf06960ec417e8105035202ac051869085131004179800f197d0a1e14382f30802003c65f428784ea2b9c02e8ae90ff6129213fc54b05e609d4573805d15d21fec2008cbf001e129213ac2f3080202a465f426982d62e8a130cce715d2002468f83a2822f0fd400c83ca805b006401640c980320322056c0190159020600c840109f613fc1308c5710aa319c56e820919da14a45788d5d0a06334411d8d6b06ee02046db85cf1bfa39dc763840101620ca418f8de90066384c7268cb70ba61db43e08a9308462dc44ff8c2d1db613c45788401199e176c22e8375079620ac08b8eef097a29ac22c80930d3203a44798e390726138a130caff15e2157c081810110cd01de03b8af084bf3a8c578425d8eae2bc212cc29915e1009600c8024816f02dc57842538b762bc2124cab315e1062600c818881430064050420580320812123c0191141089e00c8858844b00641e742218032117210cc0191135085600c85a084271764578420f92122bc2105c0190771080600c850e83ff00642e8408381062bc20f2cb5315e107862ef8af083b700642ce41d992c22bc20eaca8d15e1074e00c8dc0837b372c57841b38eb62bc20d7c01912f506b64018af083471d5c578419f964a2bc20cec90915e1066e18c8af0832b35b4578419199262bc20bfc019089105e65fd8af082e7006459c41718bc62bc20b5c8a915e1058660c8af082b7006448e414f96fa2bc20a6c7cf15e105165888af0827f1a8c578412f80320d3a08ec0190abd046e2d88af081f300642c840f593aa2bc2070ca8715e1034e5448af081a32abc57840b98ec22bc2042c91115e1013e4e58af0807700642ae403593ae2bc2016caf10b5a0bcc2008aeb15de013c05c803b09f20104197844314ca0dfc57487fb005a2bac5328ae90ff6110c2d6803b010a099c02084f908220bcc200801102e61c2c72583e9148e1c34288811b03b600d40708e090402067a016cebf15d2099c65284c1148e00b447340c995d602240078025120a21d457483bd070e264c3fd862b133626542528aad0b921e3c1c640b995e216b4577899715ce02e457885751b8102e657883a10b5a2bac6828acd05d902b60b08af0814709bc0a2404f95e2028c0278d0515d1028e0278ae915e216b4577802505e610041f3404f95e2028c2ba804e814710e4578404f95de2bc42d6855f0aba265c5238af107422adc5778aeb10be)))) (q (q (ReplayFast.packedGroup 6 0x347c56e8c5718ce08244d68d5d14f632745498a2906ce2bac2ba8b9b187a1ae44e689e113c63b6c5e08e4d04d62fa4482876d11761f7c3f38081012e32a471c8bd311e62ba46738e551d86346c41685e502b60692040c0af014a2c7407c404d9d6e33442e9882715262dc439c80811bfe37a456e8c670096315c6ae85d31526334420080b106ce0ba45758d1f0a4614845748ce5009a300c3da8d8d049e2e6c59887a9095e34c4763884b121a05a43b684251a3609ac153810702950206094876d1632024c63080fd105a30941358d8d132219f433d87a91c9a3a444868e551d8e04ec68d842501020854015839901a1056e6c6802a81f30ac459040c3880202c41748aeb0aea10cc4348a2f149e15ac29180c310d2024c63080fd19d609ac12d8aff0236398407c8c7e8187030c3308ddb026e03e441d89e104d624145df80cd06c20c9423e414b8ea62f0209fc91304f504ee3ac826f04c609b40fa82a71aa62ba450784170842271208dc32708cd03e633d867d15c50346159840d012e15e42208465153a2af406a408f95260062039c2cb18dd01365748ce51715002e005804d0b5a2bac5e88d9503ad0136004803315d22bbc42f8a47142a2884047803300122ba4577858d148e217c4e184a900fd002e0048ce50282002c577804d15d6002457480330d92034421989dd00e607cc2c780f880e701cc019883b154200245748aef009a217c53e8a47043214b4162880711162c9a005c11b0012339467f8edb1c9a01cc3b6804d001603440258e771c7235747638227094635ac3d38d81117a0ae208dcc571aba0024574813f02361ed457387af193a03440138cd3143638fc5778aeb006610cc42f8a7d00e6052c0048ae9027e046c3da8ae701a2009c50d8aef148e2bac019843300e604ec42f860f100206dc240830311c21d0404484b509be1ca20a5cc6715ba1bdc699826702b61fec3a084df0b0612d44de413f806600245748aef009a217c5758a4719ca04fc30787690e9608f4421868b19a6285c117839a827f00246728c5717d5046e0688d5d0ede327432682011a65002e0048ce50015041e4e68ec71db60386251827481a30024574804d00662bbc42f8a47142a2884047caeb00122ba45e8835b00e63654019813b15de291c60b81ad0ee216bc59386f502963682026c04d057e2b9a026c04d15d60024574808f02fe07ca047c04d00963afc5758aef0112002457487fb0066217c52380730156023c0558aeb00122ba401980730e821fec2218061026603440d484b481a300cc0048ae915de291c1b88996811f1cfc35e84810e1a041c33788e105222a7a026cc17009a00cc0398d95020e2bbc2748aeb00122ba4523885f14fa2c9c10c8da0809b01cc6ca8aeb17a20024574803315de2aac02680d1148e217c09d819506b616bc593813f0296255c4ad881680e72bbc019800915d2023c57581710556140c1fe8bd1030e09bc039844d192237442c181d680e72bac047800915d2061c5e887fb0ade01cc1248aef0066291c1ad885f07fa3a9c16482b718b603843b98b4b03660cd43f985af102a183408d4073811e2bac1508072811f0aac577800915d205cc5758033086612a42c38505030e09bc047417395d60024574803315de110c16087410ff616b41c983fd0b6a15cc0b942c195de00245238ae885570b045778ae705860aac01942c580122ba40198a4714090b0e0048ae9006616b42c642c195d62b9c0048ae917a21f843fd859681cb3b1c07242bf80120c44574415999a22b9c1ea868b02b10ae621182ac85572bbc00482ab15d10ad640782990e6e2262158c2c5091d061e004818715d10ab6623822085572bac3fd8a470ae60e4c0258741196626d419a843302e705cc15c85f913020dc2150c0f5006a0a82152cb1512690a865e0807084bf357464e424f8ef22852109c17f00e107ae67a82c3165505d66c8883d109a06220b0c54f03d5053e4b98aad098901c62a582710a96092404287d90b061a7422682b1190e058412f8aef0836152c1248085074a1f642c1869d089a0ac4038899d1332072403482e91c0618042918aca80e3058412f8aef0836152c12480850fb2034c46c82a100e209242a5869d006a02143ec8213178624e431f4071932605d4574805f029e03cc07f807082eb269c3c38175099a277c67841618492152c34e8035010a1f644c5824f0c7e196449c8160854302dc574825f15de02a402e8ae6853b319c56e83c8851b243c04e412d95ce099c0968bac84e323fc6a0425f8a960f9412f85830179097e1f2843f04be21d41d289af07ca264c4ce80890d5a265446c80310a9e31dc138425f95ce04e443a80a9051a0e9413988ff0a062ba4497825f18c20b72146c3e5087e09243568369190d09ce13984010d0109ce1378be88313207c25181888487090c13942298b5a236c75f8db7035200b20acc9ad0b3100e600480390ab605620b6c2d705aa05b2112c5ad045104ee4d1813a822f045c1128460851326642034185830a106c577817d031a0cd44be401990b600642b4427d81fa0d9213dc00902b1094e51483fe849f09241294135826a1ef211ac77d0bba2bc20e1c1c303f508666cb803283b700844274133861204ca0d2c24f0032215a00ac39d0029052e4858032820f237c01940eb93920f0a067c00904f9) (q (ReplayFast.packedGroup 6 0xb8401b86471ca2035c37387d91c6e021410e83a4819f2cac249833d1a66054c2a580bd176a24ec63384c50cba1964728806305c2172c16c8ce703622d8c0f783d5135a033c12f8086819738e44388cb71aba35aa063cb6106de0f5452f40c59aba35aa060cd5d1ad502de124854b0d3a00d447f8523051e37a42e285211bfa006c6688ec700d21db460b8369017a321c35b82dd1132094c29280630cb202160048d1f16c20dbc62b83d514be005473b8e4d098a24e449d81e11c7225240c08871019e32da00dc50300d2006c3308085089a04e423c8583182e02f200dc01b003a099c07f8168810b068c124869c802b00541508085059102ce726876d024d027e70f8afe811f24042f9406981660054059806915de36da034c0b300d22b9c04980fd016e01a46688b61013e319c1a48ced15ce0afc68f8a5f016635746b5880f163205fc69989ad193a08c476d8e4d1cee024c07e876d1b6e10046fe88bd19d630cc05a8ec70006108c673808f16c630b44ff8d81111e38e4416839301aa082c5b483bb0782074205bcae90006100467580b5880228a43818aff13ca3982059c0b304b201c2059c09f00d22b9c05980b718ce043c6ae80b518ae174a05ac06919a22d8404f8c67069233b457380b3016e347c05a8d5d0576297c6b580c11c9a39dc6738dfd0126079476384a301fa1db445e8423013a30b44ff8d811c720ff40618ceb1aba305c0348ae7016e0794087854b03ae051462b829e8187305c7098e1511e2152c0eb808911b205b406988ee818303f42a582a717e902de00480330bde2ba205ac09f083603f4010801f0126152c05a8ae9033e09bc2f340b5854e05a2059c06919a22d8404f8c67069233b40878aef18ae08ec4a48dff0a5203f4573876d0606008400f80990a96092415f8ec70d3a0a8458c80931cee0b3420d842713d235742e98c330166067c137816881670afc5748ce50f6a0a9c4f981ab0182281c71c838b01d602ca04fc09f015d02ce211828c815f152c124814d02d61a72052c3d9018902865748269016d027e04f80151b6d027e2ba843315de100404980fd18c233ac1358da70cea1d645f6811d10862adc1064099809e30bc15b408f9d8e0382043cc33011d01fe260808705b101a602082670802043202fc8290715013600e8279095e05ea025c76d071500565758015009621f443f899117da09c2025c05f0b160134577804b002a2b9c280826700d2085c04f804b002a013402f8ae70272099c03484b30aea084404c8905086601fc74789e11251027e200804105d20944495409199ca2ba44f98239105901a657785450a822cb202fc04d15de012c00a8ae7016a099c2ba8aeb0866047402f875903ce28cc034804b002a2b9c05a804d15de10cc2ba811d03ce28cc20d8091135204fa048c11d0eb22ba461487e515c601fa034c06911f209c40208c6101ba263c33e89890cf60334602809913d9020604f8aea80bf0f4c1e6812e809b012c00a8ae70272099c2ba8433080223fc020850315d2064c6aa8d530ab61bcc065809301662bfa00ac04d1bfa35740258d1f02fe315c42a836f15d62bbc43a800119ce05041138d6b1a6626b457484330aea153c02f8ec30cbe30cc20080b115ba319c15d84a31c9a0934482876d135e04d4040867d0cf63b6c7488ec70072334429a888f140e27fc2128221199e346c72a83c3110238e404b82b307260edc4bb8df90596210c00a8bc105ca02846ed80b118ae357432e86530122118c16c8e1d050a076c31c8d46814310140ed8a9c8103315c42a836f1aba050415d8dfd0eda26b432f8e4d026a2bbc4d78aeb0112241456e88750a9e09ac5f48413132607243ef87e71bd226542658a930ed6053c41686531db6223c39e8c9b13fe358c3d48e551a3617940d2802b085a025c6248cd10db1017e43a8aeb0cf21c9c26487fd136e2fa446e87530fbe1f9c08e8ab7041a0b1c62880c717860af40c5404d95d615d4219804d0cf21c9c26487fd04d62fa446e87530fbe1f9c08e8c41156e24144d98d671d12073c139865100be02040528433009615d4575804d0ffa19e446e811d156e24140e784c90e4e1d4c6208bc30c4a39343b684891bd217146ae8d1f10aa0dbc135827317d21f7c3f38d671d1226cc328808100f233441ea82271ad628dc3278ec708c626544b980a115d60b1c0b040a19bfe32dc0bb89ff084a0b2c1b382e90bfa2a8c3b68e4d1bd235740258d1f10aa0dbc66883d5044e35ac0bf8d330342327441489ff1bfe2a4c4798e550142363441683db0a420702052cb6d052e18646308e0281030b2c1748b9b0a46231c5e981c115d1017e1918ddb06160b7a026caeb0aea10cc20d804d10ea0004574805f068e02046ed8d9318261c0c4638a43139a24146fc8bc112de25cc0b0408195d612bc0b48b1301e609bc135865d06fa19f43ac8bed023a2adc48c404d9aba012c68f817f18ae21541b78add18ce08241138d6b08361004058836705d22bac69985750866128c6ff8299018637a465b804d0866376c04085230a421b545cd40819aba012c68f817f18ae21541b78add18ce082414c8dff018637a469989ad14f6327454982271ad632dc1b38b710e7212842198ddb08362bac040887d10fe262c4c88c0317da2ba4252805f0d1e22e45c88ab71a7902066ff8de90096) (ReplayFast.packedGroup 6 0x22b402a4057805a1d6457587fb0949015614281748093347c6998d5d02b1011e04a89d0808709fc573403d807a36dc01685ad007a100402a8037166e110c27882af093e015c23e403d95d602a4573803d004a0dea01ecaeb001e084c023804300c200f457782ff083624b2021caeb15d21fec2218047001e010c55b80df02a618b42218047156e037c0a985ad025e0f7c1eb8aeb15d21fec02481e7066101262608a4700b624b2021caeb15d21fec0548ae7000a010c3a986c104463a72021cae9008605740b287f8808702a45738aeb15d21fec5618043069618ac43b85e91a89010e16d834b15d224144d7862b10ee210c52e86151492010a023c03d0a262bba01ec0a915ce26bc0644011801e104a000c00115d6011c0084001807a2bac000801507260ff41f3401195d600f4000801115d211c40018ae68003025c2bc8aeb007a01a41c983fd05de0bd40ff85a90b46000417782f503fe011c57540018566138c219800108ee2af40858b94807b2bac17985ad0af20e4c0e980110eb22ba43fd8e47001e1292008c393007a00942d6844301da0d5c00881ae807b00f400a8393008e279a008caef05e2005c00884010b5a009426083e6807b005403480970af20e4c20082b30866138c4f383ed023216a42d1800108ee2af408589c5007a13d2023c5ad072610342b982b3012e138c00080490b5a000420680970726138c4bb8d9b0ae60acc42f883b0952289c35c8ae90866284c47f89e113ca1bb40238317019a191c1358b070d0a1b9c2438adb12a5012604288930d9611344f280478b5a005403483ed0162198423e8131026e0b7415180fb066e00dc7308b8100fd00062d685a30b520e4c206850309f601245738097011600042e1858d0a462ba405f811a8003021447c8cd102fe34cc20680970726138c2d485a30b5a01a457380750342247c76d89e5139a11b460984fb002a35742b982b312ee158c71380b107da37f408c8255193a011c6738ce5000221e403184870cb21012023cde91aba00cc68f8b6106de16b41ea8a5f1ad62e7c3b68e4d0b8a28dc2d485a300d201d454981350b5a1a2c1c9840d0ac6304c28280331a3e37a400a8e7700d22da405a803d006e0c7c7308e1304de33546e1875903ce023c437804705b902d63b68e4d18ae00cc68f8de90b5a005473b80690b4616a46ae8333023e095441687b113fe091c07488811ac6385435b8c9b114a0c8c56e86530fe2319c3fe8bf7013d022e024808b1c9a35742818ae70586347c6688b6106de16a42d185ad00d2103404b839309c601d40bf800319ce385c52f8d6b1a6626b44078ec709f6005473b8737062a3b6c25183ed023209543458c9d16d208c441687eb0032281c6db8dfc811737a40428393081a39342d6850315ce0b0c0bf800319ce3b1c2d485a300d2025c27180751a66347c66884fb002a35742b984a3190e1adc1f6811904aa3b6c5b0836f1c2e297c6b589ad193a203c51b8e77010e36dc6fe40758f6a01d457440858066347c6f485ad002a39dc03485a30b52103404b839309c6357417b82e905de0bd46fe8b2114b22b9c668800116c22ba4673826100ea385c52f82bb1ad6021428284fb00920c4c18685190c8e384c76d852309461a2c7268029010e3b1c05f80b4810b37a41748dfd1aba00cc68f82f70b5a05fc17782f516422964573800104c2339c6688b61081a025c1c984e30b4616a40348ae900ea385c52f8d6b196e0aec69989ad002a39dc2b982b31db610cc726876d010a1c0c6098a2913ca05643458a930f7a2da41c089ff048e03a404581310e7611f4730820681170bd44bb82ef164210cc08e8ab705d237f417b80331bd201a46ae8b0d00fe0b8c32e84c5120e02c4330847d026e1adc16e80fb06561d140228d631af227ca042c433094600cc68f8de9002a39dc0348d5d0ae60acc7638b890d6e021c3458598810710ec4e3833d17ad016602c80f080fb13c458b809302720104564816f03760b74157819900f9015e0fc81f5019901560f381e91b9d00d60348c17005e2bbc17480990a9609243568369190e106c02a402f91fe079400d8cd11d8e1db40048d1f002a39dc72680c5010617bc47b873719ce031c22681410492030402b80690492305c00d88ff1bd2066c1478a2f148628f401a802f1bfa021446688c705ba25b4191808a805f006c6f488ff0bde339c0a080091a3e33445b0836f005e357415a4057806a1714633889916c6015c71f8c87053615fc12b408380d2031433088ff03ca305c35680b70182032c6f68082818b1004058405780d2198406080568107305c062808318cd031600d8cd10692152c0048d1f003633445b0836f14be09246f485c506d203146438a3700ad032e0a38401016237a42e280690d6e226402b40c180d2305c04282dd190e160c05e408b92e625bc045403591ee065460b816b10c2394406b81d90cae0a4c3ec402f91fe37a447b80350012347c00d8cd1032a031c2f78ce70e6e39340348ec709463b6c00a8e770182152c0de873d18ae0a746198019005e281a042cdfd068d015e0048d1f003633440638e4d00d21adc3b68ec7002a39dc0658e4d00d223fc16e8403006a094c00286b7182e02dc124801b19a2002468f8ec709463b6c00a8e770afe015c09e8131019e025c20080f5182e1db466880db00da))) (q (q (ReplayFast.packedGroup 6 0x444121400f80e2003c00a401d804200741578352815704c421e89c681531a0c335808d02560b62053c8650fd6055c3594035800200d2051c001006900be000802e8037000400d40a1800202ca04fc001015d027600080a08133000404c40238002008a038c00100e101de0008076812b0004134408f800206e2045c00104b9022600082b6810b000420540818002092203fc00110e101e600088ae80eb000404e406b80021d1a033c0010e1d018e000820e80c300040df405b8002075a02bc00103a9015600081bc80a70004164404f800228ea024c0010339011e0008592808b000405e40418002064201fc00102f100f60008c1c807700040a6403980021f6201bc00115a100ce000869c805b0004728402b8002152a013c001017100960008c16803f00040274017800230ba009c0010fb1004656e8c6708122fac0ee8cd2800f099c27c8041127e318405382dc80072d3433b834880032bac00880151b6e000c574800111fd000e0098aeb000e00440018aef00022b9c13380151cca0bdc20089a101ce0fa2003c0070027000476d88ff15ba319c0008cd3000605fc699800b1a3e2bbc0088d5d15d233947328b6318ae070c28f8016800f2d44008800315de366c0008ae704ce2bac00a800717ee0b942008c0113422c3407383ec800f2bac57780030cb626ec3fe8d9b00022b9c13384a517da182c70f89a08003000c577801115d600043fe87031826007c4e68db917ee2e3c0ae860b080235e402289bb0cb6027a000cd5d002605fc0058d1f18ce3a841b78bb71ad62bbc0008e391a6626b40038ce70022315c5f585991b022ba47618aeb1db60aec56e80151cee39343b6864f13fe091c07483c30a6a20b41338a7b04fa268200bcd5d002605fc0058d1f1d420dbc5db8d6b15de000471c8d8118ae0aec56e8aeb0022005473b82f710be39343b6864f040a14d44168a7b034d001e6ae801302fe002c68f8c671d420dbc5db8d6b057600440018a2915d634cc4d68aef000238e46fe80151cee01a452387fb1db6009450c858d0a32304c5ac89cd1bd20bdc20080630ff22fb465b8e4d043e087400b8be30eda0224327814f0fbe23bc43689ff048e03a44798a93193a29ec003402580223b6c575817f0ff62bbc5238d5d0026002c68f8c671d420dbc5db8d6b0576000c0008e391bfa005473b80690e06304c5ac8b9b0952273403187f917da0bdc20086c71bd2087c10e801717c6393465b814f0fbe1db4044864f11de009453d8006804b1db47268d5d02fe0e4c6998e39135a21b464e803a80270094008800300262bbc0a08ce7148e007a012cc6715ba315c104401399a60f52001c027004a2154001882307aa334432440038016347c42a836f09463b6c76380130016347c0bf8d33135a000c01284330aea357474c8c9d02fa29ec0f740038016347c0bf8d33005a26b401380250eb22bac00884a31db63b1c5778d5d00062ba467382610056004c6338c9d15be351c13781f1168a0562016c02715d60044577800319ce0502013c00b1a3e334c5b0836f11fe009401384a31db63b1c0fb8012804b2bac00884a308663b6c0058ec702fe34cc5778d1f00d23574016801115d62bbc019801115de2bac00184a31db63b1c0bf8d330016347c6ae8ce704c200940098159007100ce0018ae8805b2b9c66988ff03ee099c09c8b6115d233944d6836f0ff6004c64e8a550c4200a45b18c6700f2140c01f8cfc8057098467384a31db63b1c0bf8d330016347c6ae8837135a004c2cc80391a5500966738140803f2bac3818c131736273443c8db8802700443b68e4d15de000471c800b1a3e2bac00a8e771aba0aec52f864f1ad6108c6c082ac802305fc0088ae900262bbc012822880270bcc2d68aeb00ba2b9c09680671226130a008c5ad0022004c3ac8330802f2bac3f387d6802700b457585ad050d004601682ff15d616b40248e390eda00dc6728e4d0ff634cc01e8d5d1db601546338add08363a845a68385046a077c5db8d6b084e00446f4803303c60d9c6db8a371a3e2b9c66882d30c9e042414a87b51a6220b4414889f13fe39540a485e50026007c03584b11bfe3634456802b1b22062462b834c802736dc0078401007a12bc16e809319d612aa008caeb0886004c5738011002e057c0b1816710c6376a00bc01115d600f401682ff006e144c2d6844300aa106c11a801315ce28bc00b828900921fec6db8ddb001e300c3c38c29028636f4255808103fa1f9c63b87190ea228fc34987110e1a17ac3c6806100a50046016841b05fe144c6db800f002204a41358c60802f2b9c3fd8183031a0c8c35f8bd515861c5c2578a3f148a018464080f7059619744b3879f12de25cc1418c770249004e2d6802d05fe144c22180a9008e004c00b8daa80ab00b402a8aeb0b5a015c3ac84010722028a02bc02d08020bfc412820280ab01542d6875901590156016882513a101266e9802c806f0894016caef005a0094114402d8b5a0bcc01681e7006e02a413384c31aee04cc07189a0806f2bbc000876d1c9a3574672803d1a66002c68f8cd116c209946b58dfd1c7200b45738823009209044ff83a30576193c3da81e70b5a265c17984011db6315c1ed8057001e39dc26183e71aee30b401b80ab0bca2bfc6448571105a2b7405880fd01ce0f0c2588c6701d2) (ReplayFast.packedGroup 6 0xe010800900322bac0188015004a000471c800f1aba33941d181f714be35ac76382bb0482012c2118029086213cc09c800305520012001c021001200640188025000238e40078015003e357467283a303ee297c6b58ec705760904025842300520074005800d0042002400c803115d6000c00f8015004a000471c800f1aba33941d181f714be35ac76382bb0482012c21180291686007400582d9127e395c33084310272099c1fd8027000e071405d89a0801b000c5758b43127e0b6472b82e10e5600b42c1808b009d002e00580030802099c006808d0152199a014c021002200640048ec71db6128c0118a070786029c6168ccf00c203a4535402380162bac5748ae70f6a33446728d5d013a27ca00fc0fd002a2bac0498ae9080233ac00f802b15d5007e3fd87d6802b0054012803a802b2bac011800300162d2413c843111fe0fec0128401003a12bc040801f059601cc73d8589002a192c16e809314622dd4675812304c60a2c0e68085031e043200ac003002a01440908afa803f000c13c8025009a0b745188b7512ee06d2007c00f18ce009401d400f95d6003c040802b003e00a463d8c79021e0da408a872a8053002c6ae8028803f000c00580810272099c012808f003d00a662b81fa803f2bac564802b01020362007c033002200c46ae8c9d19a2003c4dd8c570301003e008803115d6002c001805519a20d246ae804315ce009464484630052014c2268c571292174c32d81510a2a31ec63c810f157207b2000c03515d60044007802f001600c4010801115d6002400c8d5d003e33445b0836f15ce07dc52f8d6b001e2ba42f78de90576128c76d8ec71c9a021c00080c2806b002c019803100222bac01580811aba327400f8cd1004a016c49d84c50cb6315c0c0400f8006003c57482b309e20fec04b83fd169233dc1d78ceb0069003e007800301560bcc1ca802511b601b41fc808312ee0cd41658614806b2bac0158be28067092c00140319a3e002e004800a804300246fe401195de0026575809f001210c40048063005600440158009054e00c2008c03d0006144c0088003176608dc11682a4802314ac5d9807b0b0600da004c033000600840088e3900120a0404c806302262adc0238003083610d4122868304660162019c003176601a4010800905ba0fc43fd8ae88043018c356401180c6004422680528023000c0088113047e000c0318069013200440898ab7008e00241408bb3097a315c20f8add18ce0cec6ae80348023000c004806917660b741f887fb15d10026001802b00d22ecc04c866104ee002471c84350afe025c0d581010206004464f850500420bdc18084d703d61a0c10d4021801e000c5d98c9f0836389c2fa83a70752055424e82dd0d6200843ba4011800638e404b8395086a10dc70e4009800635740348bb3013212f46338c57083e2b7401c800300d22ecc04c84bd18ce3a8462b841f19da2b740048d1f14be203c6b580330ba6004201cc06b006b3a846768c571a3e07ec52f880f1ad600ce00c8e4d0eda3b1c76d8231014201e41208de91bfe01940178ae88063228c001401f832e000a00cce77001f003c5754013884630b476380748023026400d4005805600fc02d400381022bac01580250072160c04c800300661134573813904ce140c020862908f203bc25789a08007000c00280951aba34cc15f80ad1a3e26b464e859915d60044577801318ce0064575802b057e2b746ae82a718ae174c0378ac9045604144d0401999ce3b12009cce51d89004662b801080072bac04a8019000a004c5778d5d18ce3a840018ced176e35ac02e8d3303be109c1188e391bfe090402582bf1a3e339420d82ff15ba315c762851f003e026c3c2882d14f6259200fc4a31db62bac0078e77005602043598c2d0bca03a400f4013857e2bac002803500ae2ba41c3800f00560204200804900ce314c1538013089a160c018406780922ba40408d77148e01540c2844480af2bac015808100ed00d6002803515d600ac040843100ee01f43764035800a00d4673843115d600ac04084010092019c00982a700e100d600c8d1f15d6001402e8d5d012a319c750836f19a20d2415d8e39176e35ac6c0804b001e2b7473b802b0102315c29a83c30d6630b42f284a3001e39dc76d80e9003f22b46c8811700ee0392002caeb00560204019844d013200141b48c86800b2bac04c8069080202540158081003200cc15f80b10cc2315c6ae8c671d4202b46768bb71ad6113468f880f1c722b7469982dd0eda181466885d3104e08c401a8aeb001e1004058806905ba001404c86b71d8e39dc6ae80910fd6393403f4019812a319c7508aeb001e2b7473b802b1aba020469983fd00322bac057801f00ae022200cc09900d200cc7638edb057e02b422684a31a3e33b45db880f012e15fc6b58c57056638d40588c870a5e33442e982dd0d6e209c11880051c9a028c5748091054e1fac1b080191bd21ba200fc01f015f2bac007802b010215fc1fd82f309e20acc05788db01561d7420e8033089a11ec1d78aeb015e003c46d80ab08d600ac17983f307f61d7420e84f1056615fc0408033089a11ec4e28263012e179a057c2b315d60ff40158ae9054e1a040e340ad98ae107a04ac02500772bac04a803a80e3160c01840218b1212e200ac2630396)) (q (ReplayFast.packedGroup 1 0x8400880190eda00947638d5d000238e4001800515ce33445b0836f005e2ba40fb8023014a17bc52f82bb140e37a46b5805f014e004a002caeb0036) (ReplayFast.packedGroup 0 0x15d6000401280448003005c57580310012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000a000000080040010000000000000a00840200004200000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000a000000080040010000000000000a00840200004200000a4000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000a000000080040010000000000000a00840200004200000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 53, 58, 77, 86, 91, 101, 103, 156, 170, 183, 213, 215, 230, 235, 250] 0x400084000a000000080040010000000000000a00840200004200000a4000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
