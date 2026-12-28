import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437831) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a855)) (.fork (leaf 0xee19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x16629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd159b244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6704e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x20220430841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc217c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb956b236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd8daa248)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x120890)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe45c1380)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb5563234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35462895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd55a3246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d432863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11f88e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee35c5b897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11d80a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b1360)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c48821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcd593242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1b235c6a8d3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x110197) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x123816)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be33c4f88f)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1be17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xbc5712e0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778ed)) (.fork (leaf 0x16224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdb5af24a)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcb58f240)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1a233c668cb)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe65c5250)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11b806)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11218f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e234466851)) (.fork (leaf 0xea1b434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758730c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec568ab)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4e01c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc05792f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b435863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd219c32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcf597242)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129822)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742d855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xce18c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1941a825)) (.fork (leaf 0x1662ac51883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x6b056)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x1a224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd9dac248)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ca1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1288a0)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be3446784f)) (.fork (leaf 0xba1542681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb6565234)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4346)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca19431845) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec4f89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4688b1)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xce595242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe7dc8250)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ba1742d84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762744d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb4561234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd45a1246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234467851)) (.fork (leaf 0xea19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2dc4f897)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbd5732e4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb035e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121812)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc6250)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1131a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11518f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd7da8248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15623445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x1da1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe3dc037e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5702e)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113826048020) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x122894)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc758e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436851) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x6a054)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd95ab248)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xd219422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a16d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba354668c5)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x128820)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35462855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd5da4246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xca18c22825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be27c4781f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x14227c4e89b)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11d88a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcdd94242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe75c738c)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be344678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x123896)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39471865)) (.fork (leaf 0x18624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc4581300)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba3544e895)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2844e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbcd722e2)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdbdb024a)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x13a2444688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1111a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233448851)) (.fork (leaf 0xda1a432845) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc7d8830e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac568ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe35bf37c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc0d7a2f2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x13625c49883) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c69893)) (.fork (leaf 0xee1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1bc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd2d9e33a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x79072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2844e88d) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbbd702de)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1722c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x14224446889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12581a)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1b432825) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be35c678c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe5dc4250)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb6d66234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x720dc1a833)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x11018f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd65a5348)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233464851)) (.fork (leaf 0x1ca19431825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc758723e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da394568a5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x87)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43685d) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbfd782ee)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d21a432829) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1d62b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c69853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x14227448821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xced96242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d62234)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd4da2246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xea19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39452865)) (.fork (leaf 0x13224444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11f80e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a25449815) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdc5b124a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4c821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121892)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6d8cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xc217c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb8d6a236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1322240c809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x120810)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1c619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6604c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x20220438841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16626c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x10e1a1) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744680d) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154c3cf883a813302642ed8a428b0f11bc23b80bf09360d4a2c2ca3d027a13c421a42ff915a0bfc459457f827a122a2b3ca470de215964f089c48ac71b4436b854c8ac30d7434586b10d0d157e0e782748abb06ac51e455b93b6267451345598e9e1d54529455793c227941d945559472025413f80cc8aa7211c42083568aa318d451c454d917a15322a7c8ed11ca294a29fc53f113e153646083568a9718e451c45498146087a2a3c0eb01da0d4a2a2c85f10c60d422a1c229151608922a0c839148114fe521889b0606227a29ec39d07360d3a224c317089114de1b8837706a514d675b8ec6887f10fc68b4533887e3452298c43f1a25147e21f8d10874b0e946184507874a30ba281c3a5185914061d28c2a89bf0e9461443cf879e308a26ec3cf184113461e78c1e897f0f3c60e44bb879e306a1f0c3e1180912ce1f08c02895f0f8460044ad87c22ffa243c3e117f9120e0058bf4881b10345d1447f881a2e8223cc40d173d11ae2068b9c83e307c45c143d387a62dca233c3d316e10f561ea8b64875b0f545b143a996aa0ea41d68b4688ab0ea45a1444f946e1e92226ca330f31112e51b8592808728c4021444988060fc2223c61b0e7900fe51c803f019102c6058834e887f342c0008d0c886b069c51e4433928a251c1a8418d831a1b32218c6cb15861b2220bcb7b16fa026e2ec809b14850f865fc835d17f50f3e60b8c19027f04fc51e43c9980e2a0c60443af986630d41d5c17314790e96612838b184d0e865f28be3177229f45dd400b974e002c1e1840d17be0e845c98ba31766002c20681f117be0e845f08bc717922ee45dd8baf1742105c5c843a197a22e2453d8b8a801710c4219840d174a0f0c5cb83e1170e0f4c5bc83cf074a0eac1d783c90742002c7628ec31611002e0058b1687430e8459243c987922cba1d7c3af16790eae1d58b4c874b0e945ae43cf879e2daa219cba7176d10c620683c303e22f2c5e68bb917762e9c5d98ba3172a105e5c18b7b14ea2df21d4c3a916620d6459943a987522cd2206cb9906c22e6a1e1c1f107c22e120f8c40d082e0f0c1d683a916ae2d645a88b45168e2d0459a81f11665105e1ea8b66881b0f4c5ba43e187c20f541e78b6887c30f4c5bb43d596be000c5b043d396da0d6c5b743cf874a0f0c5ad43a587560e945a543ab875e0eac59d43af87920ebc59643c987920f3c7618ec1160d0f3e0058b1487930e8459143c3874a0eb45a443a587560e9459c43ab875e0eac59543af875e0f0c7608ebf16090f0e0058b12875f0e8459043ad874a0ea459b43a587560e9459443ab87560eb475f8ebd16050eb60058b1087570e8458f43a9874a2c9c1d483ab1d763ae457f43ab80162c321d4c3a116350e961d283a91d7a3aec58043a980162c3a1d2cb1d074328d458c400b94622c2a004c0091582002a1cbc009157e002a1c9c009157a002a1c8c0091576002a1c6c009156e002a003c0091542002a002c00514c6001a1c5c00514c2001a1b0c00514be001a001c00514ba001a000c00114b6000a1aec00114b2000a1adc00114ae000a1acc00114aa000a1abca371466293a1a9ca35146229321a8ca33146e292a1a7ca31146a29221a6ca2d00150d2e515800a869328a40054347935e002a1a2c9ad00150c6e4d5800a862324cc00543098f76001a183c7b9000d0c163db800686071ed400343018f66001a17fc7b1000d0bf63d7800685f71eb400342f98f06000a17bc78100050bae3bf800285d31df400142d38ef2002a168c77100150b3e3548006859b1a8c00342cb8d0a000a164c68300050b1e3408002858b17ec00342c18bf2001a15fc5f7000d0af62fa8006857717cc00342b98b7e000a151c5bd00050a762dc8002850716d4001425f8b62001a12ec5ad000d094e2d38006849f1694003424d8b46001a125c5a1000d090e2cf80068437159c00141f78ac6000a0f9c561000507c62ac800283df001c2ab800483db001c2aa800483d7001c2a9800483d3001c2a8800483cb001c2a7800483c7000c2a6800083c3000c2a5800083bf000c2a48000834b000c2a380008347000c2a28000832b000c2a18000831f14dc004418b8a6a00220c0c51f001105fe281800882f710cc004415f861200120a9c307000905461828004829f0c0c002414d860200120a5c2ff0009052617e8004828f0bec002414585f200120a1c2f7000905061698000825b0b4400041178596000208ac2c10011044e15f800882230aec004410f85720022084c151000903f60a78004817f053400240b98296001205bc147000902d60a280048167050c00240b1822e0002057c0b9000902b605b8004815702d400240a981660012053c0b1000901fe057800480fb02b4002407b8156001203cc0a9000901de053800480eb01fc000407180fa0002037c07b000101b603c800080d701d4000406980e20012033c06f00090196036800480c701ac002406180d2001202fc0670009017603280048083018c002403780c2001201ac05f000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x272452344af938a291a253c35b0b811286004853a88f312842538a5087ab12bc23c8bed17ca2f8c41a847917da0e845f18be517de19a45e88bd5177e2e9c1ea4835947203ca23cc479106a20e423c8ba707aa2f045d4846b0f02105c23383ad0f4e115459f8a69168120e623c8bbb177e2e9c1ea483597722efc5d383d4905f073c415c2a704ed20866e8869b1ba5207636e854c903728f40b68137086918e651c857d0c71204e51e8131036a06c2295c0090a5614ea405c06706a51e9e3d38b528c47188c74548098c463a2223cc47917b5105e20b8b7e8f031e045c647f983ae069a3fac1ff150a080a273c4f709ce29423f9c79511451fc66bf83791b01069e1ad839d034d1c8e65b872319711fbe6e888c31ba51fb629e840707ed1f9e00283528fc333c41558cee8faf330c6628cb7197232ac54f8ca28fab35fc4248d808f97291c4b189c48f7b0b9c1d947bb85ce290a3dcc227043e124c03d86f48f6f262c3ba47798aa61de41ab41af835e28f23dac9db13aa294a2e7c5cd0b9e17245218a39080e03223d9c9e113ca290c173846e8f630fd455683ee8be3291c2f88a5313aa2722397ca41061e109439747af85ce144c23747ad917e22ec52947ab85c6126c23947a99472034453380cc8ad327244308a42890708b411343e18fa615d43fe43cf8d621adc1a843c9878e230c521436986d229021e1c6b90d760d421d2c3590ad107c66bf83891b01002e1e487a9074a0f3c1e98c1507c2002c5d381f1175e120c1d08bc28017120c1d083c3178e2f740058bf68f530ebc61f43c998a2313c3d483c918811ea61e98c1109ba141c259c3af18790f4e25987a908f22f741e983c317911ea65f9847917b22f445f88be514fe2f8a23cc3d3178a2e9c1eac3a917550f4e1d481f117610ea623c87a90f560f4c1ea87a707511eae20b8b808f531e045c747a7969e016c5a847a599fa001c67f479b9a6e001469c47999a8a1e646a283231a8d1e6652087c91a8d10a670184291c091e4e72e89931cbd188e3118a4688ff3a9c1cb8ea8881b3abc0048eb0878707c45da840d0f020f0c5c941f188fe1e4c20b81f08f271e045c8441796f6105c51c809716f91e4652287911a560bd46944791948234a43d18d2a8f0f10e42c34783947a06e4026855c8f032e240528b8a83572f8c5f286770cea0d5a0d3c08d010102ce51e81a7016606aa3bfc57d11ea18823bec35706c20d4a3bdc8f50afa1f2c3fe47798f1e20123bbc001062a0b7416a477592f62bb44ba47738c0615c42b4477190d6172c2e0476d925e1eaa3b4c6010c060d42252ce43094a39123b0c25f06ad1d2e521874b15e622823a5c8991485089609a82248e6b291c4e18af313951cbe520853706a6013c2d34729927a24fc1a847218cc60d5a38ec42507e51c660e881d3069d1c5e2a38039019518de31b8a388e2b29dc1004713845e048c10147118a8e0d4c01c80d28a17142c11981fe8e0b074c04047038fb21f7c1a8405b80b628f2220c4cd088211ba380c43b08e21bd624d849d06a51b6e42b885b06ad1b0644d8a42844b08bc11340b5843e089405a86bf84620d4a35ec9890f9a25d2356c1fd14e20802355c1250b6d1aa624e812508e51a9e24a8a89091d19ee1ab80050a8d19e633c867b14a51a962e586308d471b6c36b8a528d431b6436f8a528c7b28f4520863d09ea189c1b181a7028a02cc1a945ab90f616aa34fc7cb06a11a7630388e28c473a14743862313c6290a34dc8d3119a0d5a34cc7cd128a25d234bc5e708651a5628983b285d3203417488008d232a1c0d646858aa62002341c8b114891a063e687fc8cff154c3ff436786ce290233ecc6d1905196e65b8235197100960128061004e196a338c8b7159e22c2163c8a314850a7614e82c706a116ee45b8ad111690b0651c82c10b7618ba2f8c9ed0be119be51e81b115121572336c2ad01cd19ae4658a528cbf39c41c88e728cbb0a9c073465b947a04f415281b08b7b1d1c15285bc8cb30ac4073465786ae1e3c451465594f20382323c3f3156a0fba322cda31b6d190e707838d1c2118a674886288c830ab4070463d948213d41b345fb8bf63a6a314c5fb1d310c263148a42860b0c1418487fa84df09bc54c826a8c7328e43a386050c6516d63a385b48c6b208440b87fe8b6b1ad4166c6c7059a1b12160c2c10b6918b635a897a8b6b16d41ab462b8c0217022dac5b5060e1fea314c3b7154e0ee22dac2c10b69189e51e84f50ab91896721849f1c89188e74285151d0d18863fe8ae90ff517f64678a528bf73a541c98e968bf328f40d88a890ab917de4c887c50d6a25da2fac6ff0dfa0d422e3c8750b8d17ce42289970ffd17c64f88a528bdf1bec37c83508b7f16fc51c45ed94721d1c30286308bb7182c31845d9948a246c45a45c790e60d420d8c1b1147916fe3188ad30c5d16f63ad855e8b770b142a9835706061fea2dcc9eb13de294a2dbc473154e11d22dac30306ad16c652288b515ee22ba2d7cad70b5d14fe29f8a428b5f1a341a887c10f161ff22d6c87b0df6182c2e045ab90f20d422d4c7c512ed169e520836b15520d9a2d2c7cf12ed0dae1b58a408b471bdc5234521872614822d0c2ad04e9167e3a386b50b2516661c983cb0a41165e3e085958f121ff22c9c57d13221b122c8c313061a0d3a2c5ca4106ae) (ReplayFast.packedGroup 6 0x125c27484928f3f29142a683570f3e216a4c3c5c9094d260e20383f4930309ac547827084bf15ec3ff825f0d8d15be2b783a48caf290c29f854d0baa195a4bcc57d13361ff24b8c5e7094d25be51c89030afa28e42eb87530c610d1e3a189610e790c6e4a2843307860e92188c31114a60c6c1a3897692db1bfc4b0895f0be925a62b983a492cf058c1a74965854a09da4b0c6b30d5e0d424afc5750749257621e843b069d25264a48a4692b704740ab885092b328e42e986610aa1255e3a189558d6a1cf228ac5150b81254e0308065019d252e0ed811892870d3c38c81188137026c51c4691947a1a442ae49418252136c17387af157211b216dc2db10ad24fe017815b005924e609b8850926f06d40dc8352926b02541d949338d6a26443ba47bd94861454521853d08061ef2498c2a5050a056413b492f8d6a1eda496ca4713ba24ec25749058c26129a20dc41b120a290a192c325064e0d3a479c9410ab71e843c2439791e60e5c3aa855a81a328e40688a73019524a604880cc924336ac6e0491d9b0a366a48ccd591add12fe6ac8d7488cf119c25f4911997a333a458ccbd19a91e9632f8ca68f37324c6534799992632b226fc4df19050ebe1d78c5e8f27311462f4791875e31623becc4518b11c5e37187a5197d1b8e32f879b1951197e32f87991929197e26f87931909137e25d84df18dd12ee1d784bb18b50ebe24383af188d0e6600e801b0e2e28e2040c35b01160774040438f8732212c429838f0ef918ae43a85c906b61bcc2f3862a8b3b1d541cb8901133a27a4513459b925e167229ac9a50b3510be51186e2808b10bc02243a9875222c220bc3a917aa105c3c88bea890f0ea4243853517ad188e32f86229013197c40447818f022022487ce3f1c9d24267208e4c920f38fc72648fd9c4a38d247dce251c6523e66f9853091e3373c6f248ed9b9a3792474cdcf1bc523966e68de291c3368c6dc48df9af6364246ecd7d1b2123666bd8d9291af35f46c948d58a06359221fccdb087d234e66e843e919b32d466348b99966331a45bccb5199122d66458c9e8017002c63d48b3801631e2458cbd5090d0ea645883a9175922c65d48bc0881b3a7c20645079d3a103226ece9f1d4512ce74e8ea287a70f4c631445587a63182005c3d3001631921eac45518910f4e45884b30a0e13741ea83d3182522c622a8c4c915f1154625440d9d4210322fdce930bf5188e741862290133a0431147e19cfe20223d3ce7d1011197e72d865e8f03396432f46439caa1e02299ce530a6514c670085308a3f37fc28f44299bfa190c2148e088c87190c70a45039a4e140a280cd250a01134669184d0897f347c25f443f99da10fa256cceb095911ae674846a88cf339423347a5994a1e6e648879999021e4e63584df98ae12ee1d78c42890f2fa420b43af8f220ebc26f84bb18162f9c24343af875e30da3c8cbd30a6b2ea45de43ad96820eb223fcb3f0759103629a840d08fe3ab2206c40d1d6914d629a879108fe3aaa3c8c40d1d65197e32f8e6f0f26399232fc65f1cf11e063c08e6d0f26398a3c0c65f1ced14ce2998e6b0f263982299c65f1ce914c629884291c1914c63218e188a3f147c2148e0a8a3f190c70b45038a06147c3c88d348a3f1e6c6a145038f323542280c5010a061e4469945038f363502280c7991a9d134626885010f2234c2280c79b1a7d13463cc8d4c897f12fc26887911a5d13463cd8d3c897f1e646a5443f887e12fc3f08cfa897f1e9468444ad8a6612b43f08cf8895b1e94683446b8a6211ac3f08cf688d71e9468244678a3e119c3f08cf488cf1e94681445588aa140c1ea8c0f09a111561d78c3a882f105c28084bf095a303220bc3af18710eb62358781082e119c1d684550f4d10b62168a41125229123b9c3cf0e060d442c787728ad3145c28985688e0b0d6c051870482330d740b68137023122b613e8129040122ae1cb8a268b5326442d447bb93be27944f087bb08ed228e1ae843d023e04623d9c35b014602023b8c9df0f651c561ad87708e2708bc09187150e2522860ed82a70a5e05dc13b489f86b21dca355c49d0d550b5600082dd08760b5244ec91b12520fda175c35d02d604e408c42e985d60ba2004c009145d1a9651c86090d49226e1ad862a8aff27d42bf45ad86b616b23b5c2ab0ed514ee13f855e89e713cc00484230a5214ea44cc0650082039a319ca390c662b2c2a5489184da2a4413841558716127409981b5024a055232ac65501c90bfe17f8a4481770d8405d43b38766290a3c2c0010f090e4e1c98a048f7f00143df48339066290229cc3970a7103360668a388c6318c451c462f8c5e28e2445c633147117fe1b085fe90fb22d4522486d915e291242dc8b71489216644e8a4290af000416a4855913e290a2d9c0030b650e361c68938907720ec5204837906e2902428c35d02310ec61d88a42876b0ed452143b7876e290a1ddc3bb148510de1c6843687730ee4521484f86b60202068c0d1147103260648a388197032c51c40cf819e28e2016c359005906b60d68a3c861700141854505871605521c8c3910a0906a60d48a3c80e7000c039468786ba1a1a161c00705850d961b28a40909b0e5c513436d86da29021b1c363148121064598a44907f22b4522483d9396291a41cc9c3148d20d64e68a468b83))) (q (ReplayFast.packedGroup 6 0x182c2e486e710e105860b08165069d15165328a38864715144ca410d864629043e44107935e041c08686f4966315f43ad86c4965f05441a94b2d83f6029c1004b2b9956330255ac57d156908162898095040926c651c8bbb136126de3218b05136d2ca60dc8190906f151c41b46bf845e1afa0a4c48b0292124a438c8710bd2129a3c3c51305ca1e1a23cc0ef01e211e42a34a29899228a2285c1cf0a151c9e2b883a48e4b1c943938356895712ac528472b996e1cac65c4b1996321482593cddf1c9237bc71d851f164b2c147174b2389ea10d2551caa3076d2c862e98356963f13c42454b1d89e2124a30ec61f0c3a0d4231eca4305ca18f2539c0a5107d18f652183bb14e60ed2313ca3d0c7a290451e805109ea0d9c03486269637013c32a409b8e8a175c3184097812e026a588cb1114792c664618a44962f00e45384a79824207ea111c22714f2088a0d6ca3d035a29ac0d74b15851e07ea31ec0590c792c4e4c8897e96230134587c2b108692c36070807901b92c2e5208d890fa92c26523851d148a21bc2e047218cc21c8205cc1fb017207fa530c0ef01e22942097c12f10a127c6349898b0d89279626587ae8f4738dc48387810bf638ec72486430f4e18a453042f58f460bd452049b1890e03ca47cc53d137d235630b86b30b1e257a42cc8ff1216294a163ca43058e2162299c9e511f111fe23f85328853279421448af936222ba233c9e308cd13464f184d08a03278c280445593c623521eac9b108a90ebe4d883d4875b0eb44d883ae87a726c41e947a593620eb43d246e393620eb43714791875a26c43c84717875a26c438b8cce89bf26c41d684de897726c41d684ba890f26c41d68486874326c41d683a08cbf26c41d6865f195922d600588b48f0311fc3c0462388fe188a404c47f1011190e23f864291fb27c447e48fb93e223ea28fc9e50a3d14c64f28df50a612c1e4f88e20960b27c471147978c1218341a8452992162132176c79705da290a15ac51b09da109c15a852909412c0e304860d08652c0609d885095ff0a9c29d4afd86a61bd4172847095e705ac0b7834e95df0d4c37a82e308e12ba609e822682ef05dc0bc834e8e5b196c661472b8e5a1cac1ab4ae589863942571caa1086e2942532c0cf14ca0332570c85915c6215256bc86910d60d42568c6cd15ae1b1a1c7cd7f071e3602567ca39081600c40644acd85ea216a565c31506320d3a564ca43012a144c1d84ac1948e1bdc4f98838957f178c3414abd84fe224255dca43080e0c22334cbe50cd22f8a224c52f08912ade0b882a504e52ad63a986c4955b0a9c1384aa7875a26c462a84de95430dcc1ba8a508fbb1f7454ec91b11c52a6629b8a8f85e20db2544c095012e1b02538ca39019629c40674a0d941a2912543c5890ada0e92541c08f0462080a53fca3d054a29f609e81ae940f144c5034a7b8fe235cc53acd531ab91b6636c8c6694d317ec3d3862914c129563e087c706a126ee4c889ba916726244be400b936222cc5348c5314ce29540054a6988aa002a533ca13188127c670d89491c3926c6603812b181111fe4d88a3c875b0eb42c1847e93c7278c4f88a4293cb37e46fb89e514c7243451c4a619d4a103252ac3d507a50f860b28a54860315d41f083010ffd297e0b384ef098929762a986db0b4d296e277848a8097012c012802c89fb13f4278897694b305c40b9897494af13f4278897c81e72f940798be28c2b185430c835094ab01540174a4f948e21bc526402f805e00b2526ca4713e61702163cacb058d292e01280490059226e27884c4831f11c4237818f135d17962f2889a949305c451fc2ad04dd28ee2be8991079e0b32455c98d11550c1e16f8306946f1ffc18087fc946b28f402b8a3d09f604f40b78434860f0bcc42b42fd860e0bf43414a3382be28c61e683529397272c402437f86fe0d4a517c51914a128b6051808094571bd4041c09f010528a62638a50938b0a944e24a27883e2732004c9ef00112896052821e944729144f985eb107d288618c831513f5281e04a8a06943f38e47234a1d98ce072c6344725996e1c9465c4a1b98aa1df220bc4d70753143429c43a187520e8420b446588ca124a50cc5830afa032250bcd5d1ae5285663386d518d1017e066805f0191284e63381bd18d119c63388a44942314742e0448f891e2aa42494a0f8d1e1b543654a0d918217844204a0b8966141a504cc8f192d281e09481fa9353211c4d44a01928a2802393ccb70e4e32e2502c12908e900264d08008940726444ba4a018f121e124ffc4fd147927f6190831d069d27ee0ed81dd069d27e60ea81d7069d20de05080ba8a83290441b8ae70a8127de6d38dae93eb01340d449f19a320bb468d49c3938629124f3c2df069d27966fb841b1bf1278e68c87971a3526be24c89ae857b216c15e883e939f1e544a849cd851209ec52849cb958e200a04cc0990bae03220e4c1c90721272615680dc938f37246ef40838106213a4e2c17104d524fe02b893e9387270c2a688409387291456885e30f3d26fe20383f093770f3c4ba49b79c5e38ec72449b5884a0fba4d9c3c906a526c673384fd1cd126be24b8a50855f0abc52849ad87ea2abc1f849ab992e32aa4d4c57b133126964c887fe933326444cbc7ff15c620024cac5cd094d035606a8434931f) (q (ReplayFast.packedGroup 6 0x24ec4ba4c298ec61b944ab4c27927622ca612c1291789308e6b488491ad53086746851d1d1d21966ca8c211b2a29144328d969843290c1cf8d968faf32c43eb444f8dea2c3420f8427135d0bde17a82f7089d18b64c8862c983f1544562854a823f047c49c4c1d98fa076463f472d994632bc3964c1b88160fc260cc477150a11ca60bc6bf0fe901960328352890f2e9c4db89b11772121a4dbc40b15e9259e6ef89b68e272c9471d416982d2259a101c7130405104e4888466850f0a1c20942038d7e0d4c0498202982b0b9c2364c138a5e2712608ccb7047632e2607c0190d7d2ac61fb8ab107e930364308a44981714bc4e24c09884a0fca57ac42507ed12ee5d38bd101e612ea436ca450d062bd4436499590ee21bc430899507ed04660908118980f2b5c5214c058d7e08a2601cba7090e26c2563cc9919562b1a600c75b1aed26de5b789b6940b13345024bff880e0fd25fec7cd0fa60d42120c53704822a82334c12703f9121e24383a10cd22f425fdc41d08020fca5fcc2e30f562a1423b4b8b87fe2e2a5fbc35305ca161a5fac46b1982334a5f9c0fd06a52fc62148e2a8abf09f42af4add95ba20e25f7c2a717db073c13a4beb823e11ba054c3b301520eea5f4ca430bae2f9a5d2c13b114511ae5d2846a88cf2e9423344ad974a12b2469cba511a510fe5d2843e97cf290c4f086c095bb2b7441a4b358c0e2cd25f0c60711ea238a5efc2a504d52f76029802c97b7016c21a4bd984fa25925ebca39120615f43184565948e219c2b24bd580b227225e9c12904fa27e404681fa979f291c5e6c86f10712f2e30287450e792f26093849d08e92f1e3f78dbc9413330c3eb872314112f1628981fa9787319c36e8c6890a735fc4298d80958f196c66041f19afe36040f8837e8d9b1b3456386ca978328343cf47418e821d245294b219642290a5dfc00506ad2ef604780d2976f08bc10040bf817e11da590cb210a7d2cfe0508b3e963f04f458f4bb5846608b45284a6d814229b2111c22f026a088a5d9c6f10de60d4236dcd7f0db636025d8ca4109f62ebe02c8362975b183c2194bab947209fc3d4ca3901d61ea25d4c4fb14812b0e52388771071256651e82a502e2161231bca390c6e2b0c4ac4ba599c20a5466f43d387a6315462e4ba38c1a25a2165c27d02ce20ba087c1fb021e07f215cc2b905960d42222c1d1088a2c025d0c1fb173f2a5c0fc43b98286051c1dc415f82be053c1dc485785de215a30bc6130c2e0d425ceca4100b210941b14b9b837606dc5284af1948a20fc578886c97330d4c35f8093172f2d045a28b4b01752b6e4be8adb12e52e56297817104ed2e4e01b806503512e467248dc91c76377c5b78b24971f10944fe864692cb073c4b249558ec618144aa4b8d8c0a1cf22fec8c70bf90bd617a8a4490ef21dc522489f834a227a5c5c40914a12e2613f826c970f049c23646378c6e28e25acc2bf16b118de2e986610c6d29de1008a770405227e1e7889e848f32dc1238cb8953f290c1dc8a77077523364ee89e2916f233445b8cb7197232bc54f8ca2960b23ac43388e295bf1f944ba42bf91160afc31849e3948e12bc56f883491fb184c30b843291f7048417545318a6223f2268c53111f511ae23584d087ab0f5463a43d387a631da47ecb0511f9140e5828e308a0314044f185031acd2e162808d628eb714046b0451f9be2147a0c6c58303190a5614a875b14711ca60f087288647077c1914837804220da574c27f13f209c2570c52f04fe05c44b247bd93c21ef2183c31d07360c1a49aca430a2624d2500c9f30a3a2ba2492c43b060d23ce3e68a008dd7132c4c986b50ee9173643988f289571bb42e68904805f014c01744a59c86391425284aa882f2b845214009924a0022209c413082d054e0a2815309191a1e375868b0d5e1a1a226c2ed08991b6636c8c688f2722bc3c945ad8b9617a42d64b83947203ac2aa4929925228e25c0c0a101c52dfe307860b08651f8e3f287e306a12df64c88a3696f7135c2698a5096f327842e04b7793e617025bac443088a0d3a5b9c6ef095d2dc64ee8a468b7716ec5224b6f9bde147a2b3ca47128e159a5b6c16f16d7015c0164b69850209e45284b67948e1f94219883896bf2d7c5234b6593222d8e2be87fc96c324ec4ee883496bf21844f08b5d8dd229325adca4510c227cc4204b59946e0d5a1fcc4230a5a0fe25abc861148d2d562b889f096a70d644fd4b51854e150a4f4c9e9109929ae23884770256264c36241ff84fe07fa2b5c56b074919b6029866c92f31e544bc40e581c629ac07245338a6623ea5a7c6bf044500be0ad802e969b0e0c3e88a5096732ce452287ef148529b60718a6d01cd2d2e03b807b03fd1ea651c808f0f512c1e6ed8429960e37ac2144b4998ce1a8463441cd98ce07346344b4780b219025a2c0a9015e07fa5a1c117069d2d0603f80ab03fd2cfe0108019054e02d259eca390aa22b0c31b4b3b8ec61cf240ecc6718d2285440e4b399ba20f346e94b3797ca2f8c07c47d19afe1f446c047859ad620b46b447298e521e343c243839b0235fc1c18ab394821f52424cd7f156636021c3c383070e29423e8c849070e290234fc7d10d3d2c8e51e817116452cd64918b3391de238a532caf3147d26562018a4290e3127409a848e8f931b9c2f4898682cb) (ReplayFast.packedGroup 6 0x2cae64b8b2b08d5286e3c98a1b187515ae059856a99ef0bd441f4a6d81d629b20a5c14302960d9267ac133093a123a678c22f19e105b60b6834e99e715f44c88bfd0ff933c609386ac91b306fc0e2835290a72184522484b81d62e02392cd691482237c46c8d7f1b02214c6bb884b0eb61c94660ccc1095933be0aa835292e725244b9434186560d041f84cd78eb6335a676c23f0a0915e651c85790cc6222a04dca390c1a026a07fc0ff06a512ee51c8bbb097533ae6c688e08e47104c3918c3890cb29046b487d510c91006200841f07e933a60f883610db51de63e28778964317ac42042c7858e2c82673ca411ad61fc464f4cd38a7a334a62cc42d16b50b1e3c782c697d3240c5f444dd8a1e3162206c4dd081933963e7897699c71eb4573c84115ce1a0a62bc61b0bfd17562ea8c5699c3376c28f4cdf854a2fb233ccb851aed141e5f2867917c5058e2e988c1114904760b1811c896712cc28346c18b961b0204dca39120615cc04d4cdd95ce2afa2adc93d0ab5336e1428159195933661d0877c99af35dc66acd8d1879334e20183f099a3028c4274c438112034a241c7d918850a6614c848297971b945e54ccf804a0d3a649cc8f192e1e646494c918f42112a639cdcb1bbd30e664786e30cb6104a150c2a1135d0906120823f15412f4e01080b5814202d24aac015001a2f4a47dc74712a9234e21e81d511f514064698500887f10fc280445591a611522fdc43f08a913762fd84dc896717ec25948e198722382624cc391b6930f661c8db287ab0f5461e43d387a630f2256ccd9095930ee6398c3a983f1f0c6484a6b88ee29aa34ec69d148d217e6248a388ab7217c2ad4c0f92362904216805906cd0b2e29782ca913f065444f4729834a1ca2191c195064520de00f88368f0f008400e878695c310e40ae84cd113524460e78ae08dcf172437348f38042303a46acc1f14710636095818c860f10ec18348698f8e2352225c86911e50ae602d844a8437086c15c44679222119a4b3cdc912cd33364758a9c99930f0c5fe8976998f29840714b1b81da2c6a662c0a3069d32fe04487b298c7377c6dd8dc88ad7151c070424b8f2e092c2b54033863200ca382c08d0e092f6604e8c628e2f05645ec44b58e2e119a019c15b006503e625a8e4281bf03e406f4cbd843e01ec1134cbb998222c24c6c98d158d2bae6dd8dc48137026c51c476f90062bac3fd45358a6a1dba5f6c27d17d9317e305860f06a117fe48f8c5e8bc317842ff4cb98cfa1e6238ec30f0e3924463d2865b12211a764ec88348c471f3c48f869c88ff190c23f8622983b23bc3038c1c84c30984133821e987f362c61f4cb7948e10cc5b94cb58dea123a650c94916e526366508cc08eaf100c1fb4529931a1d5c2944c8791ca37246434a8197ca03fc5f148b38f9e24ec459447788ee2a042384cb38a2e11da656c2ad04ed047e0ab811e995312bc4f08a4699431c8c65147e19942119a136c16104d908ee65b8cb904761f82653c2b101b932962818e3a994331d4488425384a618c2585c2a5052a09d2424cc3f10922c2a64fcd7318fd3256153855e9927196c6604b2f93fe24ec45987c5165d3246491861516093236085810687c30c841f04c8b93263062644c9450bde11142194c879bbe14cc642cb6f164a1e8a641c29f09052ea666b84ac965f2ea451e49b193621df2034c069165d31c66388c3a95f325dc57c8972919b291c49d88cc99030fac6f34c7f9b1230fa63eca4713c21bcc2574c7b853e0b0a63ccdaf1b891de64818778952f2a5c11044b5896a391263bc67d193122b60e788ac98eb19f43cd4c6f9abe35ca636cd89187e36ba635c005035531966e28b0688d7334c2354c63810a213a25bc50f14a112d625a84b706a51de62a9877898c31ad4589482f84fe20ba62fc8eb0f9e238a255c5e70955316e3f88d5298b3103c29c48659232219262bc8c1082d2dce52389e116e508f665b823d197131462198734989f02841a94c4d854e09aa625c9d30b8131262bb86630c652c4e3e28b1292ab1bdc4aa477386b21dca623c57d13220b325e0ca45124e2f02622c7210c652afe52288c1157d1546472853284a7094c2a8478d921a23bc1f9455b8f1a156a55bc9030f2a1ff2428c12b10a124162e585e712091f8611e83528c53073c55b46238c461f8431445e5845a08a2222c5cb0bc9047608e844498871e342e64c218a3a20d260ec7e3123e238a2b5c3c30ad60d423bcc9970af21de25d3c36106ad2a9e09a8504941725ac257404782522a9a012c025008d1b9e37385e48c5317ec3148a0a8f4f1e9c3144aa78a2e277423749b1974e26c23d1cc210f45247660e8ba7154d2196432891c91c32194470464590ca19121d6cba707591e965d38c1d0f491b8e5d38c1d0dc51e465d387908e2f2e9c60e871689bf2e9c60e84de87432e9c1d0467d983a19f232fcc1d174e197a45acc1d1169002e60e800b191632822fdcc210bf518a66108628987f21946cf4c3d983a322261dcc1d190d30e64328da0986f145c2574c358aa61502023c047005930ce21283ee81bf028406f403380662f72150c2a101ea2e02534c6110e792026610880914d124c64fd89309863262c35a89748b1330745d387910cfa299c26f456f8b1215ba458c8b108d530be4c98974985b04845e24c2b9312)))) (q (q (ReplayFast.packedGroup 6 0x15cc31a4d7d887226bc2db4d7b8a4614e26bace5109822b944df4d7181d624a2417c4390a5e0c7c4174d6f863e30ca6b6c15f077212426b3c09303f907e604981f8958b2b1440048ab837222aa5d1c7d307862e8a6b2c2a713f609aa6b1c2df08e1315e42e8c569ac310941fb4aa9891e2aa437a8d5b835e010421a4a8d951a06a26acc40715e92aae52084fb00b22aac5d84acf959e0d3a618c93b1861355e4378b7715f62b026aacbdd069d207e17a881f06c5354617982d49a9f25243bb4a038d6a280a478cdcb11e214cc4838781081a1e9c3218e491c762c945b78aeb1bc1222e28b883c8a9718cc2a5888b012e10441d94939839e05ac09089389a9b203440347559ba637443a78755119323244688a5282db05b41a942d785ae215a649c35305c6161a065ca39007203b4065498d931a324a235c65f08d5341e1a986f51a0d352e53980e6885337742144d49856229b26a3c37b1769351615f85529a8728f449b8353026606b2419c05b1065151604885449a83022c2a24baf8146213a356ca41084a2eba091c28f0d7e03fc09186ac888304a42204d3f8f862c1240dca3d09ea016440d4aab95560d921d4c419075134f614a82850c61342e0498b45077916461a7859116d72bcc5b54aa394862a8c1da4cb1915e28f462a8c5d1a15282664b872d1962282269dc1c3147934e61a8861512bd34de08687cf0c8d348e17383bc9a330d3c02a8b0c9a271bd4553c3530d7e2a9a67dc07107dd33366338a1d032e2c3232fcc03115e31746388c990cbe263433e48098c862022653c98b12e9320e2128bd482c7240c0b144b5994612d261cc0a3194d2c560448b148f232f440798790985328e448186a4940b10e437a8a0490cb354c4324b219472174c2794a638bbe129a208c41114c52c7e522891f164128766338c69147a287468c4b1d814a193406e4aad8dee20e252fc12b0b3d188e47a886f0c45275e02c82ad084a03824b5c1d7157922ae0e586c68d2306e402886908e9b27ec5ef44d98e9a275c45543a989b20ea2482c5270a5a294245ec27f039e2ab2429cbbb14722f440798c388cfb300c4578c5d18e21df433e8c93191e1b8c32d88b0905f133452f47298032006c00e872e8ccb05dc417462f97fa1ca41a840df863e037a08cc37f05e20d9206fca470232037c4a48b7310c2291206fc0df148e046427a896f0c5e046406f8c290232291c4298b790a3a05c427a82a5027a2c7c2c282f300a2015c4fd87b88c5f0164156842510a62de428e8cf5161a0384076854702db1bd4178849481bf04643a1816d1472175c279816d14721814212811909ea037c52244f39472240c2be862e81bf0164523886116f2147409e82b10caa33d40a480de82db046452384f5027a29144308b790a3a15fc67a814905e605b45238119148a218447e8b7282db01642a38659014605b46914389824e12742384119871210e408c44dd8f86333222cccf101fd0e2652383891222137437f86fd0dee076451c87470872291409e84f517ae15f44818991012e18cc3a486650cce22f428e85b902922c744c78c83098a126427984cb0992116422e8a2903fa107435f838100a2169c52a85f2917b10e427a84c50872291452383891222137451c874717ae025c27a89910afa076443084f3099a131c264890505ea19c445e8739172d2416689849b08b211740fe86bf176a0e04028841d06dd137651c8a470872291443084f502e2241415281cf0b0a016c02884dd140225ac41c44dd84621afc37a82f11a250a4e2648523052613721c4c439071102de09380b708d92c560948b148ffb049c0fc4389871204662128059056203740518b0d0caa046427a87fd05e6346a3fecd1306de019c37a42f98afa1b1a164c9030afa0b243c482f8859318243a389610f2e0b2436242f985f21ff2571cae319f50e26302891114710dfe1c4837e817f02fc23740b7821202dc0d94d3586ce05141b14d3394022912412c2f5104a0d8a698c61b185134be52384af106a07645004d2d8ec61bdc5c64d2b8146087a694c64511c909061b8837704812b8e044834e9187230c5714d2785e20dc41b74d1585e212321c0c6bf07022ed2681c93703651d263a48d14855f28545e1835685370a6c1574241848a090240dc2b11035195e4f08656988b22fc6814979920625e25cbca390c0a1d1c1668b9697e30bc41a94a1f9bb62fc450f4b9794721d1c6224565948e1bbc2b240ff8d7e2e5c1a940df81be03fa08cc1d102313496481857d0c412e363a38b8c9a470ac42c24b77948e1bdc5bb4d21814a21f268fc13d163934761ac843292d710cc4b5889e898b05c42624d1b82da0d3c02b8584898b14bc2624d1983860d4a2a4c2b10a9117960288366853f0a7c2f24d159202345268bc61b123e345a681c8bb0a9a15ec6814d178d3e2c125bcca470dde2de20a7c14f0286344a68ac9d9109933ce4818cf296c32d8452344f38a360acc2794d13827a124211bc237154134461a9853700a20dba687c2b10b09287e71b8625143d05b60ba816c849301c41a74245849209141a94d0d8da61eb2685ca1b1a13299c638443781e210da683c1331639341609981b29a071a8c3634d01838604cc0d449b5863e26d244bc8971b4933fe21183f2972f023c5cb4cfd837e141267dc2950e8e032267cc13d043d) (q (ReplayFast.packedGroup 6 0x1d1446a4da394820bcc5d84d9b9b3628f26d0c74714d31ad45344d9f809e0d926ceca3d0272366e27d843493ef15f4361495b8fde27da09bc13712b52ade2b98ab6985f2cb43ce82008973252425c8c2e8bcb290429b84fb0bca2a626ccc53705e20da22f0c5d30bc1365e5fe897489ff13fc2504d95948235ac0f888de9adf016c4ff843491631e9432d88b09a1b35bc5234cff9192374a228c45108ae07ea5dbc127176d17b62be85ec99e704ac5e24c118d6a2e323f3cc110fce1caa635c9d513d617022cac9030b2923562e888d4979b266c3498ab49653097c1ab4b1d93aa1a82428c8510b3d04be2198bce8237046c0974b01966e28546358a1c95b3132c44d497190ea25c2569c9470866171c4b84a6f8a2e2672357c6af1b0519862be86c48bc3198446085e092a3158c686459794721d1c2be8c29120634942cb878f12c22e5a01dc03b16511a963528432888f1d7c22344a9827a1ee2251c121160111e623c84a3095229823b0c7cf185504d609a84928d3f2b643614175947a05d40298b1c8a47291c2498a450a3a2f3214bc523052d0b3e16787fb060a1d82241c7950d3e1a4c4ef893b12a229bc0ec86ef0de61bc45fe8cf31472120c13f8ad3112228f2569c52f1855120e35b83cf0c5e28f417a8a451276120c520849f09f604f4246851d106929be4ef893b095e1a7e4308a448c4f101c50c4221947225bc3a985d715a613ca0d8c1950d3e3372084c627148101960848064802300c400841af947a06bc53781b0815701e40558220974f28545d38a1c980f025c04a8c07094d13e651e84f9027a2e4a59dc6f7167521e61878cfe8b5721e443d85ab079e2b7a6c9c6b507562f7c51e453987561ad451e82a504e90a2614485389adf24ec6b74ae795ce29126c8c821000626ca6c5c79d02660d4a6c3c9230f862f82450c52f105622840ee832511f135d619380249adf277c4ce4d67880e151204ec087013a213a355c6ab01a9354628b8b769a8b10cc5234d39864e00ba409c317098906460da81250321056e51e815b0562014c4094d1b85ca0f241d84a9995320d4a68cca45140220fa54bca97043d343e0ec883899bb1acc4af4cbf948a178c46089f310c233745ad455b8fb2156a06ac3530dea035260ec78f100d30562198a0297e72514219858f17452b1615880590365151651c85470a8a0d4a53eca3d09e229f2402cac51009148609e8d5a896308cc2588520940f0a3c50345dd94960d3a2e2c5c50bba129a5f4c15d11352f2e2898d66952b2f24552838892d327fc2778ada8f8f1f1c4b445818c0a174c48186610afa1d1c31d45698ad2291a224c40308910f561ea8c6707a60ebc6208a9518d113864c984e0808728e42c0804296d71a7c69c42c79486240c163465f9a3628f22ffc85d1839137e26f865e802300445b5446b89be11aa2d7c85d0bfd078e0f185ae831f246c0c74ba3832a2e8a58ecd0f14791a463488a3c89b3242c26c44dd90ba13722eac5d514852bde5f48a4295cb1d8c5e549a393fe268a4ceca47107a2bdc257481f821a207a1d4c30d1aa10a5e14b83a8927f0aac58e4749933a1d22412c42d1049218e190893e83a7074c65f452993b614a2255c863095526ce4d98dd0955b007400c8a1c94c7008c00f8a1c946f28f40ac8a7e8ee3145c4f0877114862ae460a497b8b060322096c7b50b8102c618e832113f60c744fe8161174900ae096802b016101761b6805d06c5170e2e18a62816b088c39480b50e5d147e28f8ddb1bba1fbc6d3892091172ab4523484d87162082423c9ff12f51e760d78d5b17e50dae520836b14de0db23b5c75910990536521809507660edc05c814d01fd1b8651c805f08b11a1614a874704e1110628982df0881185e2128d18892b125454584908b6b26442be85b48b670f0c1a88bfd0c2e257a29ac76b0a6a0ae2003ce51000e21bc43b8d6e8b5f0f3c4c88d82800f28f400382a51ca205c4297826e8983211c2d9444d8dba1b1a224c7430822101c51c8d830afa1e5c6a287fe87fb10141fe8b9a80ef029c03b8220885f02bc03e8220831f10b455840d585ca11da003c86115ee21cc224887501aa29040038e51147a057413e8d86800f290c2038a3907fa10441e187c5147a39442cf89910e8e15f40958a37188e097c36386210be60d5c17682bf160618342fa85af056a222c22684390f3a063c2178007038e1b8206ac87510e628f409e844910de21dc4308e511b1613c406a8e51147a362c278813d1b2a0a9426040d595ca290472884391486144c51e813d01aa26441e187c51486167c3a3857d147604ac36388ab1a762bf41b08685015103561528e51147a13c45218d9301a92b961528ae489832184521886f10ee394406a8d9100b6130421a40d59ca228e404a8ab11aea03540664d95947a0a947288a3d09e204f443788771b26364402d84c108692b960b881ae8983130457283f09b2709fc51c4d9190ea21cc2cf8ba30d1a171a6c5c27d147a39440ae8d869b1308bc0aa4b9f8252144c5cf8c2483f308c40fc4d878a5e25924d9cdd3167226ca4dfc52f137d11264378e5110c2290c43b84489b0b290c1738934991b02443c1c6f51831041e51e82ad0f0504160838c8d020a1bd24f8c75313e1360e3458ab49adf14bc6b74d81884a0164586468585da1a126bfc60d12d2) (ReplayFast.packedGroup 6 0x352a217cd1d081604f43de8a110292263c2498499093a273438888f3085d197658189fb069e0d6c0518d2b0636170402d87bd017a19726ebc6490c0a15f4501831b0c5629126dcc7c50fd21f4c5208a35081636e443b8af70a7a0d746eb8a449b7328f43e28a4109f61f3c3a9857d132226b452282690c5629fc5fe8db903c5375e31583509b731a2c0de86ce977b145c50849f5977a1bd241bca3d115627d2217c42f106d36de43a87c897ab1f145818947055a1904071805b014a1f1c18d89870b8e291203cca3d084a2f5402c84fb13ae01e407686f50ad60bc41b8836f06562fe22b5ca3d0a8e15ac0998159035234ec3634d77947a293c499862d140629044ff810d084a01646048de304d215aa5f3ca4301322f9a657c8b7195d32ce3948a41084a016427d8b9d0b4e12a419d8331142211ec6594d57975210fa657cdd7087d04ee1cd839d0a7a25744fd813b0f71293e4c887cf12e91c3e38786c48f57252449d87aa91bb327439647e79946196c45c412f825e31541ea412f8016293c0978c8f11ba384c2fd84551996193464e8a4719620e846018bd117761f9c522862b0ee624ca527cc9b116e17ec22a8ccb141219345238caf11f62f441d08cb08fbf1f7c5274d1d806205bc661c31917b932be5dd8c03196130464cf897e94d30e844574965948614f4539492f87361052372cc9d0dc9237646e85fb1996291c01f8a3c8dcb32643eb403f8d6a323c372874304fe00fc5228c8f0dca2d7c5348a4314e62524581887712721f2468e853c807f00fc522441595e62592065c93b125d00fe3d48c8f16be34345218415012a144c1738a69019600fc4a486f514d529a664789f316be2b0c53948dd991e384446e86e519620e846018bd117761d8c60848dd9c1228f40b7816b11ba290c29e8a72949f163c44f4a1b88661dd246ecb5f14891f9e4888a3c825f29040978e05181209a4401464d9946196c17c412f9c0a382c1d783d3025e381470583af07a6002c5278c8f193622dc22a8a0914360e846018bd1177623ec523412f9946384c32d8455198632bc64d8c9d191e286c52386ef18062eec3a283a117a2290451e8a690c9a19446db830f148e1bbc6018bbb07422f446dc88dd1aee291428e8987025d08f611e8aad17861f9a527ce050dca09fc5208a471a6228f46fa8a451aae2d7c52789f3179e290c28b89490816025454a84fb1b821c42702ce0b075e0f4c0058a411c0a332c2fd8e111c2622dc50d8c9b191e3824520830f147a05ac703816b117a0fac0e98da3069d384e651800b0cb622e2708c00b193a22da0c8c4db0321383e2e38ac09c1b2f4407983ac9c1729045468c409c130a9c29d4e07890e14f45228b5f148538160068313002228f2701c3d5191e002c64d88b69c0310e46e04d3d840a0d4a371c139114513e648185731a7912d637184b4897b27fc25e89768567041451e82b3027a13e405586f4871b210c339838c8e0b0e7438244ed856213b220dca39083603326ffc425187137f646082bb15cd37ee04e83529a9715f453544ff8a6e0ccc05f442b81c210b46a542b7856e10ac27f472397fa280a25ac723096930e602c8c388cb3013432c4df981be290a043c087013e0e740ee884e990b37246ef8c848943146c2504df78042006413f86bf011e073c3fa4df5854e29b26f9ca3d039627d2546ca3d09f604f440182b100b22a324faca3d056227d26f8c583007a1b126c2c5eb123e20fa6a0c57b0d8d081609386bf04091d766a08a388e7f1b9439f875c99cf28e42be82be9093339c4248c7e934b2ff44d24d7b812a2f121beca4106fa0db261fc5470cb9246663f8c3f18462462539ca43082a3612401ca3d00b213ec587469f94e6320a222c6fb08891a56521808d0d29144634f86c8876f0edc1da841105da200a202c3c5077e2e6a148c511052210146bd4ba593f62e941a74b898a5e2e226f7c9f30bde20e2591ca3d00b22c8a295c2a709de10ac28d852a99a327ec6684b79948e21845bc4ded92062d626f5ca8d0869316e6b58a4111ae237c62d875a809f03b402780e89bd30df46a34de582b228fa3b9c9450866251c3b94de3973a05141b34d2b8a3a27cc6954c0988160c3c604474b94861d2c42a82ed008d312e0ac85a093db27b46254ddd8a5e29226d1ca41084a368a6edc39b14852ef60758bbc9bb31d4c3a38c8f1996375e5048ba8826328f40ac81308d0326243c586809bab147441c426d84fa09b26e7caf317bd373620889ac9b8f02942ec44ed9b7e20cc06e44e589ca13b45284dc3803200845cc484d909a26ca67fccff1ba13706178849b092935de4378a4491bb04f415881cf167e088c10f80d90bc9235e46b88dd184635da10ac211042a03723becc030ef9366e09e8d9a9b7f016421280dc961f28f409e8b0e966721745994dbd98ba31c26dcc3a118062f443038bba9b6f1f9444f4c0d981a3082678c51319e1046e21e811a9b6b27f46ac4db38116213a6d6c47901c92df60e7827f04e12d662be8b7c87831f3c4c88b5885f332bc66140f793220be205dc0f7078202ea64fca411ad21f5464f4b59947223d42be8c4704be2d626a1c1071a851d763ae873c974f2f0c5d3463b8bae18ea41ec72111a9111e37b883c836b1cfc2234131826206d40d74dab80a206e40d94da9827a087c28e883891ab))) (q (q (ReplayFast.packedGroup 6 0x28407580e696471afc699465980322f4a00ec01d0036151c32c47c18f822c8a604c86f1719301e06f8a3c9807144c6914b2b856233e23f0cca30cb61f8241bccd514f620da593c65b165520266e48b2710112fde6558bf38cb62fd25f3c12b0d992f662778e0097932f245fb46578cae290a5eacb3714392d8e27d8a3c8213290418f8108965337b4594463b8e8a18ea10cc219043a0372208c309157610445b18a38926b24d45214ba5948a249c5114ba382e2226a41ec83d147119fe673867e971b23d406344bf9abe12fa5c2c4fb131d2a4e0eb8bd884e309d45498270969f13ec02c84251a4d2cee520830f084a179242bc34f0a7a215a591c78b0b992ace6278c0483e307c45594af5948e21cc5604add99d62abc3e44ad9947a014c0138b0e8cd308bc3344ac799aa20dc557cc231ae50d961b48aaf06c92a962128b1a80c3018401a81a8911b1afc60280a51a3121ae6d2888d1b4d0046008834e82cf059c13e82768d83290c43586c0898b0c7c27a84c4808328f40b88a7f00822562551c9ff147a0ac409e804d0c4d2a764cd866095330bc42428481169d296e5208017002a27f46d144b78a1212da4fac10d14051ab63568c3b18aa1df2464ca450bd62322135c2ad04d5189e6f58a3c8773315466c415f82be0ee4246457b812a189a226c57b089927b62098a1d18e9273e51a834e931b2ee44c649cd9972196c5fa498f947a016415680b2926b101c49a428f875e19746208bb9051e312a4c6c77d188209f4625495f98e2299c1d0491d93f614e2489c91311ce238a372cc7514ce1b92479c1c3035123860ac8cde8887110c1798a5a91bb13bc24a48d79336273a288ca3d055a2c8a1c2c6d50a210e061c083850d7d23565d48c5a8703351c1c0486d948a153443648cf8f261cb21c9c393119e232c1ab48c9948a249c57848b18afa23d43ff447588ea2a9423848af9946196c451ccab1981148e09e852287430e8461d8c5519b121e645a8cae90a31c1c3c988b70e5a355a1d6ca69075920de6c78c3c904f363c62447c99b1e23823decd8d18911ea65c288d68f372e146bc475b8eb6235a1eac3d519351e661ea8c9c80170f5400543d387a6326a3c9c3d319391c1e1e9800a8dcf24743cc46e5923a1e6a371c91d19311ab660187928cbb300c45743a187421e4a1dbcaa3076d137e26f88b0832b0654603465195322902316cd8b147913fe19784fe8b1337bc523456b82c22e9225ec43915b112c668d8a42871b23fc1c644ad9bfa2912251cd851489121e4f68a4688e7007c6e1444591aa28e20e8c1d1094510fe6b88a38862714242584011862600420d8c1a30361055e0ab86e2885f043425e43b395ba291a1ccc86b088904de0e881368637252468742e3834a2e8a0f1c1df03c5031e3e18a9c807f00fc4888a3c80f314f41d9403f818e31541ea80791776300c6588e11007e031c4c886b50d321d0c3778c5500f22eec51e80f30b122f441718949127623f44a3873d0ca216cc13f840b07320c6c19f83431be204ac23987a90de90c6e47e86ef032a173c5698a4485c70ab435a86ef149e24cc3168a03148227fc08687e90fd6102c68e8059084a2bd4604836710ee096c522833d06ee2f9c6ea8ac1027500fe3728c990a0212b4563898d19461e6451e803e847b23f459d40c780f22eec6018cb118aa0f546658e11087e2ea446e8a3d15fe05ac0b7896516be291203cca3d00f21d4c063817302b21c1c2c940c78dde2bfa062cc5d047a31c203cca3d00f20eac35a82a50a7501e662a83d5147a01e466582e300f228f418d810d0f8a1fa43e78a41018e0314658848710ee0f741568d1d00b22bdc1cd839d0fda2bcc6ce40c59996264462a83d5147a384421f8ba911ba0a9429d81591b062ff406286e6863703144c8897713fe28f434c8c2b12ea25244a38769063618ac522431b86a21dcc1ac895f14820c3c15686ad1b46194c17a8a2313f632ca171cbd1074232c4708843f1752237457f816b02de25945af8a44818f28f41528b7c818b21dc522886114e501e603c8a3d171a264434c82ab1b7213f409e80c510ee031c3158a44818f280c302857d17e60c6c5208bdb061e09a45228623183503165c689910d320aac6dc8dd7140618142be898717e60c6c520864f17c2102c4c88699171a0aac6dc8c311406252451e84fd11f604f430287530afa0c3c522862b0636016c5ed81a904d2056413288ab10f22fec2cf86c7095204ac0e38a110a322dec3b8407993221d4c2be8a3d055a35dc4a4893b128e2c0c03c8a410f8a16a427e80c5132215f43a98a3d055a252449d8b0300f229044cf87c512ae14a439f8765018e10b468e8a4513e636dc18d882705c6016c05e842b10ee218453942e3948a102c1718a4510ee218453942e38b7623243d683091486234c29e40c7947a26442be8753055a252449d8b0300f229043e284fd128e031c3a9894912760b8c24d8d4b148a27cc2b440c797aa15ac02d87c7063629142e387c8818b04f452280c510ee28f409e85c710c221bc68e8cdd1486016c6b782e7035209a40b588ab18360d045658315191a3342062c837018a05ac0ed88a310a1031668e840b027a26443e284fd1276252415687530afa197416e80c501d602f407687bd0dea284424940c597aa107c213842f018e03144fa8493177a) (ReplayFast.packedGroup 6 0x2eec64e401d948a2d7c521818f023e007429e802f00a60f9c1ed821519b500760c78a470dde29144f98b5f1486055400e8a40831f1ad43a18a4516be290c4c8818f073e1c3c5bb418f948e1bbc52289f316be290c0aa8a410f8a1d0c1028a2d0d6a1f14523899109fa101c4f982b5087214bc0b889bf031e10642008327064a22841ae894b04f604ac4d786c5092a15d417a8e0f0b8e076c219420597561ad452386ef148a27cc5af8a4302aa29043e2899109fa04f41588219148e1bbc52289f316be290c0aa8a411266252435a87c5132213f4203813d039e09fc04a8b831ada081210cc06101da2c440c1c25901a105565528dff1a92109402c821917d2252421e8ac31b69007615886b50f8a291c4c884fd027a189c0268053148a2d7c52184070f4a007415a815d099a2ac453e841f036e060c14b8d7c803b1ad43e2899109fa04f437789331756252464d86f5092a124c10b820f043a055c0aa8db3003a0bbc1a74cd194860c1c27d8407148e218c0aa8dab02ae0d3c0458db3157601f41a982e51ada155c4a4899c94df1d0c35a823d126516de21c84cb89e2132a083c159132213f40838d43035a1bd41728189030611b42db894914dd1c3e13f857b0e1d32c646989648ebf0e845dd86e3195632ec67c875e920326443a1890098e30a941134545880e0c1c2a24c4b81da01342154be989f632c20adc4cd064a2fa2072ca4301d60244072807d15750496092815b093a358c1a7401d880e00725d5ca45140607cc66848d185ca2872351cdd11ba6208446886a2875b0eb4638493d927a36ba3aec64511d115163ae834e803b00742a247a58eca29123afc3a117761b8c6558cbb0f4a2eac3af46d190421b4462549e99aa627a2684ca41124e20ea03ac0a300ea150a67bc51d19ee1252681ca4713e62de2663c0a5198d070e09981c3035933e65e187a483b717a441f409f813e301208fc1db087a047a673c43b12ba27ec6954cd7814a04f45088a9699a32c0c6db84328eaf0c3c3ab41f38e8a0b8c03981f286471824191431d863a0c840844b358116034a409c52f15c20c9c49848099c5211543ad8c010c8a154440444c990ce2cd220cc4c90a1a10641444205840a0d4a393ca390c221ad41e046b38d661c9a404ce2903e203e440444cb8996204a055c0ab12511f9e00587e69993354c5208d690faa335a557cbbb0f2127a66ae8c9e8b0b016c2c24901920227a249ec4b5109108de11b85368e6f28545e187368c6b28e430281eb0c691af649e86bc904f1ef455788269937008400f80191ace28e2643cbe50cee2f8a402c04d0cdd11966b48a410cf2201222bc45708c931de35a8b0317ed30f61718c148bbb27f42ee4bf7928e10cc3818726977f18947148d69148239443d48679100a19146434ad598ea104c424cd5f1ae621220c8c285007a06424afc2a51b3506d637781b49233008c01081f083d307940f486da83df07b40f786da922b006400d81f0914b045c2bf483d8b8210e428e8148902f195415a8478900b33543ea4765948e1bbc68647639a121ab23afca150e6f2efc50e47338a3a1a9a0fbca61085507ce0fb81f30e791c2630e84dc8cd7016c4ff86268caf32f468142c393c22184452423984720b0a327ccb917e519264c78dfa8c7f23d46e6463b923236ba31ccc5d12bd18d60f6883c8bfb1bbc523459b82de2f7229acca317ed127e53488cf0892284c62086e3115d112663b88ae821337fc1a7407380e614bc399807302120aac09e85a904d235ba039c71700e501be212806f13f90fd66d38cd48727005c00a8acb19a50e3617682e710090ca663f882680e701cc02d8958857329143b3875f0c9e19242d885fd05720d5a18ac8ff10861ffa121c915071901be03780dc813b18446044073948a1d142da86b51322090c2cd8745148a042461e859f025614d435a857d13221b1c16882430b6a1f14155805b148e0d241a689330d32252422480730f8a0d244ff82ab07360e7404e8af31479027609e843480e70e4c1f883f512920b9c196832906560c542db87ab08de143424e8427083e26bc0e3866f04ca2bcc04e807306a50e4e40b899f0a52264435a87c50afa1d1431a880111fe216417687b50b72144c3848d4b093e0e4a2cdca431206291c07dca4310c2195a039c0fb00e514d63088a4718110d2635a899112ed0426523810914820aac02d82691b3504260848a410556016c62442b9918a19aa084ca41148a0aac3a2805b03c615f435a899104861b1c1a487630eca0ae42cd89a70e6e36dc2128cd1161a251464d8cc902e204221a4c57d14822914155805b1b360d2456a863f0c4618ec51a816b148614f44d68dcd080e18e21a4c7450afa1ad44c886c705a2090c520805b0a6a0d341a48b791486264435a8959084a34dc4bb4cd193221ad45208db7084a2ff4586897514b20422355c0a90d5532ce2198e0e996333d40b64caf862a0b6a64ecbf30dc632aa625cc4b1041326e1a289a2927f24fc4c34c998cf220da0d5ca1503552c066ae8ac6849b31dc58086e28487093412186c6943f371450f4bf798ee2fda627cc771971312e3698cfe9147325c4514c49827a13ec3134c3d8d26167a4fac31f13e92b1e3cd8ac698371a3c3664bd38d5e0d4231dc9030c7526164cf898512ed2a763498a9c9013241c66a880881cf)) (q (ReplayFast.packedGroup 6 0x277c3b841b18a4a10620d7c60d0d6506461cd8cae815702ac3734187899e0a420c0c43d03a1056e30f81b08227326423240ab8d5a1b8a03bca430152021c4f3401d803a01dc055815b000613ec09e8a47148a2de4430856716e632842558cb70afe2ff447e82f5054a044c35d86ef0e86037c4c889010aea33741a489570d8e0b341a282b882b7290c03b80ab00a213ec09e8407060e0a940ad8434822705646d540ab80ee13ec00e8a47148a02ac152862b0226340c5bc8861194232dc28e857f06b212a417989fa8227291c00e80ab054a01dc09e86ef148a290c2038307146a056c0d78113026207cc3158433037606dc09e84fb060e144c2b5839d010e0d4c37a899d05e20b9424689e10a3614641fe89ad07760efc4824113948e00740558a450c56044c4a4843903c61c8a089ca47003a02ac47d807714860c1c2038a4502b6257c02d82a5146a27ec31584fb095214740898947128a16ca089ca470c561bbc41c887303c616ca055c07709f600745238a45054a02ac6818b7910c22dcc65084ab0a3a15fc21984a905e62d4a055c2a5148a01dc27d813d148e1bbc5218407060e056c0558863023e15ac49889fb0a8a14f40408087011614b42938cd115761bd40c08113041608340bd8b9b120a12340af865709aa061a055c077148a290c203830702b60a9427d813d003a291c37787430d6a02ac4a488fd128e251411e8957146a1d9c4fd84a90a3a26440d78435141e113402d85b30bce25c443a85c514220d5c4ed89d50e1a0bfc36689170d41061e1aa839082b72bcc134839d135902ae5238a450dde267435a8743148626443874077815629043e2801d148e0a140ad8a4100ed056e47e8a450dde1ad4434899108662b4c27e8a37030e173a083c11f0872041a03bc11f00ee24cc083c52f102600540ad4077887201da055ca41003a291c52280ab10c212ac65b88688157007452382a50d6a290409e8a451486101c08380ab0f8a16a44348c1513fe18ac04a8b9300c2033a083c407003a291c37782a50d6a1d0c5208a4502e221a40c7895902ea0f6c06d80d71142064452389f3047a383c561835d020d06465588255073e36a20c7c991148221a43e285850d6a1d0c37788fd128e258c21985c70a82171453e8a0f0aa5041e19289be815700745238a41148a01dc05587df0c5610cc49940ab9486101c00e8a470dde0a9435a8743148a2904493813d0f8a16a44998869132229bc60a89ff128e171c2f3803d0dea09fc3878a11015501de4a48932807b33dc249401d856204f40c7801d154a37fc6a484fb1b7e218c37a895d092637041058cee803b00740c7804d03720ac40ac866e803b04f41588a470dde291400e843909e201dc0c7801d1a72057401e407794862de443089e10a3a15fc41e8a0b0f960bd410c8d06807b0a14450401d803a0ac452386ef148a041c43089e116e600f458181f319ae261c65b403d948a1e945208a47020e2de44308ca1007a36ec3ea8d530a3a1fbc7288d69031e284c00e862517a229a43838e7b1bce38a45dd8e0d0ec608743c988cf089222dc22a8c010eb633ac03b8407040901de4728da50a663324642403d948e29140838b790a3a21845b9818f003a04f4158840b007a136c09487ab02b20a140c883530a8e01dc06941079482063c3d28a470dde2914521840701d70a143e2813d0d6a264427e8107146e03ac048818701a5087662a8790831f24440c742199096039c2168832831f063c5528d4902aa063c6ff8a43060e2bcc4014155948e29144308154842b09fc2bd418f803a04f41588a470dde2914520821914862de44308b730a3a063c581895700e631dc19180a5152d063e522821914861e946d28bd114d21c1c62083a10f2622dc00e88cf194603cc73d8bbb0976127c280818f042a2ab462a84de842b29143d28a471cf6007462084bb01e62f441d08bbb093e08645218b791b4a29a446787070f2622dc28e8d691ca204f471b82b11bce08746dd82150f4a291c5228219148621846508bd101e600746208b79177639ec25d83a1093e369453488cf0e0e1e4c45b8501031e147452086b51946290c4f08861027a26443e285d509fa31540a4823b0ebd08566a9821501422a5a10ec023052d0866520801d027a0ac452386ef148a08745bc886116e6147410c8b0312ae01cc63b8323014a2a5a10cca47148a08745bc851d10c232842038a41003a081635a813d056226443e284fd043208121edc39d14590c9e5658856852f073c591421d9b7608745208bd114d2007462083a1119e1ad43a182b1148e1bbc73d87a5148a26443e285a91266311c0f1857d0a5207cc4c28c5513422c0c36384330b8e33644ab82d10b8601cc67f832708922f0c39b82970b150c9e52087d51b4e35a47288bd114d21c1c3c988b70c4a379c714850111be191447285330f462c945b78ddf1b92332468e8cb0852f10b4425427b89262ef423a421d94821ad409e82b113221f1427e82191b4e2f44534801d18820e8446787070f2622dc5dd80f30976127c2808d6914821f5446f864518aa101c7288ca30f4a189471b8e7b1bce38a45228dbb043a3474658421d9aa633244788daf193e357426f8a63170608564d98808840b124c25486f504aa10fa0c7c7ef1bce36ec5df4155948a2de4650851d17d100be5e88c410742) (ReplayFast.packedGroup 6 0x33ac4728533120e0b3420682b90c8639243898b6f138e060c424846717761d4c07b860d1be6216c28e84a8805f36942ea864511ca14cc48382cd081a0ae43218e490e262dbc4e3802f06122eec356877d119e2ea4089853505562f0c50a8a01124e1e7a02eca41136e0f7402e813d152201c410f8519148201642d383f101d10176579811706da12541b1805d06e604144d786f5032e08e21f8c0ef15410f8e5208a5b02110cb628e8a2481cb04f4552805901ca06a2017cda5194631041d78bd101e60e8466c88cf1752044c29a802f1786285440e82c68133167443089e108162644187832d15960f9c5208099133e26842e28417077f22ec45f85590c190d16523889103b228844fd85c1114a0fc2188c16f02d62592068c03917260342184c62b0ee5039e6338a1d032e039a175c42b0d590ace7288642855714d41188736818b328c46780c505f10a165c980d284ab31d45ea86e483ef0f3c2c78b6a836b1f144d441b18f5a1d3c2b186ca831f11944e3418d943e11fa0c1c7bd0fa9056e67587d482ab0efc1e28a50820f369c5218b07085237446e98b3912420f1c4f68864815b209c026c533099d0076026801d148a02b462b40cf8a322a82056c0cf015a0ab46c040cf948200740268a4510ba291c2b28567128a1c22056c04d015a2a940aa40ad809a291400e885d0aca291c4a285670c3a290426e4091926e34141a9404d803a01344a484390d6a293a026c10709f6291c00e86ef148a21bc521809102e201346a885150a3a15fc152813d050a110c554805713f632f2026c01d148e1bbc026861b12ae0aac0838743012205c4142805b09f6010453f8a350ece1ad40da8a430f4a291420384c5060e27ec3e781b102b61b7c0c6845b0305024608384fb003a29140268a470c361bbc4378a431a62255c155813d146a024428b850d0a2a2c242bf848f0566101c179845f13f61ee417580611ab60d3c12c8b348123291c377801d009a34c43d2861b12ae0aac0838a3514860c1c4fd84fb027a2914437891f0e86033c3dc8b0913aa276c35a851d179e02b44c984070ece06d43e783490362238c1888345031e290c20382e701221fdc313418f83060bb422d8801007a15d434b40ad9a6227ec52184070dde186c4ab82ab0f7214745848bcf015a290c20382e70122161a056c9d513b61bbc30d89570ece1ad40da891f10de1d0c4c887cf06922f840d888e306220d1405682ed100215d456984330e1a0d6c2b586ca831b04f448f886f0a461a5c01e41839486060c22e86f505d614f4054418388ee2f9c23840cf80c2356c5c987cf17c2060a056ca4308de32342c3818d076202b4067410783ee291c02686ef003a05c41528a41148a186c35a87db12ae06d40838767132206c40c78c1083ef290452386ef003a2914026861b0d6a1f6c4ab81b5130a1d9c0d840919486024405483b1073601f405780ad0a8609544fd803101a506c64378397122604b62dc812c81d70ab45368aa507b60c1c1a989fb15e6046c08440c792922b02026c04d018e13d400e8a45148e10e44378a43054a04f40b881b10a562b140728b1b038a22642168421014a26bc01e40e594da370402c8be90dea0d4c28e8519092a070417a81f6809b0074152804d01ca0f7c42540e5948e00745228a41018e21bc48d8439054a290c0d8804d0a5e0fa41ef8ba3098e039425986f481cb0ad409e84f11a3e00f428c8cc6809b031c5218a470dde00741528a451482246c437809d080e10e409e8a43036205c429782b50612127424b849b093211e4072852f09e205c4026864103660f8c0e280ea81cb0d4c0728a2712510c2615a84f1027a29043e18a43092a347c291803d05ea147428c80a50a2a0c2407780eb07c6258c27644b3809a205a24fcdbb06a90d3648384b2840b0b3424f40eb91360fec20f8a28818f007435a89910f9e293c27e8949055a04f4063805914da275c21288031b8206a461c8064818f007435a8991148e1bbc5278a4510de290c20389490f4a1d0c520809d01d6031c102870f14210196579806505e61252063c01d148e1bbc3e786b5149e251c4c886990c3a1cfc522886f19ca255c1a68397130a031c47385f08857299c6de43cd876212c451843ad8742299c1d643099482290c42d82bd0856312c30f8a4301220f3418446278dea29aa30fc05b1076154c1c58353078e18f2306cc450d1e254436645cf827a06a22e2c0a31b65133e4e384ce8b87259c15c45459786207450a82c7177514966b48a4111be1f52281c7a11445137e6a98a09192e2ea4664838106aa14cc6d78907193e0b346ae840d0c9e0ae45568a630c8626cc5c84355870237142998355099f241c5b784b3859a1c4c24fc40d1c92127a255cde71b760e042998907059a103415c86431c921c4c5b789c706aa37446e98b391b8a0f1c6d78a1d15a9129e2998b6f120e1c4c1668e490966127e32182b8890720843688c1a8893223c44a89ca8833317461d44018a0624221fec5031c790e7e59289088723372c6f043819b9223b21aacdc91bc10c9645a88b886471c1c45b400b801622da166ce7b0f010ae673d87a6852f025c25341df8d56290a0cac1df03290a4637683228387070c51e424d87420932142cd9b147908f66248a3c847737a41c0421d970a28f210cc30f169d07ce4c5848283a3))))) (q (q (q (ReplayFast.packedGroup 6 0xe44253402f948e27cc017434d9c6e12941a641f78f321cb2017c8610b81007600e802f02b2337a0eec2ad1b0106e60dc815f855a2012075c991148e25d41d986b10209039e2978ae081cb291c4f985c70765022e4a2894703ee10ca017c02f1292022c5238419148a218409e8439157213ec4f08c0d091a0bd42b38c7d089603aa045ca43005e10f421d84191292291c0458a451322039c3e687d306b60f3c5d980e51339022e5218407005e10ec21e8439083213ec4a48a47054a04f4522899101ce29644ba81dd073a022c0438d5b0d6e1ac42e3815f0766155c50082e50c591086211852d094108de550823719f9057e09e82a5148e26440828a591a5e30840af862c8833290400e8991005e25243e28a59054a14ea0adc67902b50fe61e78774877f0f3c58943979276329a1c7c52f195225d435b86b115ad0db63a980f686bf14bc56d4355948e27cc06243458d6216aa188ccd90efa2f442648bba818b031452342ab98821ab41d7879314122ea433c8dbb1ca20d540268c55127908e60438352805f007401782a50a7507ce3058b3283df183c599404d9b7629145318a15071e364402640819ad236ec0408a4483d32dfc60441db909227a20d8ca4513e620b44148a230d3d060e3818adb13fe05243ce410590ea21cc075cbfd1375039e1528a35069d03466ad86f50925031643783b2809b335402640819aba11946b9838106aa14cc6d7890718fe0b3448a81e9081a21342e14077948a27cc0ed402f932205cc0178171148e293c4a3869902de05ac522807701020314523886f02e605c4527894713221a643e78977072e2a444cf89a11052307c1df8dc71b7d031604183e2810301dc0178a451486034404040838c2a16ba040c99102e61f3c0b88a47027a25dc4ff8dc110de293c4a3869902de2a440b5853d060e101c06283e315e627ec02d891f0c4602040458083035202944a986f5007903465218077005e291c4c881730f9e05c44bb89ff149e251c34c88311b820312026c8e5009903160b78173060e03ac579835b16d501de0178a47148a21bc4c881730f9e05c44bb89ff149e251c34c83971482267c4d0810504c601dc5af8c1f077e14b429383e5018a0bd424a857f030636b2062ca451236216c6e3851d165501de523802f0f9e29145208a43080e369c00e810502e626441cb817112ee267c4d080e718820ebc62a8a4f00ba10643c983230faa35a46dd87610c4a38dc4ff8e291ca205bc0b58ccb07d603446a985fb11be19144728077132205cc0178a47148a21bc52180e5027d01de0628ba91992271c2688907059a103415c86431c921c4c6708dc51b5e27a429a89350a262ab4531814f00ee0d4a0c1c0a515cd04fe5ae8a46820b00745488b7c81cf1d5467f84830dae3502072c70b0e1d03460b7816b12c9026615c840c805f00bc3e28a410f9a291c3e98bb3148a02644f088610b8213ec2bf82f315e60d6c5fe856681331f1452087cd148e1f4c5d9810d132205bc548816b02e6290c29e840711f21fb41fc852704c6095c27d892515e60d6c6d9808b17fa10cc55d8a190d16078c2b0807d0d92033402f813f020a35b4248835306be23ca017c02f1aa6264400e817302e2291c4bb89ff148a379c7288ccb01322d7c0f98e2901a2290471b8dc10c4a039c0b5816f01a2039452082630a7a0c1c57985c481cf315452389e1148a21842ea8da50fde36ec62083af01ce2ea44678dbd0a8a0baa073c7e70bf635ac62083af18b6300432288e50a66241c166840d0572190c724871316de271c66a8b0103de1b6c5d3868f1b7a14d455a89b081cb00745488b7c81a300bc523809903e638a45228b5f10c2264400e817302e225dc4ff8a9118820ebc665899f13423154073852d0a4e098c12b859d14b20efc02e8419119e2ea40688819105a20a4072899710fa15d42f38a1a81a3354c00e8ccb02e2291c62a87e70bf61d6c3128e370faa291443087ef02e625dc4ff8dbb1bce39445488d69180233ac4728533120e0b3420682b90c8639243898b6f138e33243de8da513d214d42bd8aad132e12a4406881101a1039e00e8a9116f9034628e885a8133290c0b5816f0a7a0264131893505be2bcc2e2409982d605bc521853d01320b7c49a4099803a05bc5488ae880bb310466c877d17a20c245dd403f98ce31a40e68a1d038e0552017c40b148e264400e817302e225dc4ff8a4502de2a440b5827f062227844308b5f068a14b4293826301320174522831116be291c00e816f132205cc0b8897713fe102c13f89e110c20d1409e859d04c62a444cf89a1005e20b441483bf10b60cb42d8402f803a05c45238c550faa05cc0b78a45132225dc4ff840b04fe0c444f0886116be0d146158e290c4a296471b82630fde00fc6dd8de71ca22a4462083af199635a446f802f1ad2264400e817302e2291c4bb89a1133e05ac0b78a4504fe0c445af89ff08162784430834504c6296404c8c2b1c5204f434c859d152214f444e80e706120344254851d142228345d9858f03060bd40c8849514562bca0c1ca451a1219c42a9868f0361039e173801d02d605bc29e87d5148e00fc46f817118aa29145af813d0c4a167471b8ca310c21fbc6dd8de713223944548817318820ebc6658bd101e628b41d08cd915e60c9c467877701ce2ea417a85350cf2) (q (ReplayFast.packedGroup 6 0x24c6f38da7122a35ac5dc865d191e080c6a98ccb0bf6237c3228a4107a631043568a091752300466a8c97015e394455686251c6e127c6d78c7f1ae635744e68c550ef902be18f852f0c8d024e3118a4480fb010c51e88d31482014427d8425168e019c18e836680df1f3c4c888b08087291c521804305ce01bc2898a3d14720544201811d02fe024c1d880af00fa23ec15281cf0a8505fe520830f05ce144c27d86f511f60a9409e81cf02fe257402b8119024e0894236851b0a32120426b823706c905fe520830f05ce144c27d8a9515de0d4c08c812100ae0c9a0a8ca4300860b9c5208513147a13ec469830f060e100c08e859115e60d3c02b817f0152054419e417f947a290c520830711a6010c1738403023a0d3c02b8591061e144c27d86f514820d0c19e846d06d2049c5f8415186ce0f74152826e823329046cc8352809721bc4f98b1e8087010c52185131472012c08c812904fa07e208cc9910d6a0242025ca431482010c51e806f09f6046415287170842149c02541198dea234c51c86050a2616d42cf857d13221d1c35a812b0d8e0a9407e8353000a0b94390854b146a14f2087c113051503f60118d3b154d02460e784ce808b0b7c3804043948e01bc0218a3d11a6290451c8a43148a188c0a88b8f1bce36ec5dc865d191e080c6a98ccb0bf6144c6d386251c520f4c0228c5505d5011659c8ccb1aa635ac6478a091752316c60086450aa22ce4010801f1bba3944156852d1c6e241c166840d0572190c724871316de271c66a87d1039e04f411880a102d21464115404380de28f45208a39148613ec4698059148a188c6ee842514b6144c2be89910232008c021894909da0114086832113fa0f9c52c89f90c9101165208991129213b402281d7011a02e412b826c808b296c579826c8087144c1c48513179228f45208059084a0ab452d88d309f628e4176814b08d20d4c0998043021a0c844fe8b650a7a27e4046863f03fa02e407e82570365010e2898bc908d228f45208059084a13ec0a582ad0122264451c857d0dea296c46985a708fe05fc296852709c2138c022804316da14f41a789f91ac202340fe890d048a043a0a8c39d152504665218a4106a60bc469a8365021a0c844fe837f02a214f404683b680df290c03782e7147a290402c851311a60ab410c8a5b061e100c21285a7023a0fbc2c88339091501be51e82ad00de290c51e8a41084a296c02c8a3903ba0244291859f02561514132825902322bca2a2ca4100b21094469851309f61514133825b04022f1404689fd1a6a18b22a2c47f13ea252410e8afc823302345e2409191a6144c52084fb02c20242037ca3d14820164521851309f628e4156854514b610946c0811900de095c1318af3011a02e41a982e51a6a0f5c08e406f947228f452185450232234c52082ad1b02109402c84fb04da0f5c1f389fd00de04740a586488123255404889fd1a6909b6520842500b213ec69a821d06a504664698a41084a0ab402c84fb08fe2e3c1368a3f1a6e01bc1ce81731b9a26442be86850ffe1b1c68081188a8b28e451e8a43148e37741568a4100b213ec21285451b020fb42a98d35129215640b98a4e8ab308741a9455394820164156851309f6264447a87cf16ca22c41768389023115166ee82ad14b628fc0b9816f15e627e41ad8a391302224414a8a4f175a0f0208cca41161a0462295ca4100b22aac5868bf0823304641a9452394721d1c39340ab991e3104055850d8cb62fd21a2c991068a293a27fc2e30be913d62f68a3889db28fc2128d3714b113563e68594899328e4481857d0b7e172c2e983cf0991133e010801f0032144c2208b9902562cc2208c2ed082113264c88c471651131e69d81a8898b14f460143ef9486185c1cd80a886d710943ab41419482109418782ad04de1c741f78cfb10ee2bcc41a81170282145c27f836a896b29042128c3319f62d0c5ce44b3981e34d4405448b8e521bd45c3872e84070f4c19140b1891a2ae4245404b84fa04a40e78513060e05844aa847314ee02c42b5822d0476012c10186f505e20b94236830b09aa0552214c861073210a20b0c513060e25540b0428b9aba271c6b98b6f18fe31e414544a592920352250c3fd138d11c6201811c870f0c7c23f410f88e2043c17683870ff511fe212864688330e04253841912b6271a182c78f0609117e22f81a308fd120e4308a4485030a04550447f8b5a17fa182c3050f7d09b6289864712aa0c1c19089f904d9117e4f985ad0bfe1be422f428b91d22c1c299828a88f30a9c0e7801f00422cfc5458ab288ef144c4a0446f99d62b743f88a7488bf0e64628445d93a6215222dc65b1981063e6f38cd3094e36940c741db83b636ba14cc1cf05310a2e715828a831b11946f38e2913d229146d787ef11d231cc2998b6f1c5218941cf8e370e2639246dd818c8887154c60e8356858f1534163444184622f2a215ca81096910a6219858888031e544cd8d2482072644692410197ca2f8c1fe81010206271c5b7834c87fb2a04643884c85170ff4102c4010409061e04e8a4481770ad405d40819c5238dc312808082d3073c1c1891516d22e6208eca43073a1a5205dc187099a1e1c08e84410252144c3828169069e35d450286bf0142024c0fc828b017635f2040cda7010110666dd83811b8a) (ReplayFast.packedGroup 6 0x29140a08a3d1bca264400187c5147e0eac4bb8a4311a605bc29e8e511c6e369c6658a391b7601ac0f48a4e80d72ee432e8c8f0406354c2fd83d318821ab45048ba90eb6191451c857d0c4a000c7148de7037e332403541bf9b9a054640c87fe828328f46ee40f58f8a28e414a827d09921e24081406d8cc601b205ac52f0e2d021643d8d8680db1634260406b87022f445dc8a39083227a425384a10155000e5238002808704f4520830f09f60164212836717621ca410c8a99016a3014559847b0a32146c0508127152a143c11b4003948a000c5208043147a28e4430806d129205040e7806b0a5a149c07a8379048202142168151027a0a941148d2f044e145c28c81b3176e2d2c29b4085947228f452080430006050403580f50a4e14b4120806d0876073c55c8949061e13ec11e836305ea12142408c71148209041b98375039e218447d89f313c619c428b8b19053606cc10087f504ea049c57980850bc9054643083990bd627cc4f18b5b0e6a21fc44186f90afa26445fe880681eb29042128a3d0006290427d830f06ce08f2035ca390086000c5208a3d00da10ec0a081cf1292218418780f500d623ec22f85eb13c6224414a8a3903f210b45ad888710fe16fc2be406b89f601ac152842081eb010c0018a41147a01b421d8141039e218427d81bf05ea0bc42428481039210b42118a2305320a9410f8227111a08cc03e8151171603d403889ac8393290451e84fb00060c3c1b38058837f28f452084fb00060c3c5ce4141947a010c0368ab91292000c4308a41061e13ec64181dd00b21ca421282ad1762029432885a705ea1214240812706ea0dcc0a0852d0a4e090469785050a2e06fc4828b190d06073c5004141800629041878729084a28f427d804300da10ec0ee865107162ec424082f500b2169c64180a5055a252451c88610f1a0adc03580c713e6278c0a0831b0d0620fc43688db0d0a221c129406d948201b4212415195e6054207aca390c4501ae1bb8371054a073c09e86bf180a089c28c81b30fea09dc0358af280db28f452080031472010c18781c903fa0bd417982f1044a08ac07a852d0a4e08f42d38241039e234c19e806d0b2108f6520805881eb28e451e8043000629040e481fd05ea0bc41878225045613ec46983f307fe102402c82ad0b4e0ccc19a832f16da306425a86f508f603a415b80f5135d08ae430891f08be04f40e782a51119089600c801b0bc907f651e8003155501b619b833b06620fdc60c806d093206cc3fa41f987e60cda0e4ca4109f621841878a39190607745a380590e52296c1568bb1014a194437a85a705ea0e2c0998127152a0dd41b985090a1e073c67a851d15e21a0c2b4854d0aee19dc0e4852d120a090467e41c994721a14319873b11b633ec53241b384f20a0204fc09f06a505fe09984c68007291c0018a4482c315f44cc4003947a06cc001815902fe2382087c9910afa1d1c45585ce8007043c00d80191aa62ee432e8c8f04060f4c62086ad141211546ca8a39147a290402181b30c46379c3f78051122a000c27d86251ad638a452d84251b7605840b88af31ca20d6c0e48dd9180233ac71b88e50a66241c166840d0572190c724871316de271c66a87051b49072651c857d1322135448185bf099228ec2e9810d103e0d5c2a68a5d060906f6455815e8367043c51e88d3148201442128b4700ce0c742d3410f948e291451e816102b2264451c857d02e6010c48181b3021e13d412c8265172e025c0028c16821f28f45208a390366188c6f380430fde354c5dc865d191e080c1e9816102b231043568a0908aa325c0b88e51152205cc3128d6b1c52332c5d48c5b1802043c51e816102b205cc54881711ca206cc6658d6b1aa62ee432e8c8f07a631043568a0917523004101845518b6290451c86231bce010c3f78c970afa264426a89030c4a38a40de826304ae10a471b86030fa60c042b7863718aa0abc1ab877d071627346ae846f1ae636ec4728533120e0b3420682b90c8639243898b6f138e20dc4138da518fe144c48c8b98821f328c32d81cf19562fd46ae846f1ae6043c12b8e371b7623942998907059a103415c86431c921c4c5b789c7106e209c6d28c7f0a2611cc5db81f0821f073c51c86231bce1fbc2be899109aa240c6a986251ad622443428dbb1662311c26485bf0fa6172c2e9829d08661b6c4ce8897021d06f651c857d0086264426a84290fa613240e78684836728f40b0816f11a60f8a0bfca390c0a09f4094804310c2240c51e8a4109f615f44c887470d6a13d426a8c290af229fc04b81cf054a08f40de8c2503f6016c36785170b661a2416341619006290203ec49709a60722021ca3d148213ec021805100fa0ddc0498a4305ce100c08e8af302a3234c2ee409394820bcc186836880fb291c03e8a3d008628e45218a41060e13ec469809302c2099412c8af30b3e023467940938afa1d1c4c886b51156014428985dd03ae2554046859f025607ec128855c80fb010c48a8da71ad6354c6658bb90cba323c1e98a41148605440b08c410d5a28245d48c0119aa325c51e830702de27e40b88e51147201f40498de7040617ec46f8645155a18947148e3718aa263465c850d1aba35cc63f8daf093d05465218513147a2904021830711a617744aa84251c5228e4521804300fa))) (q (ReplayFast.packedGroup 6 0x1f82035ca3d004a332c5dc865d191e0f4c62086ad14122ea40018e371bba1f145e88c550efa011443c87a9011602ec6dd8a450fde02d429388d31596394415687d5015601ac5ee805314960d0c60c844f04f22fba035ca450fde21846dd8a3d11a600945658de71772197464783d30d5a28245d488790f5231543be862517a238a41a780fd085a10941ee8d6905aa0b5c33c82f519d623942998907059a103415c86431c921c4c5b789c708ca1ef46d2884900d627cc2dd883f11121c6c2e040fd9bce03d46d2864511ca14cc48382cd081a0ae43218e490e262dbc4e38465043213ec0ee898f01f901ae6478ca30cb601aa07ec2f31a2103d6201853d07ed02d64698acb1bba264472886251c5228fc037816f07562bcc6d284fd0c8a239405a40bb9bba28e40a08a44816f1e246a640b5831e0164212871d05e60cdc1b740ab85ba0cfc6aa408b948a2f446658c411772000c51e8ddd18aa1df4022802511a6290c1738403023a2b2c4c887c51c6e28e40458de700de02ac4a4895d14ae296456c8bdc808b2ee402240ab91a6290c1738403023a2b2c28982ad1c52323c54a80b500a602ac0b78bdd14960d0c64940b59b4e19741e98c410d5a28245d488790f5219145658a4308060b9c3128bd1069e14f442b83a901520d4c6b4846515020aaa055cb0d07ba02a2037c06f147d022e4698a431bba0b9c201811d159626443e28513055a21bc604860f0c1610cc52b8a59137628fc00087a107ca0fac1a780a90776330c0298a4b068602dc4e48353014a0f242ec406f82de334a012ca470006022c03780250175027e4ff8972804b28f405a80030116009403789910b2d01be037808b147a000c521809f0f8a144c35a8991126613f41528949027a22b451b81591ab608c40c48bc8813f28f403781291486144c266878702ba13c41528a7d027a073c0c28c2e80df290c51c808b000628f43a387c50d6a167c4c884fd01ee04ac04f8a390116290c2cf812b147a1ad43a380f700061f144c884fd087201ba04fc933129201ba045ca3d11c228e404589030006009451e857d013e02ac29787c501ea040c0b087df132217cc3c4884309921d643a881cf0b7a14e452c8977128e1dcc4d08ad70b96291452987ad08b902ae5dc865d191e080c6a98ccb0bf60f4c62086ad14122ea43ad8a3d000600940458c97013e36943228a45147215f44818ccb01c21f1407a8161132232442f9884309921d643a885b90156328c32d8629054a073c6558bf51ca209cc0c683ab103225da055cc910fbe21841cc8c89077e2034464409f948a28e42be890310c21f140818c9102c226442f9888511261324421876b0ea216e441a85c10ee60a8c573408b947a238404f8a44810b1f1447a89230c0e238c042808b0689027e6d38bb90cba323c1018d53199617ec1e98c410d5a28245d4875b0c8a28e42be8a430a2628f44698003004a1894714892701c2379c07e852f1ca238dc62a87c50fbe26443be8dbb027a0a940e784df09f60c1c51a853d069e0d6c04687f914361dcc33480ab014a1ac41d583cf15b604146ad82e90362027c1e485b081fb28e4001802501c2379c6d38bb90cba323c1018d53199617ec1e98c410d5a28245d4875b0c8a290c51e80fd147a05c4152826e81fb39443e2899118aa1df407e8307054a073c6e7826f06b61dcc52c40fd9b7638dc6478da70c4a38a426f40e18c0e3022055c411076901061778490804b291c0208025000602ac05dca39120615f43a386b512661a943e28349132235fa055c025000601040558a3d148602ec6c48513025209f41338b2d0f8a0d244998aa3094902ee0558717147902ae0128a390e8e010435a8a3d0006167c09580f70f8a0d244ff893312922c0c4c885b50afa19fc481806f14850246289826904b6099c0e18b2d037a2bf2037c513027a073c6f984410dea03f457e4041948e0b2c51c804112060094001857d0e8e1f142da81b502c21ad44c88b290cfe0b041648b21057625fc408880d0b6101160558b370089010602080bb148501166478bb918821ab464b89cd01c207b439b4041947200942cf812b0d6a28f44c88a430a2613c421c804102ea1c144a18091008900965238a45147a238451c806f000600943f788610f8a39445dc865d191e080c6a98ccb0bf628f45e886250faa38a41e98c41020605846f686ad18aa28243be8ba90eb603846ae879b15ba36ec4728e370282379c2998907059a103415c86431c921c4c5b789c719aa1ef46d28c9f110a320c40a880f1a41050664887c5123607bc0f98433137503866478bb918821ab464b8a39015606ac4e6406f947a3772035c255082500965238a45147a00940ac8c94804b36ec0358a390282000c3e28e511c6e369c5218bb90cba323c1018d53199617ec3128a3d1c520f4c620857d13221ab462a8c9714121df45d4875b0c8a00946f3806f060e200c1d58af314b225dc1ad8947103226941c6890d023901be5dc865d191e080c6a985fb07a61ab45048ba90eb619146dd84de804b2644293852d0f8a394452185131b4e0ab44698ccb191e0fac1f283d907da3024037877f0c1e182c1768433137602a454f811d14b2295c1af8001007e20641a789cd199227a40298025070236bc2fc80e1016626cc6398dc5022a05ec2688ce10699050651e8ddc80d7) (q (ReplayFast.packedGroup 6 0x1a4451b8275036e04c407d411d8ea6264411083cf113e1b1c521805b17b60c1c0bf81a915e622ac11c4105947a291408e82a5130103ee52185d709f102ae51c87530bae240c43084f302ba12b41ab40818282379c6658a471aa62ee432e8a39147a31541758793064617ec52280fb0a5e39442948105148235a43ea87c511be02044708a3c810331042be899101560d7c075877d062a369c4d089f313d62d2432281f70a6a2ea4040410581f614bc5238a45147a28e408288e1147904160f18991020a0ecc28e89f3054a04f451a8a01197a06ac0b9816b021e1dd431583e2835728f427d8d5b0f3a1bd468a40fb947a03ec52087c51322313452c4191932228e43a987c5148e175c0da84f302c21de42a682bb102220342d840fb947206445228a47023a28f427d813d13221d4c1528c83189a0164051817302d606a4623844d171e03ea08eca3903c628f4523862b04422ff45218307023a28f41528a350e9904761108a4314721d4c0b98c47023906464708a3c823b28e40b9816f02d6047429e863e815726442be87c50a5e240c05586f3071d050651c8a3d03220a9413a8295148a06ac4708a470a5e277c4ce86f30de22ff461389ff131214a451e819102821a4c07588ff13ee27bc4f586a114fd04c651e82a5026204f41838a3514fe15ac0dd808706a61bd417882e5080a0c2c246837b145d06ae51e8a3917be06460b98159179904764c88a390ea6097c08e415d8bae15340ae418f86060bec338411d947215f43a98b59023906364b087c706a1061e1a387c500e6264466e8bd281f7290c48180fa830b05640dc41698756200a0aec78f058505062be8753153a1a041e74137947217242ed411d86ae17442df410f83c626446cb41038d761f4c4ba40fd95d60e42073cdbb0701012e0258a4481c3292451e406d8dba01b205ac3830fa202d45b48bb6816b1f4448c81688123290c4bc8795120627743608bfc8117000c52340858b620cb4338407986c20aba035c0531619012617a888c808f14f420183fa802b24541228b4c800700940018a3d002a011c024806b00f20c5c0734079947215f43a38c29011501ae51e88e1008d012623b8a42808f000c51c8015004a28f42be80490f8a264402386050e8e167c2da86b502560a9427e813d039e02d42898091099e24cc4a48a9515de09a46ad40479322000c3e28049147215f400a8a3d0a5e29140358c411772000c0248a39002a31543be852f010a28f44698ccb0c4a38dc0128e29191e290c6d3806f01c201bc5218a45124e14bc3ef87c5016e02344a489470ee618042e38077008e0bd40c88af2808f29142f588d300de2b2c521840305ce144c29789910fbe1f142f7808d1292251c3b980470b8e0a5c5258078808f29144f985eb1486100c173851300de234c2978a95008e286c43a8297079a2b9a070cca30cb60a9405d865d07a631043568a09175221e464b8cab17ea1ea43228e511ad2119425540bb860e273a05bca45124e21cc281408d937621d42c4406f94860b9c2384049947215f400a8025000628f452287c5132201bc30287470b6a02d40e787c513221ad427e82a50b3e04ac0708513099e02444998949152a24e43d78afd0682043c024853c80df28f40018025002a26443e28a45147215f4046806b147a000c01280151472234c52280e114860b9c201811d159601ba05aca431206160442f8442812310e44f2406b8116240c4308c910c02172c2f385bf00d62cf43ac8751130a25dc33385b91342338a046c31702e212f2045c9030afa1dcc055406b94721ac41d583cf0ed2172c2f387150b7e076458540478bd627cc5658a4308060b9c35883ab0b8e2e9457382f50f4206441e785ef069e0a5c52583cc802b291451e8003004a0054035808b011a1f140198a3910c23244023894908762574063835b078604f41588719014625cc6d4866b09fd011e0458003147a009400a806b011a11dc51c8903006604f409b82b1008e1f142fb866b1879011e43084db06b61bfc30485cb0e2a0d3c3a582dd1152011c2e0408d88ee290a045ca3d004a01ac18b80e680d700540128003147a28e42be874700d6009451e8439099501ae49985f70f8a167c2da86b5132203dc4a48947128a2c0c4ff812b0116240c614806b0c65022e4c886b50e8e15f452181870f5e0d0c19588d30122166c669406b857e092c22140458dfe21d441c4015947a238451e88d30c4a332c5e880030faa38a45dc865d191e0f4c62086ad141221e45d4808b1bba394471b8c550efa01143d480bb1bce01ac006801503ae29146dd87ef021235a433c8ceb11ca14cc48382cd081a0ae43218e490e262dbc4e384651b4a14f40468bae815726443e28adb137602dc225406b947a000c01289910f8a234c565806b1292257452b8a5915b22f72035ca3d004a332c5dc865d191e0f4c62086ad14122ea40018e371bba1f145e88c550efa011443c87a9011602ec4c88dbb148a1fbc05a886111a62b2c6f38e510c4a1f54714806b0756098c12b8af312ee0b74055842507a20f746b482d70cf233ac4728533120e0b3420682b90c8639243898b6f138e11943de8da51092144c6858a95143a10ac1a940ab82de36ec6f382ad191e03d46d2864511ca14cc48382cd081a0ae43218e490e262dbc4e38465158e08640d88d5f199a) (ReplayFast.packedGroup 6 0xd4c5658cce81f729046b4815a81d71adc5aa40e1947a136c0c28782800f073c00340d594821f14422899f0a81034652389f30f8a264435a80eb0d322c0c4a38db712ae01cc0c6409b947a295c068406592060192048cc5f181102363e2816080bb291c43781650102183c5c64045860e2a6c51a89fa8013291c0708838800f2914523805d00121bbc51c8745147a0244046805d000e01145208932812328f4004800700ba1d9452386ef008a29040488a390e8a026c4a48b03128e03ec0ab80d50d6a017206ac73d00e60b8c21985c706b6261c05281851656147428a812508f2035207dc7c5148e14a43778745004a15f435a89910692255c43a86c7062a26144d082d10259026e520800700ba24ca022ca3d148e001c51c800900ba109402c8a8d0089024652386ef1472290c4f085d701362de4430899d082e10cc58188a9130d02365818947128a36dc1a883c305c601cc39e406d948e2b9431586b90d7632ca022c6ef03c61ad44c886990f2e00944ab8875127d009637781e312ae2ff40398c3c801300245208007148e022c49d805d126500265228a3d00ba022c0038009147203ec01287170a5a149c51e8159148e2cbc53f8691036e04c2012ca47127626744a7859e801301740458007148e24ec4c481030bea1ce435e4007948a28e402e8007148e0274520882f0a45001e2978007012228f2003ca3900ba02340128007020a290452280450011001e02e808d004a001c51e8a45148e28e40828a410dde36dc0c381a508662bd2003c52f147201740468025020a2904003806d001328f4278857d148a291c37787450a522c0c3e280090d6a264407b899d062a05c458e8a7e80db001c046802500ba291c3778956800f02340828a41004a28e402e8a45000e0116398857d148e1bbc3a28b030f8a264463080f7133a0c544cf89a105a21ed2003c10514821f546b48d531772197451e8c5505d61e4c19181f708aa237c620877d011a009451c806d17a209344578c0119d625bc6d38cc901ce01740398dbb09e204f421c8625056229145238e291bce38dc0b88045162207ac0f2844505761ee441082c50a3a271c5738007094d01160828a41147a02340128a3909e204f421c82b100ba291452386ef02e22c443dc851d020e290452380450b6a1f144b18c34820f061c0d2887308660eca036c10514820234012805d147a29144938a47147218ac31a82b10afa04f42788171035a26442c2806d0d5e29542c5868f0709041602e810501be28f2082c31f084a290c2978646820336ec0808a4481f7291c521890310c204743ca89dd0d8226244968b610dfa229c5fe8ab70c5d02461568166811b28f41568b9504fa28e402e8a3d011a29045228a3d09e205c44ac8a7f00b6291c3e0852f133615f43e281af062a17d43a3857d148e136449d8d9318c2267456889a113a21a82046c52f070e37e202eca4514720174045808d020a23d44cd8a4710de024452080fb11661f3c49d862313fe28f452c89bb131e0ab402c826b0c1610941f688e31b0212cc4eb410593361e2c3bd40fb9bba28f2070cafb0b81024651c805d0116291c0468091018b1f043e1893b1812182c4dd4091947a3772046c08d0a5e271451e406d8afa01b2046c05d011a196c6658c8f177203ec62086ad192e328c6558bf50cba0f4c5048ba91aa635743cd82030bf61d6c56e8de70116266c51c8a471ca224ec04884010f8a369c51e8c5516021df40738a591c6e200c4f48daf01fa2dbc2988dbb1b8a041c31280c4812328f451c8a4700ba022c07d8a450122290452d8140812324ec4cd857d14860244481886113ba1e540b1868d0d62235c1678430811b023429780e0811b291c02e808b148a04143e0899b12761f143ba86b70119041651e8a5b00ba28e40458a45020a29040a0c705026f2bcc401411d948627743f94105948e290c048886113ba1be452640159232005207dc8e1147903166528204815b1184247405d9472017407d8a41148e29146048a3900ba23d408287530afa04dc07d8a41148a291c3e182a70c1e28f409e8c13015a078c21980c5132214745008a5714b232f40c18b0f00a6339a082ca3d02b20a942af40fb80ba28e407d8a8d14721d4c1e0816881f7183c3058a3d00b2291c3e78433132225a452c8b0e815b291c60481650c1e0206523843306a901960ae835680bb332c6a98bb90cba28f462a82eb0f260c8c2fd80651ad229043ea88df0102379c5238a39127638a471b8625148a03ec620805d06122f44609824d1ca21f5c5d48c0119d60414293852d023a29043e28d530fde2d7c0da8ded19461cac6558dbb17ea23946ae89e9015904765218da71992039c24f85331b5e241c4f482cd081a0ae43218e490e262dbc6dd89c71ba22ce41fe803f08d504160328a410faa332c6a98bb90cba28f462a82eb0f260c8c2fd8d6911be291c522808101f601746208a3906122f4412687d7175230046758c131ca215f43e28991062a1d4c3128e37127638a42948de71b260db42d48c47134206443518da71992039c2538dbb138d03ee51e82a502b22fb2032ca3d0102252427d80fb084a0ab402c81dd168e04f46e08dff100601940d440fb948a28f4523808109f625144a38949147218ac3b4843317fa15cc08285270a5a0a9409e8dc1023a28f415284fb02b2)))) (q (q (ReplayFast.packedGroup 6 0x1cc6d0406d948e36dc21980e4808f291c43786ef13e6011c6db8b67035d00960018a39148e01b43028a3d148a18ac00385b7004901b651c8a450006291c3158605151a290403b8a39000629140368007147a00cc0ac82b1023e0a1c29e80811472291c522862281030e4c3d889fb083e109c51e80d901b62cac3378519173501de52188610ace32dc38186bb0b1e15c41d2406599a61c14565404d948e21dc1ce853d027e257428b8bea80132d2446382ae800701340048a3d1482000c523808b148a218451c892d1276073c2ad82a5131601940e7852f138901963ba811d0756086c2e58275052a2f5a004c007061e000c523804d011627745228861119a24ec0e78c21084a088c1538659001228f440185e502e61eda017ca4713c21ba4017404d947a332c0018a4516be020404d8a411472291c4308567009a189471489e1000e16dc0508bd11b76029c0f086f300ee17046f38a47148a27ac4f78e51177219745af8c410d5a21444678ba90a4a35a45208a390ea6328c2eb87ef1c6e001c29487d5120626442be84f30f8a31543be824d19562fcc07d867911ca14cc48382cd081a0ae43218e490e262dbc4e387bd109202a42be89eb13de1d4c5f18c870a0e19d403286d30d1e1b0a054c467103a2f0c50a8b490486110a053ca45148e000c430856714821c0c51c87530bae14a42798c91079e28ec1b6898504ba0b4c03280ab0ce616e2050c13d148e18ac18487df0e0626746108adb06a2076459589ff0002152406b8af3161d026e0018a450102291c1538a390ea627842eb8861000e14a411089910afa026c110830700a5026e57b84170fd222ec45f8a3d1006002451a813d00b205ac0b980b307c5021e15384db147a061409e80330a9232f4673856b0dea0b7435386a905de0d4a040c8e1147901fe0538b5080ef23bc48d87db18be238a026c00314722914026807f1482291c430892d00ee156c5d9407f8006013451c8a45148e21840e789e1148e041c49d8c21147a0a9409e8d2f197a06ac0b9857d13e101de3a980ea809b238451e404782ca0202004ca3d027a1442001ca43148a291c003800900060134022ca41061e291c2128995060e1ca41538a3d100628d4022805d027a13ec02c816b008e0ecc0518087084206a42d380e90a4e25245f48115019d017609b8a3c80a728f44018dff15e5013603b8a3d0012001c2db813d054e291c0018a45009a25241d98ce702de014c21a89ff15b61f12026ca430a26001c0048a3d00ba28e45238003148a026c1848dbb1b4e332c5dc865d18aa0bac42888cf1752290c08485250c8a01fc620877d19462f441268cab17e611940738d690cf216dc72882e70c4a38a471b804d1472291c522809b128e2514048404d9bce127c02685331b5e21242338b3707fa2a042c389c709ae129c29681008137290c2898a3d00ba290c0048a47000601dc1d9851d000e04f415382e708061f144c88a5914ae026c6ad8b0f0152014c09d4045947a04f41538a47008a200c1838d2b15e501fe4708a3c80ef28f40038a45148e21d443985b7079e01dc4a48775132101de5218513148a291c43b887510e60f3c03b8a3900fe251c2198703024901fe0038a45001228f4523887510e60f3c03b85b7000628e4087407791c228f202eca39148e29145218009000627cc06283b3000e1ba428a894901ea251409f8a3d054e0b9c2018753061201741cd839d15e6264403b8a43073a0e6c57980070686330c469853c80ef07443dd80bf0256164c4fb83cf0bd22b9c0968587146602841d8807f0cda2e041ee8d6480bb291c0048003148a03145218007027e0b9c20185570262001c521800905ce100c5228a4713e6000c37480c50a2a0eec05483b31472252407a894500ba28f43e2857d06560d041a1810507ee14b41d583cf085a107c661835b0bd201dc42082f5078e0f2c6a78b7b13f60d3c48e811b0222057c1a9413183ea0742096ca3d0396057a092c571020904261538a35147a200c183816b0612042207aca3d14860b9c20184db030a00cc08f853d03bd03165238a4510ea03144a3870308662524521887710e628e41e7857101ea144c082ca3d1472291c00480030ea6001c09e8a4305ce100c0548a6b0dea26441b684fd1be503d64708a3c818b290c0038403148e002400182e7148a28f42db804880bb291c0048003148a28e402e40b3947a13f43638977035226843504049948e1ba44f983b3133a2b0c43988750aae0f3c0fa877513260742004ca43147a03143e28007148a04140e78a3d0012291c49d898b0eea0eac52180b30d621adc2e382a7027a1c1452b8b11161e014c469895d159614f41a780f5085a0122062ca4114b60502059ca45020a28e452380c4801304144c58a4712762914003800914821dd435b86b10b8e278c2c487d9129a1732004ca3d055a262c52389f31276290c201830f084a13ec02c8219132a278c004851703b21be437d80b3061e10944ca8a3d131624ec38181b112f902ce3948bb114b6169c17a812d0a4e14b4120812507ee0e7457980b304ea10d40ee81b308fa12242cc8670825b09ac23f87e314b1049651e82ad0fc6128c52c821d0a5504764c583f8820f291c4f986e9001104166ee8a3c809304f416d82d7009102ee51e82a50175040e1d68a3c816728f421a80b30272) (q (ReplayFast.packedGroup 6 0x319c36a88610a9a19c45ad82f5085a00fc27d8057148e21844dc815a80af04ec55e807906c60f5c1f3810911a609fc0ab8089109e08343fa4009948601ac04a84070a2621dc1ce839b01c227f407e801100ae2db42c1806914820424216892b09f634d44128a1d174e19c45a082fd031e232c004855512161dba034c2ff108212c45d3400599060774002886110ee01aa002c737143a02940188a41084a0164001815d148e04145e18c6918ce1b540718141143a001439b8a41148e041409a800318ce31a436f8a63021a2644217897512ee0d2c46982f1134627f401989a7011201c4034876d02362aea0a0c4fb1a69038e520842500b2210441f88c10d360bd452184071322038c217814b1591046e17b8abe81c729042128bb080f3065c0ce8274807f291c430869d106a274c0a04031948e0414001827f178631a463386d500f2291c0828003021209fc5e18c6918ce1b54531842d124e0ab40718a43012a144c0708161006209a40b7853d130500c613b852d0a4e00c401f8aba80f3046c2f581630212290c035851310ee01e208dca47020a0424001827f178631a463386d514c60ab40718a4302ca01ac1ce839b07ba046a0b2c109148609fc6bd8121012a144c1568a47020a00c45ff8abb0a5a149c01f416390c22f02035ca43012a144c55d8935168a234201fcb45007d00c628988770a7a01ac0184161821209fc04a80e10a26101c1568c6918ce071c0e68abd027214b4293816f199a14f40aa415d8d6a05720afc003131624ec065877502bb0eac09c407980620bfc03c415b8bd6291c5e1854d090e27645ad814198d20504633415793fa291c62c83f682ab0b940aa83bc81c721842a689c315ce10b4071414990de291a0a0c91712561a8209bc105026d04fe69a854682771bdc08285c0827309fc2d041378bde170209ac911000500c65228a1d0e6e32fc2f18a4315ce025420384b0805b0c64018816f005904c62078288825b06c451e41258b022eea08fcc4f08b5038e05285e30cf6038a08eca4106fe367c1a9411b95e632b208aca47020e222a087c10f148d03ae32d8ca3191e29a41e9864d01d5044666a87d4821f041c2234109803a000a083c9f3148904164f98a44820327e46bd40fd93f229e41a740fb91ea106a07ac1cf0a7103ae1d088a281d3008c00f88d919d9039e6d280a880ff31544c887c5010a02045dd8bd10fbe0e64219857d0b2a0e644dd4077994a243c03b807f0819039652182df126903860ea8c2c819b101c066404d80a629ec02640b39a5202ca06dc8fd15a502a66948cd50151007600e8a3c81b3247c3038b3280ff0ae4312807e81af127409a40d59a522c04054c533138e2dbc04cce370c4a0262036c32900da026c05440d193221692067cb09018b21c40b6408b89ca1252004c08b0011005611f801480170f5400540bf989e2fca04dc9c701fa1fbc04d4049809203f46e2851e8167271c05440ab9482014c3ea409d9ad22904637809c815314cc5b78098814f12fc31d40998e260e7c04c40a19ad2076a04cc07700fe026204ec3290fa9026e6d38c6c80db36ec036408b918a2d22043c4f705521082042c65d05d628f2040ca3d14d218e203fce49056501f66af879a80ef3944166407399d60e02036c7c907010196322838080a733ac472404d8f922392024cc7f1b61011e2dd8084807700ec520404585c20c9a019c365148100be43c8524804b13a41ca807c8007000c5238025011600bc52189dd148a21845bb8a3d027a001c158893b0d6a262c6108d2f00662a5c03d822f0eea2cea019ca3d09e205d4158813d148e12bc41a8c211a5e07646958b75029200cc35f402f947a0114012808b005e291c0658002808b290452d8140807728f427d837700a2356c0498af2806705c4588402f800e16dc51e4025947a291c0128a3900061bbc52286b5005e290c4308b5f16f22dcc28e8b03027a0a944ab807304d2099c1308a01197a02940d5829117ee2902017c007147a000c0128a470dde28e401986b5148a00ec581895700e609a42db804510062fdc43a85c9005e1ad451c87450bee15f41b680d5134218c416888588077291c00186ef148a267451c8033000e00ec0018a45000e1bac022403b83a204ac2cf4033947a001c26d8a47004a000c3778a45008e04f4152803b147a0124023804d00061ad40038a47004a28e43778a4505ce2a345208403006624cc4a48b0312ae01cc133811f17ee14f443a898701c20294029807f0aad00ee521886113c22dcc0948a110f5609a4133825b197a00ec49b8d1280a7291c2e08a11010d013651e85b7000d011e0018a470dde28e451e8049000e136c5228b5f008e290c01982e7009a0dac52080d1000e16dc51e404980061d94522402f98d6291a012ca450006291c51c86ef147a009415680491486218401789e116e62844581813d12ae01cc0298a39130e029454b405398ee290452d8052809328f451c8a450006291c00385b7008a01b45818077148a000c0038a3d0b6e291c0228049147201b437786b5055a255c0398bf710ea261c05281cf11a601942a1816f03ce20aa036c003126501260038403148a000c1738a47147201b4581804880db291c37789571b6e01cc38f8c770d0e01b438181ae80ef28e40018a47148a001c022809c808f291c3778611008e) (ReplayFast.packedGroup 6 0x29040ec814502ae056c04f81630aea001c2898a8514862a0c4758997049e040c520801f1489040e1a98c170716025c0814007800611645228007003e290c20380950dc10786520830f150e15b41d2842500b619541f885a683bf06ec0a087cf1405077635a81dd129206ec52741dd811629040188a3c8377000c4888a3c800f001c0c18aa482f72f44079867c829306542b484588117291404540fb88760bbc24a899113fe25da045c4dd003a1f6c001827f1236052447180031486025435a88f711ea03ec02f81bb05ca126c564817b028e0f14077808b0362293c4ff89490929022e1498439011506ee35f81ba83b727fc09e8b9281fb08b463d40b5839e007405a402d98aa00b2073c0e70005033600e80fc80e301c451c40ab819a28e2026c04d0155075e13f800283a3303452341cd84fe034a098c5270261038600e80e08137026c52241c9803a07fa0e3c1d7109d070e00e850a837f00746fb41bd8816025426241bb839e1fd20dcc01d191e0f4c1ea828f18a506de1d086ad17a22eec0b4c7df02d1047e647811e836b282443c88d482d305a42c441b3910e2b9a0d8c7c5132225da0a8c82302a1039e0738494835f041c0d7417782ee2e220d7c165111506ae62a81091c05069662a8109191e0f5200ec01d000500860108a4680af015c52341a38d32291a00fc01f148d04de09b8a46825b04b45234107820e291a03fc07f148d036e06d8a4683430e5c52340918122291a025c04b148d067e4468a46816f02dc5234047808e291a0cdc483148d06666188a46832b2c8c5234193974a291a065c0cb148d06465698a46831f25c4523418d832a291a0c3cd19148d061665f8a468307188c523417f9a7e291a0bac749148d05c66968a4682db324452341699912291a0b3cb05148d059647e8a4682c725b452341618d32291a0aec945148d056e4dc8a4682af2704523414b937a291a0a2c6ff148d050e4338a46828324ec523413f928e291a09dc6fd148d04166368105148904d616c87008237144c57e41199292045e0188d69148a36ec60089b3015104166dd87ef18c9040e29f8a4482032ed43fa40ff947a206c158865e81db04fc32a40eb8e823112073c01d1bee1bd2071c7470cc1027e2fa8a4680f7244451e407998be01c60768b1680d714f4072406785421bd2010c1d90dee088a00fcaa51a2d006600c801f004203fa031cbd101e6040a02bc17102e60e5a020c06300ce034a01fc27f14860394080402d87aa196c17c4005800a28f2004cc0101cd00160018005021237da002c8d3178600fc6348c670daa29142a6800906b60014523802d026a2ab450e87370dea177c02088670fb62b9c2ec851d05ea04f4353809f0919010652084fb05e227f45ce4009800a00b409a8a47001210cc5274009801200b409a800515be2642004c003000a042413f8c67155a252402083eb00ae045c0e78df70dea002202bcbc3007e31a463386d506b204d452388d3008229142a6800507d60fa44a487e5034a068c433802d000609fc36f86d9155a0d3c4fc808912d6187402b81090936305a02bc00905ea015c0848df680af2874178814514821f744c88a4510ce25dc27e8c0f1342216c4f5854e8013002400582768083042452388d3129200143f28359007e00b4001827f178631a463386d5155a015c4a480050fca00b40018aad132213f4035808f00822872035c949000a1f940168109000609fc55684fd039e37dc0208c1680af0d3c4fc8089109e1fd4052807b143a1bd44c884fd10ce29142a6849505ea0bc42ec8a40808304f437a8040807f00b45238005021204d4001827f14860254070803f1486042413f835b039e01ac1f5892e807f293c21983590a7a03944fc806a805b000c13f80f4800b0014522400b8326066424840098336067c24840058006042413f8005005a2904005830f157213ec6fb80088017000c13f80f5005a290400281cf01c604d4002802d148204244a4899112ea1f4c5238699007e073c2c48071000637dc5318d5318aa323c00583d50c9a11546ca87370cb6328c6348c670daa33a46b58aad1366379c13f80571b4a01e40448dff0fea11446dd82351c5217845dd80851356330460080a881c701e400180890f6501e61528a3512b9015e001810904fe025402b40718006042413f8a4300d6025402bc39d01c202ea01fca470212000c13f81cf007d00b60028949026a000c13f80f50eea2642004ca41143a0a940e78c6918ce071c0e68a63155a0bc409e81190ca212340cb841d0a32241413b400580ae35a45208a13021204d40018a47039e00146fb8737143a298c0f8827f01ea0a9462a8c8f07aa193455689b31bce2f0c0058c4118d2319c36a81c7127200fc034893b128e38a437a899100122fe403881a109fa00b4381896506b6177c2a6834f15ce0bbc3994071881604f425484910a3614640a2814716f601c2004cdbb027a000c0848d530f8a16a422a84fd11be12a4248851d05ea002415e8bd1102203ac60080a91b4a369c2bd899680e3107c21b40698eea264202bc109000637dc0188a1c807f218443b806a806313ec6e0400985ea051c0a186711182290c2038ac8800b073c5238003021209fc0188a41000a073c0188a41148e0414001810904fe17ac00481cf006217ac5208a47020a000c13f8bc318d2))) (q (q (ReplayFast.packedGroup 6 0x1b1207bc475093226bc5bd813081d70c445234097812e290a071cc8f1946196c00740d7955e28e200ac01503e1026e58d86be810b02145224083884a013a01dc00d148a2d5c496813d09f602ec01d89491b82026c00d80828077003409e84fb0e6a147405882f1001a29145ab8c37001213ec01d409b8dea0d4c093827a8077000c152827f027a042420581cf08b200ec01c8b931885020e05d8009148213ec6e0872e80e302ec0068b5700122904187809b0b46041c0638569152a179421240098006032c0818c411c5200343f78109191e1ad40038de7017636ec03886f5036205b449987d518aa27fc08b894901020414096800901761bd40878105001a2d5c08186b502ea06c44c889a1133e04940418d6902321e14414835310b60e2c0754083801a040c05d8c55010204246478c4102da045c3ea83af07a60c8c5e88cd90106237c06b8500810731540818c4117a2336400680bb01020424647816d022e1f546a98dbb16ae1fbc71480071bce038c5318247152a047c62785170a262ddc6d28ca30152020c33c40e398aa040c6208bd119b2003405d80810212323c0b68117000e000c6a9840b0faa36ec37a810f16ae1fbc7148de706a62fe426984d7068604f4249849105ea00fc07b8109020600345ab8c8f188205b408b80bb18aa020437a810f1aa604f424882f5007e051c00380030faa26446dd81050fde1ad47148de70b4606142b4873708ea04ac09080e3177605ec33c80a91b4a34740de40f79946196c28d85191356020c530867914e202a42cf8da50256046a004c125025e2f4446f8cd900d2298c54a811f0a260022038c0030d6a04f40658103081601c43a381b101ee27fc6f9406981761bd4034812d81761bd40878105020604641a9838b026612446b4800d16ae1ad40ba81b1132226844cf8785159a03ae45f88bb01d50496499800d02da2d5c0b288691a8a027c0c885e70366170208cc0311ad101a635a80691322043c08c800d16ae249c4348d450bce04f401e4119892a003408180bb18aa02046dd8109191e310435a806902ba045c0f88b570fde38a43128e37000e379c00182f5007e30040548da5023601cc09580e3177600140bd4117801a2d5c1d783d30c9a06dc504403f800a323c08f811703262f4401f41179946196c451410f8d6a27fc0d841038d6a040c4ff81b0820724cc05d81030dea252409e8d8906a6053c60c818902fa06b2082c51d027a124a081c1590d6a06c44ff82a50a4103860068a451b761fbc05940d7800a047a05dc1bf000502e64c881510b51026e006814116e2043a039c67900e502163f78c62809b014c611804c80a729146dd8052810331041d78081010a36f45e881250e6d01960328bc70eb900464698010812f3694082408b800a19f2039ca1700d901be579813880a7014c03987ef07e901ae6b4809d18de026a01fcc41077100666518b26801f26ac041400d947a0424006806f012e000c5218095011609fc0e780d7054a2bcc6bd8acf14be09d2006c00d14821f546b4800f0356354c2fd88df011626445218003080e006451e81090a26025464781a518aa38a462083af1b4e001413f81cf054a36f46bd80f5141204ac3ba8ba9129200fc08480b9000e167c6f386e100be045a01fc53b00d61c12007ca430006101c00c8a3d0212144c04a8c8f0356069462a800d1ad22904714808b18820ebc6d38ccb000a09fc0e781bf1b7a35ec05c81f1141204ac00781091486073c001827f1af604ac04a80d71996025c045806f159e167a007cd530f8a167c0038a0308aa2eec370805f1bce237c3be800f189e116a007c0230231001e3e780071405003600180e1148624d404a8513012e003451e810904fe00fc4fc80cd08a6118c0e481c7027a082c247400d9486003400780ba81cb04b42d440e194860e74001809501ae02ec52140d784fe038204bc00314860e6c072406b800609fc521809501c205bc0358af2803305044c5801912ea075c07a40199486000c203810d01ae025c5208a3d021202540a0808b131609fc10a81cf054a02e407a81c903f60064423812b0d92040c51e8051039604f40d4410386a605341ce839b082a149c29683dd04762a3a06bc5131485033e0cc813b028a2ff204bca3d0282262c0658041800609fc0e782a50eea05cc13a403784fe01042d38037006a0732003c15d027e001a047ca6d0189001e30e80068117000c521801d039e281a041ccbb000a31d202dc4b905e2125200fc97715f225cc6454007800609fc0e780070f9e06ec1a489ff140604fc4a489910d6a068c00e81dd0006022c520801f154a016c5218407012a144c5cf8d7b0256167c370405b8106291200fc00308b2305c28b808f019d001e00387cf03760d244ff8a03027e25244c886b5034600740ef81dd0006022c520830f01ae07640a2815702b6027c0b1805b148a040c0018a410a262a14287850914862a0c475801f06a6031460b838b0a36025c0f0853e82072a5400c84590a6e007c2d383df14e5035e0458a41061e1f3c0dd834913fe280c4a4801d0006040c28b8513150a2c2452180d702ce073c2168a830bca28f2081c00308161f3c0dd8a03027e264435a81a3003a07740458a41039e11645528a450106060c52180950dc1001e3e781bb140604fc4c886b5034600740ee80030116) (ReplayFast.packedGroup 6 0x21a43e28c55005a2064414814b1882036c0408455011a112401f8da5001d00d60018021148a007451e84fb00b2109452d8035009e0d6c309818f0506063413f808711a6105402489fd0a4e08ec1b3404f806a28f46038a5b148a13ec09e82b100b2109401b873513ea1c8c28e8d3506ba2a5c051804f069e05bc2ee404f839e0652025ca43001a000421280ae807b2d5c49680ce806f000c52d82b1003a25246a2803104fe0d6438c814911a6013a01acc070d6a291451e802b1322058427d813d01762d5c2128021028a04ec04f872317fa16cc2ba89490296194c3258997006220fc01e82f5093a0472015c2b1001200ec03881d90085003e312865b148a2eec00780348047000c106820f0412020c65a4021804210e4001800100420c7c2128aa5056a0a4c5ec809b004600ac297802080572fec4da806711ba0bcc15380750149008e0108a450046290c0cd85a3005609fc001402b96be000c277802b00062a9410b8211011d00ae5228bd9154a116428b8a4c804700840008425015d0086001803701762a9400680210dea1ad4015827f009636941838513012a02ac07780f100462f244c98053021a0c84217805b0e3234f2029c00300022a945e484251ab2191c1d183a703160e241a98dc10126139a011c0031b4a101c015809512f62914382800d060e066c35a8425129210f44ae8ca1133a27f45678055011621ac0118b63017203b2025c03718aa000c522802b1776018c5e88a690f2600746478a09039e001432d80bb154a003401080f9064603cc06b8c4f1982140401a80e300f6041c09483e10ad2048c58a81350ad500de00180bb154a003401080f917a229a40158bbb00c61e4c19185fd0b46323c65188cf0cb626ac6608501148a00dc183870500b900de6d28035000600ac5dd80630176003401080e3097628f462088d310c6040c1f14035800e36ec00687ef1c5238dc3d480e101aa044c6a98d6b001228f2015c2a7005500860cd8b71125a05040e8802113ea000c552835305e2109451e805909f604f40a9836e8057000c5368425154a00dc0518a45147a200c02c84fb0caa030c05e80c10056000451e842501fe037c6ed8ab0805700340cd804b129200ac01a89331a6900d6001810914da109404d80350a2e34ba025c109018a00c41098c168093000c13f81cf0fe900de6df8a3c806b000c2128aa501361ff41a940079bce00060018007000228f4152853b02de05ac01a8003000e00040e78a3d157a0fac1f683d9113a291201aca45123e0f8a014c003039e09fc00e8037182d007e01480028003007c0004029854a015c29d401f803e1f3c01381a08003000c00381cf0372007c0008da5148600746478005199638a40148a3d18aa0a944708abd051e14ec62083eb1b7a05cc0b7816b10f228245d48a4f027e057462f86151776214c52283e302f601f40e987ef0f5204441a780651b760214268809919c2371405380a10752354a014c7cf0002290c0b34027800609fc07a401f8006244451e4001800e073c51e8c0b0006001c00e827f039e025400f8c17000228f455e840700060b94520801d039e025413f87f5045a144c29683eb07ca149c1f683bd02aa051c275837c803f000c0008a41148a003413f80950f9e101c02f80d9154900060018a4504fe02540e78a3d001a14e40a182a50f9e246c203813d000213ec00f80610509007e00181bf001a007404a81cf04fe305c37a82e505e2370400f80b1129220a428e81d11112216a000c003000e00740e78cf1037e07c46658001034a19345d4865b191e328c1928501000a315413f8095184a31041d78dbd00321ea43e7800d01d61f8403e80530c4a38dc522891b080e36ec51e82a50a76015c7148539157a144c6b4809d00d631bc268806d013232040248865180605b40bf8a4f01a2252409f89ff012201e407381470dc100060018007003a02543e781cf04fe1fd4103820d01ee00340008b7d0a76009c01480d307b2032406c8a448003000c0e7801d012a09fc3fa820d0a26033400181cf003a025413f87f5040e083452280f7001a050c3e78001006a012c48f8889110204dc30c88e2806b000c13f801d012a073c07b853919e21f3c01a8407000500d601a849b01f503360d380cc81a70f9406e40358006073c13f801d182e30fc2a3803501a503de001800704fe073c13840b7932202da04cce29013103a66d280d480df01bc001400b85e610ec00540978006143c26b813080ef2dbc04b853100ed00ce66c877d00662f4205bc00304fe369443588930af6188200bc0b702d1004e0018013002e07540bb400f8efa003a052c0030a5e1992045c0030a26025421f805f01160d4a049c5190625022e35f87fc809f000c1588a4114b61094662804e80f73104045405180060a340e2810b01f900e62a180a5030d001e001807b000d00ce0b88bba803700ec0a28d4506b2168c27d89491b8205045228009027a0764003830f0006102c05d80330036049c24e80e9045e21c454a8aa7092a146428d850f03820bcc25b8aa1083a169c1fb8197033a06041248542806702ec01d85a309f625246e081451a8a0d640a0814b148a00240068b57027a076418780030d6a102c29b85e506a610b4211841d132215d401c802500a2024c01982f5107e029414f84b701ee04ac094812115c6)) (q (ReplayFast.packedGroup 5 0x2a46d28407012a33c46bd80690256167c02f4005800600040068015003a002c003800f1aa631041d783d3064638dc0028b57020e168c51e89110d6a05b42e080b718aa00cc03f8117189e047c22a872519920382004ca3d0002003c00189110011003651e800312220032000c0030002244451e4001802a003c0068a4516ae00040e78005199628f462a88e1051e36f462080bf003233643be8bd1002e2eea000c00b002a000c0078001003e073c0dc8005199629146dd8aff117a14b451e8c55051e05bc0b58dbd005e2824009815f148d004e5d48e29003a004400181cf19e206fc1ed8095080e09fc00d895d1aa6011438840018002000c00f81cf002614bc5c48179098623e200fc003001e369452181cf04fe29146dd87ef1c6e28f460580f50b52003c0058015000e00440e78c0b051e06e40028ccb15da315400f8dbd1c5200bc50486251752044c0594015803a323a008c00b1ad1003e520800b947a000c488800f0006001c546800b1322354c522800d0fde2d5c6dd8109191e31041d783d3199609fc0e782a5037e03d455e81610a4e14b471b813d09f600446b58015000a31041d78c551b79005650481b5002a000c0a08e290212002c5468a45039e252415280111ad62af429681bf1996354c6dd8c8f18820ebc1e98a09036a2ea400d801914b6008c0378089009100565d4897518021f4c2c48019142e008400d8e2916e234bc0e8801508ae0ca46bd808500ed006e00180070c4a38dc13f800d0fde03546d280950386144c05a80728023000c003810900162a34522800d16ae09fc07a899102c231041d78c8f07a60c8c6a98ccb0bf600143f78dbb01ca045c3ba87c50362206462a8ba90282265c6de875b1c52085400c80e88017000c522800d16ae102c4c8801b04fe073c1528097004e09d455e852d027a00ac4a4813f0062002c00184fb061e1f145fe835b00220bcc1d480e707ba0892005c9770016000c2968097039e09fc084841d07ba0ea40088089182e0094080400b80160394414882d033e00e45528051004a076c11988c3008d002e00181bf061e102c2f28029044a049c24e80890016344a015c02b0006006c0848a45001a2d5c0e7827f09f604f40a08b710f2a007c0e887eb08ae2a2422880ad174100ae00d8a45001a2d5c0e782a5004e26440b0804112ea1f4c2c480428017002c008401b8076051409d801b0e4500866dd804c801f012c5228c07007a000c0108a45180e007405d8b570d6a28f4158800f0b4606bc06381150bd6008c0728037031a0122007cc07147a29140158d530042007432d8c8f01762d5c6518325006a04942fb89330206) (ReplayFast.packedGroup 2 0x180050002032c0074003947a24440014005948a003c0008005000e040c51e40078006244451e4005947a003400a865b0022001c00e8003001e000400487d518820ebc1e983231aa638a431280050c9a115446f8ca3037e073c13f87ef122231544998081129226ac6608c011b76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000020000000600000000000000400a00840000008a0000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000020000000600000000000000400a00840000008a0000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000020000000600000000000000400a00840000008a0000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 55, 59, 86, 91, 101, 103, 114, 173, 174, 205, 230, 235, 250] 0x4000840000020000000600000000000000400a00840000008a0000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
    exact (j14.mp hpred)
