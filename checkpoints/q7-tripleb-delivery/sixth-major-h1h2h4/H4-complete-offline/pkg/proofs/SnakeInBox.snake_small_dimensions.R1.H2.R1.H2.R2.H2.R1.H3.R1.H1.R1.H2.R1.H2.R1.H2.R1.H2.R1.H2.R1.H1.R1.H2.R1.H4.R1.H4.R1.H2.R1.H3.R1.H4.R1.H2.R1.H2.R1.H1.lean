import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1be2844f897) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x6604c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744c821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1422741081d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ba36c668cb)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x1822c457891) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a23346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb4561234)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e25c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x15629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1822844f899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44888d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b448831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc39867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1da2f4568ab) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c43786d) (leaf 0x124898))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1ac32863)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c861) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1941a825)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x10c177) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x17627c4d81b) (leaf 0x13783e))) (.fork (.fork (leaf 0x10815d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4e891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xda1341680d)) (.fork (leaf 0x1622b454831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2ac4582b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2944a835) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ba2744681d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1131cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3345686d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2d459835) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235462855)) (.fork (leaf 0x104a07) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10815f) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x13e2444788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1da2b45582d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ba354668c5)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61d439863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x85)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x125643274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ca1d432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1de39c718c7)) (.fork (leaf 0x14227c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43584d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844e891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d416825)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea39471865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc48831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xda19426845)) (.fork (leaf 0x1722d44a835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2544681d) (leaf 0x139842))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c63867)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b839) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d2394628a5)) (.fork (leaf 0x1422744a88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb155b2b4)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd618c2582b) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107147) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde1ac33863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c460881)) (.fork (leaf 0x17e2bc5582f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb956b236)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d436865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14e29451883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43b859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1d239c728e3)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43582b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822c456831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2ec578ab)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722dc59837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f861) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12222408809)) (.fork (leaf 0x1e22c4578a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234466851)) (.fork (leaf 0xea1cc32835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2cc4a835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a824))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb355f2bc)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x1822844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762d459893) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0xee1cc31853) (leaf 0x12581a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x114195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0x18622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4b88f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1c61cc35863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x6704e)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61cc31853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239464869)) (.fork (leaf 0x1822844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c69853)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b44682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394718a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x118629450))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1e22c457891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023c4778ed)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1ea2e45a895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2844e81d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b899) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2744d895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3182b) (leaf 0x120810))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1c22844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44e88d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2b45582d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c437851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b897)) (.fork (leaf 0x2022043c841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1a432825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4d897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3284d) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844e821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x14224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1822844f89d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2cc52835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a86d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c48821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128820))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61d439853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x125643484))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca19431845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de39c71867)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227448821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x108177) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1be36c6b8d3)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4e899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x19a32c6284d)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1f636c6585b)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d459835) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462895)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239462865)) (.fork (leaf 0x17a2844e895) (leaf 0x138840))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x16e29c4b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1b432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x17e27c4b88f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16629451883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e43b839) (leaf 0x129822))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4e821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744888d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1942a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19a32c4684d)) (.fork (leaf 0x108a0f) (leaf 0x124818))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63d479873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x20238440861)) (.fork (leaf 0x1722dc53897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043e879) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45b839) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc35867) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc5388f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11a804)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1e23a472869)) (.fork (leaf 0x1c22844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45282d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be35c63897)) (.fork (leaf 0x14624c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x5b036)) (.fork (leaf 0x15e29c4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbcd722e2)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24221d1caff15861de21ccc2030e82197432b439395fe05340ee4381845208621b9c83912050dc64858bbf12110dbe34b832686cb2b6454f8a5715d50d8e5838a8f17962a2a1b0c9b9137607ba1afcabf160d0d6e1fb84b909090d664c9899916250d2625e8acf15fd0d1e1aa835703d90d1655c8837146e287a168c2d103d90d0e04c81d4864f19e44dd865686331c3c5d28708862f12e425d877e862b045c08c81f086270d3c1a581ec86230d4c1a881ec861f0ca419781f0861b3e6c7d54297852e37c2184c2971bdd0c1e14b8dec860b0a5c6f54303852e37a2134c2691a0d0c061348d0485ff09a468142fb84d23402179c26919fd09ce1398cf885e309cc67b42ef84e633d2172c27319e50b8e1398cf084f309e466d42d584f23362167c27919ad0b0e13c8cd4858309e466942bf8016332a15ec27d18f10aee13e8c76857309f463a42b784fa31ca15ac26f18ad09d613a8c46856709d4622427784ee30e2140c277186d09ae614828104d6306a158c281182d050657b8140855f0b2c21f42a588d20a8e339870c85431c4433186d4853f18dc31c8b12853b20ac51789ea853720ac51788508533381441d8e06852f37940008de68523225c44d8b1284b32bfc12c867d0ef50a36041807885131b545c086d2850b313c628809181222c1213ccccf04063342139cced0cfe33ba138ccdd168e337a136cd090d3a342a134ccfb047a33f2132ccbd19762d04649426181e6329a005c00b196e329c131800b04f609f465b826118d231e4645800b04fa09bc65b82611972327c6508c93190e31dc1428c6684c731f459f8c7e84c3329c62f8b3718c1002e144826504fa31ec13d8c6d04f2317413a8c4d04e6098c134826d04e209840058fa91f4e2f72005c00b17d509861308bf884e309c4601426d84da3042134c2691841098e1318c3084e709cc61f426584fa09ec137827504ee323c6488c7f18f231a46358c6118b2311c61c828d04d6099460c8c1b182a302406f8c06851b30a43048c24851309f413d826f194632946498283191631e4635828598ae313c5988c508507324c63e8b3b18fd0a061408c0503ea301a140c265181109f6637820d18e109ee137827918b509be13d827d04de09ac1328c2b185a309460c8c1b182a302406e8c0684fb09dc61d427b84ea312213cc27904ee09cc61e427984ea312a13bcc33000630d213acc4103fe310a139c26304de30ba131c26904c6307a134c26d04d2303a136c27104da3002138c27104e63e9c7d28bda84e7002c5f4427184c22fda137c26304d63072131c26904c63032134c26d04d22ffa136c26d04de3e947d18bd884df002c5f3426d84c22fd2135c26304ca302a131c26904c62ff2134c26904d63e8c7d08bd684d7002c5f2426984c22fca132c26317f609941348f9f1f3a2f4a134c00b17c109961308bee84c7098c1328fa11f3e2f52132c00b17c5098e5f8826195f62fb2005caf717bd00260048b7f0015097e0048b7d001509560048b7b001509260048b79001509160048b6f0015001e0048b61001500160028b23000d08f60028b21000d08360028b1f000d000e0028b1d000d00060008b1b0005080e0008b19000507fe0008b17000507d60008b15000507ce57e8af9161d07c657d8af7161907be57c8afd161507b657b8afb161107ae56a800a83d32b4c00541d994ca002a0ebc9a90015074e4d3800a8397213c00341a9909a001a0d2c84b000d068e42480068343211c003419b908a001a0ccc843000d064e4208006832320fc003418f907a001a0c4c819000505c640b800282db205400141699026000a0b3c81100050596407800282c71a4c00341618d22001a0afc68f000d0576346800682b71a2c00341598d12001a0abc687000d053e342800682971a0c00341498d02001a0a2c6550005050e3298002826b193c00141318b4a001a097c5a3000d04b62d080068257167400341298b36001a093c599000d04962cb80068247165400341218abe000a08fc55d0005042e2ad80028213156400141058aaa001a080c553000d03fe2a8800681fb153c00340f78a9a001a077c54b000d03b62a4800681d7151c00340e98a8a001a073c543000d039628f800281c7146c00140e18a2a000a06fc51300050376288800281b7001c28780048193001c2868004818b001c2858004816b001c28480048167001c28380048163001c2828004815f000c2818000815b000c28080008157000c27f80008153000c27e8000814f000c27d8000814b000c27c80008147002427b800a8143002427a800a813f0024276800a813b1394004409b89a6002204bc4cf001102562668008811f0b04002407f857e001203dc2bd000901de15d800480eb09f4000407384ee0002038c273000101b6136800880d709ac004406982c60012033c15d00090196096800080c704a4000405b816a0012029c0b30009013e0588004809b02bc002404b81560012024c0a7000901160528004808301dc000402f80e60002016c071000100ae0368004805301a4002402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9dc64c8c81056e167c14282b3050217541588c13164e3052131cc93192e098c13b40c198fa030463f4643849a087a320ceab00663ab231dc2db05be07b2069c0d3019e07b2263c533098d18e64ae8bc112c518de69d87191a7918d61f881ec8c2f002427542a38e220a8a2b9c3190ae61c540f945d58baa309a15cc2b9195d168e2d18f6e8c27168c7b64611857232c2142c28518a5167e2cf8c628c1b035c2cd460b835e2d240d946099cb20cc472d459b83fe0d3c2cd46079b161e3c6c6460592f600d44af885503dd180617082dd12bd17ee392819f03e600140f845eb9b9609446e445e99b32366c6c58d8d1afe2d746bb45e78ef22bfa234c469160517961a3848c8bc30fec2eec4630ba1176e54f8a991625174621e8b69086d14860bb822704350e2657f859107450c86295888484a309443ff8afe857f08bc10a42bb845e085215ac5910c310a0e33e870484fb05dc10a427b8cd6144213cc0ef0202220a139c389160909c62a0826f86422c0a134c1f50a41098672c83411cb5002e13885db04d209cc13a8ceb04f20aec15a800b04de09ec13e8ccb1976333463e828304c231fc65e85d118a1098662b8c6b04c231fc65e85fb18c1098663c8c6718ee323464f826119650ad615a8c87057e099464d42bb857e099415d8c9f196a002c66645db84da3452138cd271a4a176c1388d168bb709d467382f106020b561368d1284eb0b542ed82b9196a09d415d8ca08bb7332415c8caf194e331c65e8b4319750ae613a8c9d19360a0c13bc26b190509d613582b5191109ae15c85db0bba09d413b85d504d517761428c548bb7167c63245d5984a150461145d39bae001c6ec45b39c26001470a45ab9c420b8471145a79dc2267476f45a59e7e29547a045a39ed612847b445a19f16097c7c642bd9f2600247ca42bb856a323415e859f04f631a215ac2bb0b420a1415a45a18b3e319a0eac1d515fd167e62f859318c1167665d8cbd0c8e19040f9459b810a01e22ccc5270bdd165e42a897b0a5222122cac97b0a66214c442457d8a5a1b5a2bdc6730e1515e62d585270a4115de33f85930eee07522bac5a90b5607ba082c10503e515ce382814b0e1107760ee8afe8adf016c02681ac855f1184157448989122c1a2b6c5c70ad31fd430c44a1954a128458345618c3a151c2afc62903e51576222844f1621156e59981b08ab3078409d81b28aab0c540f8804301e1154e25381e5035d154606180c703d9153e20083ff03d9153622384511621152e58189a30649152644a889f03e50b861708b028a8f187409286188a8b085410f8b5f0f91150e24d83ed0919147e48683d9120514760f081da8a37078c0f845198c8619145894517946228b45158a2f03e618f431f8b128a2b3c8c5198f248a2725945cd89668a2306b459781b08a1f10f45b584388a1b094c0b582168a1719243258b12878f231c1e343718e8e1d140b4c85303dd00e651c8a35162500d64628034806f05a401ac85312bd00ce494892303e5009e2578376804b00d401b80330072000c013802503ea294420883dd0cca266c1b8431f863e2c0a269c99f09a514266a08d548a0f362c0f38d8c89a318ac31684d08a0b180430585f48a0724345c88906891f0fdc230843686e329444bd848f07b610441ee811f0a060f6c0b48371024607cc40e88531109140e32f81ee823f163408f83708a03297c27a44ff821604d40f743cf87da0f3a0b8c16910a625920b4c16902e2221222fcaff0ff6162c3a6845e89fb1c4434b86590da513ee2b283c889f31a7c27bc65f0cad134e40084d289d3224427444f5886e2dc421d44bb88c212ea152c467054913ce55f8361144113c67a982491ea913be3ea87e5042913b632f81ee87b304a41ec44e98c5a26aa1f0c7d504960f82208c7d50821139e4cd837089cb2a2c5db8a9089c739f474944e19dd6091477644d99eea136226ecb6d0915136e3c18afe89870fb424344bd8ba6175c26184bc88e711cc7bf44d988e63df226bca2d14562c4a26ac5af0be10e6634b86790731134e56f8aee89a32aec55a8b12899f130c30f44cd834606a444144cb8dbe1bbc36844c78faa16b42f844c5831e064444144c3970e188225ec5d30bae187a25dc3e5086d056636881590d9d0f6e09683da8957057c0ad86cc87b70f6c0f9445f88be2bfa252c5a90ac5128e0b0815d0d99125633281f289272c0c2338320891f25ec21884110805120624f848887b70f6c0d2888288ff15940f7447d8e76195a23dc49f09111176564845c88f32afc1b883af025a07ca1edc12d07b511de3898717162510a679184291e4911d64928b1288e73de412a8f7a88e3214c462881d103511be33e8a1c829305240a586cc88db1d443a781ee88d70d84543445f9582117633e8778883f230420f445795fe22e41d18ac3075e1dfc0a781f288ab18645ca861a886b1d343a581ee88631f542d685ee884f16d42f744238cee07ba20fc8bf03dd105e57f8783176a1dea208c7e50429101e3828ba90e0d100e2f78b950bd90f863f2821c87bf04c40f943dd8d9e2ea436643cf879e2c1a1edc1a103e50f660e581f287af1f541d843cf893a122a1e4c8c70e9a16d42b143c7918a07ba191c32316050f0e3a48b06877f094c10e43b192f616ec2f742cd859a0b1c0f642d185ae0b421d7c9030326) (ReplayFast.packedGroup 6 0x14cc5288884900b163415c480388b611023ffc18108ce10da3fecaff0cfa164456485e68f6b1f543da47f9820203f42f847ed8c4e15c42f947938efe1e4a3f4c66914aa27b23f3c9ed0efe03bc07f86cc8fb719d434547b98f9e1ed634c87c88f6311a421d47af8b0a189c31247a98a5209a23d3c6a50d4607ba3d1c17303d91e7e58984d7149227aa3cdc24b043d1e5e350869f03dd1e56295826889ef1a7c27b479393de27b4415866703e51e464f681a313cd1e3e4d789b103dd1e0e41286828f03032c358477f945e28c40f9477d893e1284243463587de18d23bdcb07093e12223bccb05093e02141bb448189022c1a3bbc28b04fd1dc624d848c8d7b21ec43f89e68d63092c117816b043d1abe4da89b703dd06260b6818914390d961458b0484bf25e412f87e106c90c1677d8ed706091aa67588ec28d4f0b9475046959d0e3a82349ce871d351a4672f8e7485330a6472445fb9c6a39222e9ce351c9d16ae2e985aa8bd736446d245d59b2236aa2d9cd651af516966b28d8084db09b469945a39a3634ca2d0c26d1a59167e68d8d2c8b330c0c3588eb286070b943578e9c85cb0b943548e8885cb0acc3538e7685670acc2f58e6085670a642d98e4a85330a6415982e5060637ea14cc2991c6d0ace2c082b30d2a36f22c0c4e90d26369a274c2f30d22364a179c2f30baa35f2179c2f30b4a359a179c2f30b42355a179c2e305e6350a171c26d05c634ba146c1ff00260c44146426d858209b468e424593060914274407983fe030c041807889f71c7c0ce85fa88fb1a8c4d882030cf2198423e44a5918215ac0ff87430b1a129227cc1ff0b0213ea133c203136e1d3c27c414784ce051a135c26b0d790a161358cab050a167c66142c184d60b042cc8cac89e313c42d145a78b4e168a35bc4f10d6d1dbe2d386b68edb3c7c798476b9e423cba3b3cf1f1e5d1d7e7808f108e633c04787472f9d9e0c22396cea91d7d1cae7538ebe8e533aa475e47279d4e3af2390ce7d1d291bf672a8e6a8deb395c73646f185fe390214bcdb1052d1bbe6d982968d9736246ce46c99b0e3672362cd891b3d1b0e6ae8d708017002c6a746bf8016353235eccab058109ae35e826b19091af66408c98857b3e0c15e43019f020af2178cf831f0d0b567c08f868183030469b42b1818234d2005c0c1001634e213ac2b11a3d030635e82d506020bc4060827519d11af61588d228d730ac469042bd9f0a0af2239cf7708e5168e7b385a28d6f3d942d146139ec6184a35acf610c2513c679e84f08b4f3cec278457d9e6e15f22bdcf350af50c2676e8308860f3b6c18344e19db213842d38ee489c3138477846b19d321abe74286a99ce61a9e72e85eb9c8e16ce14c8e3285ff380417f42fb9bfe0bea177cdfd05dd16ae6fc82e485330c0c2d585b31bee0a6470445b38b66385a2d5c5ab1c490a5e6e282968587370416142b79b7e0ada2e9cdbb05650c0e34a83030ba636e42f58dcc8ba7174c6ed46959b461a4e6c786919af217566b185a59aa6168669f82f39a560b8e1368d1885833304142426d8b3e09b417982e319c232fc160426d84da34322cfcca90b33320464a4281982a0a02186cc1305010af618682bd0b423e4215ec2bd1f310c3618685990b423e3a2ccc2bd1f2d13c62788f510b4a3d1a278c4f11eb515f62be8f4f0b4a3d122bec4f11eb115ee2bd8f4d0b4a3d0a2bdc4f11ead0c2618485a71dd10c262708ef4860f0c1c2d38ee6860f13847794305860a169c771430589c23bba17fc2ff060a0a6470843058b66387a17fc5ab1c590bee17d82ff0532383a17fc5b31c390bee2d58e2a85df0bbc17d82991c190bee2d98e1a85df16ac71442e585ca0bbc14c8e0a85df16cc70c42e58b56389a14bc29705ca17ac6ea42e58ba6378a161c309058617ac6e942c38ba6378215bc307056e17ac6e842b78ba6377a159c305056617ac6e742b38ba63772158c2b105fe030467282ee856309b46884285850a0bec17282c319c50a161368d0e85030adc2cf828505660a0415885d48af33d242348f4a845b08a41168598813307fc04c80788ab705dc15f45598e2215ea040c1ff010201e228ec7150af914660ff80b9013201e226fc1e10276156c2ac423f84be08fc26f451783ea15e227bc20309ed053657f814d0a39134e5158a2d0a32145a004c00909a511c600084708d1f07fc25243c983fe0f2212cc24d04b10a6e002829a864f080c193436f84060dba1adc35b160d1a3610a8b5304310eb61d6825f089e137a1ccc9bb073102de10680b68917122c5834485890a2c1a345c78115fd1a263be8afe8d0f1dfc57f46858ef62bfa1bbc37716091a0e000881a84930924533425584aa2b5a340c00510a1195e12f84de84ff000413f45578006155a32ac245135504ce101813286eb0dd4582437986f22c121bdc37b16090dfe1bf8b0487c709141f1437d86fa2c12329c23d0d2919460ff8078806307d401842c5800a0b12037c00300dd193e101865683b7076c57f431d863a2c0a326c25f15d50c961928b028c970c6c581464995162c1a323ca8f160d19160048aee8c232a1c583456395222c1a275ca8d160d121e5448b06859f121c58342b983fe158a13bc00909d5030616780c1198a32ec3178cbc84c731f42e58c7e8183184415c8ca704c60ae465386110182))) (q (q (ReplayFast.packedGroup 6 0x3c92506c837143d013e026805b035d012e025804f035d28262f98b810be9229e38a88a6940f1d1c3a281ee940705840f949fd9d560e3c75649f99cb227e472d49fb81da07ca19dce5b1cb20cec581433f86760cfc58849f9867e2c0a354c6a9060927de72d885e92eb21bc717456f92ea05a642a8168811f023c2b781f093c316f463f8265194e24cc05e8c93058127762da856b0e6e270a4edc5330fca1b3a4eac08f03e1274657f8d750c0e273e6bf8d94923314cc48c451b83c2146a4e6c34d093e12320a7caff11a6053c1ef445d88ba2bfa4e4caff0b1e1d341d149c5916e22ec0f749c39176163c15c42c786a20a1c16388b293832a8c49742d7830e003416b803d134926fe2e389a89153112445445e99b3617a46ba8d7e937b086c59c8212937726b44d5c77f144926a645c899b0c71269e3ef899e934b07b42a880308d0f1a6c2938268850b0a1434381f2933f25ec29985f08a2f1a6c28b40b9817202ec0f6499d82fe3c2a3e9c7d3149a19324cac08d160926465b1837a8b9b173c2e681ee931f19ac4f2498d88d2118455f8a2693170b2c58149898fe6179a4c3ca27174a28824c2c9e9173e27ba4c1c8390d0526062338b0292ff26d43c14977826e08dc0d549758b7625ec4af478390a61e0a46cc1ef0d5e23624b9c3c71525229634c86d487af14cc1eb488d935a2afc54941a586f60dfc042828703d903f644680fd034a07ca401c5c11009157e3f788a4833f110c401419d9a7634f40ce819f03e10476313855e80d306ac03481ae8237046c08e8b1092e319a452a86ce92db1fd43dc44c3960e126c26148ed84a2093430f446b960e2b0423548eb960e23b420088ea91db2c1c24f848a91d70c443bd48ad893a22b2414c983131e2c4a2bcc5791051169e2bc85a68e5f23ac397430591da23ac182457b8af215ea270c8eb09c11ae618686b88b5721442d542ef90a20bba17dc85105f51bc642886f085630c341584275861a09d2136c281061a09b2060c30d01810b961408851061a0b9474d429985020c34428829885e70c3414082f286070a04428830d06050ace140830d10a20acc73a45a185020c342d04581861a0a042c044e985020c342748da485c70c3414082e285830c3414082c084cb0c3414082648d87002c36146a7861a214414086a68edf15e43b744f18af213c235bc5790d6d15f62bc857c8ebf23b43af473191da1cc2183c8eb060d0c264758ed1061125ae4768efc82ff23b477f415382a604ca0bdc17b02fe07b24b3c185030e07b24acc5071b31254e05a853d0ac1251628e852d0e2a25124a6c7450e8e1fc433e818903de1e9c0718282928f1b5c4a2cb9f0da124ee2338183086d24de582808d095e0dd249acb070e922b0c3084933997a18bc65d49318cd619a40d9492f935a1dfc4f6492d830224ae125821a92331f7c36748e19e4623847924917849a02f410c491585020c3417186370a11244e22981770a7310e45ba843a8a4714e429182689223092c10e490f9c8a2c0c7338e691217182472688ef9c5e38e2474ce631cca182471785fa91cf11cc35a84d911d11afe3428baf0bcd1a3606582290d19152e41d854a80170c3435f88ef1a52065c473800a91df0ac40054197832e345a476cef713663be2186ccdd0cd6337a140c2810a6a0c32475ced513223b4a474cf890579239e13a80c091cb05dc220c461088117162e2853f0f29238e02a8025006123865228a4303e5237e1db83c11621143605e850c91bb171429f82688333066451248db87560e7a46cc82513cd235e2e085c503dd207e40f8afe8c37017430d41a18342063c48648d5834a0644486461b807600c2075c0eb01fe186a06fc0df01ba1862469c61f01d21862409c6290a5e204c468cb890be1233e315862d16251a3e31385850c3d162e2c5868e919b1f7c29984029197060412982129193294433483dc91870a2c45948b5910e066c44248b3855609fa383c59108a918ce38886730e0d06660cc8a1c8c6318cc3188b12889b05dc2268438916316443c248af866e07c2456c4b9091922ae388866305422e1436b48a988862c42420c24b1081229e38881f2914b1c4c38448a39586164448144299e563cb42148f131e2d0a166c587991b1909ae7458e9f1d69099613582650509228671c8e4c913f3c8c5228f24832f34ec0cb8d3c912b3c1c78b48918f3a07ca447c83703e5222616a8300909b0a0c33e884c90f734ec3928d3c90d335846b44859893a1232343cd8b0f3a36320a7c687029e179a42bce831d1521466f988311be904a648681291205089611982251621196632c864e909f2b0c2c88389029e1a1a426c0eb0e19212e57f87890fb5212632781ee908f3a8c75c484585ba1ffa421c25310830604109483f88c210fa156c2ad04fd20f607780e70c3520d6126821281ef1b3c07b86d490672e74368482f9e363caa416c27303e120a63b7857d08e61ad416a84d906011436117850c8f171e2c0f948278d2e1a6c0f748239ad235fa1efc59112120ebc1ef861e903f1e2c2c48686903b14bc44387f902022e242fa481b8ad60ae240cc213169e0862292c52504d1205e57f86710f121a2a0abc16302ae1a2a40ac6231722187207ec88501fa2232409c52f0c5217d2408c177101f1134287480d8c4e161c30f480b960e202624f82ce900f) (ReplayFast.packedGroup 6 0x1422361cd510d85002e6a8800b1aba35ca353cbd31aa2098c3af86a688e72f5423944d997aa13625f3cbd31cf12f966a88d5a97c735446ac4be197a639ea028c05100612f7e3398a3116d91e2e3c4878a856735445e982631c8a0aca473cbd50d6e239a5eec5071ae904d609a814513cd001e0038b1097b7365c6b085b297b32d1c4eac08d160917562ea82b680a704e45a4402b80a600ac4ea4bd7827e2d225eacf7115963dca5e9ce6f117a39c25e2cd850bd12f0e3d387f50f9107f62f98b830bed07e60fe81f903e1256657f8d771b0625625e0cb0709360d341674bbd8a36182a5dcc6dd0dc606625dbc99d1e352ece06480b50efe20dc4c34baf819202d43bf4bad945e27ba5d5c8cf0fba267a5d1c24d143608623d1c3bd174505e60bc87a29733137c5cc4ba98bd616aa5d1c04306152e7631a896708712e6628d81f1011606ca0d4ca2f130906460c881a9130d206612680d51031072e1268177045e02f410f41938326072c4c34b97898a261a5cac837130e072c2814905920e2f1c4824b8f94a610ea341c1ef138a1a0a5c6cb0308ce0b2c3254b8b85c21ffc58142c184c6329c49982e283bb146c0ee41a384c60b020c7c18f0346261a5c4c96b1ca12e1645e84c297031f0c6d04b7f8e761cf40f74b7d8c7610ea160c93305812dee1f6881096f307fc0f745c590aa17125bac44b07da10fa5b9c17716e3114c21d4b6f84a21edc109486390c621942f74b6d94462efc51247fd95fe1fec3fe4b69844e09f23d4c5b90f512d9e15b8d951b510876113821c96cb2d94308404d86ee01341bf44e18ebe138418688510502166476442b78ebe0ada2d5c75f0b550b0e3af82c28ddf1d7c37742978ebe0a5a14cc75f05310ace3af82b296cb2ec42b14b63952a233a5b0c5af16bf25ec4b44b5d8942158a24bc4970cad0dc642a837082c72b9c3c8816303e500be01781d48f37089c3cd4b5b94a614cc45a4b5992c22f2c4b24b5585ba2d4e23384f4969f394c4874b4d960e2b9445c8610969716b43e887c890d336642f4860710d12d2625781aa968f128455181aa8b6f14fc2db4b43869212e450f4b4188a605dc21c4b39925a2ce44204b3f8a0e3652501ca530896279207bc0f714061b5224cc4990cad2cee50e8bcd143d2cde4cd8b2a966b1fec33e8784966714547934b3191ae26a2457ce591cb609844574b2f907e2d442474b2b91ae07bc42a896496531b5c593cb850da92c961a88b0496471f942f747cb8f961f5c58943598e261c5c1ac4b21800a07ca4b6cae50e7e25b258fc1e103612c660d881ad0fca02442f745ed941217b42e58b18963b163430c4b1b95ca11b44464b198fca086258bc45302ee143a357c0a701561a5c32f86770d5d124e581830f092526fe57289be962b07940ef8b10961f08f41874b0d96060c94595826e96171d043a181ee961339642a48e5a9603198c3c487110ca51d7e6db87e51b6903063af80c115fa34c2060c0c11a912bf669d8d3d16b234a22dbc5b70f511abe357884895f7279457ccbcd13cd2bde11380d502ee190a57ac469086d01b60d5806d03592bce19b8b0295e30fec0a94aef811a08dc0d54aed88d2118451243b38b22234a1d2c39f07660e945884aeb960e0c44404483f87ee20fa05dc17901752ba605c828c95cf27a45dd89ec879f0f3c58345bf8b7e170c0f74adb960601841e9864a809707c428d808b008b012c0278045016d2b5e1f9813295ab032c1178214917f22fc1b94ad38452154410a4475923a11d2568c7110cca1b52567c08d03552b1e11480cb04292af6412880685071fec1414ab387f20fec4dc4ab183622ab659981b29553022c0f84aa781aa232a552c8b913362572550cd8b03f236321becb0506fa2ccc1bf4a9f895a195a365c215167a086a362c6cb0d8a362c6c68d831aee2d746ba4a9d8a9e121254ccaa313cd2a5e2f8812b0bdd29865838487176a158a52fcae5042924460c08910913b329c13182648e63396472d889c8203040407686208613135c5898aab13d105fe184817e85df0c2439842b7856e0bba158c2b11a911d7e0608d4a82ff05fc3af4a4d82fe3c3217fc4e11d623b2217dc2fb10a20bfc7214a4b85f638fa4b5c2fb1c791386270896a860f3b3418349b981ae293218dcb03144a288452f883b063525fe0598a4a92e308a410c48c385b20d2c4614471937220dc238495388a625c22e2c69b0b89186e0598952817702ec30d484f909e2bfa3f4c44b0fd10a36006828c87fb0b6c53042c787fa0b1a28bc53f0a2d200e45d8802918b23144bf4a938d3a1efc10945a38d72168a1e4c58f07911afe35f8afe95232afc2b14a8f8a6629441ee4a8d958613aa545c3f907f607b2544c0cd0ca12a1e583854f059d29ee12a88ce911714bc4454a718a9e09fa533c5bb14cb1fc43a487b48b7b2afc1b1421792ca144c2de821694c7112c21c4a6187f222ca52ccecb060d017e02f803088b3116432b4221845608845884a578cee1cd45224a4d81b207b2525c77f0cce27a2522c6610c9d1c3e5178837144103fe07f80e90e1d290e1288818947f19b432c4a3d845206ba1fac19103e50fce1f983f503d928ee1e9839e946f035c3284a1b819a03440f6472f8e5e1cc250cc33b13f22c424fec9fd160901160228049035d285e75a8a1392d63b1c2704a11947e)) (q (ReplayFast.packedGroup 6 0x18a42f84c8f8346323a64cc7e50be1325e29785f0992b399c3904c919752181c5ee4c8f8b46307a646cb7b1605322e1f6880e82af2bfc33e884d0bce1a2c0938156991322bc1068b0898cf319c75c4c23893a0b3a574c2d116810bc62c8890885b32c0c72286091845066616c8ae882af28940cc815703e50a16142800317a50af617882bc8e3b2bfc3f887330e39320e20083ff1905321e7af82cf093a30c2642c1790871320e4dc8b688507038c0728282972302cc5c84c819d6a0c1a615c0bd185502fe05f8a3a8e0b1fd43824c7f82ee2b5263eca4b1ca131ee09884ce98533adc1834b9398522c22120c241092d1c7657f86710f121c72424c7a71091136e5c984da966705cc5994c798f1e1e0c0f74c77957e0d2423d4c7590a611b2639c77f0f1e289238dc67d109a1c3438d81f298e3294c229859698df2a5c0f94c6d844e06aa625ce45160638ec6258e4d1c5e182460e4b3d82ee2da459e8c3298d7196c327430185a6035c06c854f16810b5616a830098d320dc59d45ab937216aa633cc5b1d4531965ef899b16da2e44406877e902f266c61c471d89b62e4c40b471b8e361c745894c638cb607ca5bbc80916ee11ea630cb77059d0b261648a3a985708bc0b58c2a98bf09942cf4c5d8b0e189262dce6717c9316674b869288f70d3423d4c579462147a495c16b1255315624f808d035d314e0b58c3298a338bc6254c4f81220ec2028c05103d9015e02b806e93a335846b485a513a131367528eb89897174c3098e450bf52f766b082f317522f7427444fb89f634ea519cf2314663c925f0c6670ca52ba61aa88b295af004c56b458b815a02942c546ef8026005457446af815e1d2c35742d78022003c16b42fb8dde0bea14bc29705f51bc637786f088e70a5c37842f188e60bc216ac47305a91c865f08720987f2f847484be597c23a3a158c2b117c903060608be4858736bc1614be39a8e2f8a58dc8b916352d6e61f8b06953b2a7458345b78d4a16da51fc44b16b525b62e3896c931326cc21e497f818a25fa24cc9b109311ea642a87a891871a5c51f43e987d2230a3ecc745136219ec27b41418cd605023a3caff0e8e163c3f8845c8a7714f430e45258a76149226bcaff0b22262213fc4d30caa135a04cc2a704fd024e042809880fb033c049807c8f372db45138acb0aed16ae0b5879a89d313a42d547cd8fb21f3426b482f8e5e3ae44174c498e661f22024c1d50092076a322cac50c89311e6ca85d4988b3a5c74f4c438cd606aa5c8c0b517213106002851a987f126c18882ce987b1dfc51343f3893a0fcc1674c3b844e086a61cc59115921a3c30f88d30efe2db45138675106e047261bc4df093e012a61ac5b50b7207ba619c2270435188e0f381ae8ac30474311856098633c4c78185150af130be40089a0985b14242d247058a7e1c1201cc62b023a18b4339803916d91ad62be857b0d692f9e2c684ce8d7f2bfc56485910ff619f435f46139cca2f9a2bac11d0aea17d2278cf070afa3c5c2788f2708e6184a615c253043d30a611e88ae8bd717ac2d54c278fca0852612c61b03e52cfe59f8afe946b293478d45eb913217aa24cc7350931227651a88ce81df03bc2f7450d913a068c2868c92857f154415f4c239c9a307210ec24d043927464e885071b2909ae731830717ce09aa610cdad0585307e6a28be290f721ec14244fb89f634f260ece6317cd306e14f877e858b0ca41624c198cea28c433387890ca52d160d68b45035d305e2848d6a913314242d948899cb2396c39888991625184e444857b09b3184c26c4c159c763932609c5b31751304674f8c0f9cc62f9c74543379cb20cdc72d48e991d22f9a5edc77f14451c7e5e980050509067669d8d3d033a083438f49d19ad635d44e88d7f17b5239e74f8a16856f36a415b407d80fa1942417ca590ece267478d8f2b0afa239a2c0c5810b5515e63b3899d105e15e2606c52f110d302e7918a331e49302638886650da5126633d8a44878b08ec1e284988d2302f4114864285330a641598691180f18247174c058bf61a4239bc7350e6e07ba3fbcb07069a130a322c7f70c89300e2a080308b1710d42c54c01827204ca5ffc24d01aa084a5dccbb9114d2ff633e8aec97f719dc3274573854607cc29e857297f320dc2814bf78e22198c36b414b946219945b6814b05112fd606a883497e71c5429686d097db34a45f640ef81de17ca5f8c749044e08525f6c5a117d92fbe08581ee8d6b13c430986b497db18dc28448e99c8a2c0c71d8e4d11d126864d0864497d720340f941b7836e04ca5f4c0b3018a199c49741b7836e06c2392c7e503611c7e38f872503e52f563ec84d297a7362c0fc8d8c9723047430d853d0c472e443114b33826e04ca404cb07069a2022028c02500a1088e11182430435259629985ee90a316e429485ee8ebf21340f946b588e6136444445999e263c5c59944e18d6a1362186c5af060b266c4b2426397a6354413184e085032f4c1318d510ebe0c144288281061a166476149159aa2098c48a457997aa15e2348cbd30d211c865e9872089c72f4c271426d84c609b2172cbd304c635443af82e48533098c6a8829885e7098c6a882f286072f4c6a882630ebe0c0a2d0c2630b4116061318d510b0113a61318d5109d10b8e13182e284cb098c13245099aa2) (ReplayFast.packedGroup 6 0x80410581b68d5b24bc3bf8abf0cca261432ec1a103e50dee587811c86cf08f4320434995362d8a191c6650511081635586ad0bdd067e4fa890282f71dfc4f5414591a607ca091cb0306462cb4192409b92ce10da03fc66b026e0f72027c65d02f6035406b80cb01220e6c1c885cb009e2c1409184af06ee01fc42c809a82472c1440589ad12a2255c048894912820b8442a8123160a024467d8b9f12ce0d2466d8d0e824705145178a31023a0d242678d0f093e048c1bd877f114e0d9c296853d0aae1f943fc4145960a02444c289ed1062059c1bb84ff0ef9026e4ab8951009e2c1c5d3885510a6051455f8562809f19741cd804f160a26b4405407f87360b3c06b828b1372259c1018139180205a40d681bf08bd013e1c8809109420e6c1bb837b160a05ec4a8865d1606035c170804f051626e44b3820300a604e427a819f02d206b423281090136310c110404f8b960e441cd80cb01aa05ec32e84a101220dec1bb807f10620b3c581894905c2013c4f3820517de118421b4bef87220244250839b06ee20c432e85cb1292032c06a817b12a20b3c1bd807f009e279c1028bef19562afc5ca811d133d34ae156890d957e2432621c38509cd2fbe1708cfa93cf20c40488b470cd6294414e899f19560472027c4a101221f9425e8b4700d2013c091866b03e2000c3bf89eb14a119764d980d701b2255c4a8854f0692172c1c88951073625244ab80cb1366036406b86350a9e2944583809109422a6c1bb883100e232ac4dc820300ca2d1c3f28227151e267c32e89d3023a296c38b85708cbb2c1c660899f02161344308464d8fc619321b3c83106ce310c4f34571912609221a4cb07157e158a0bdcb0312ae25044a885cb0ad615c40bd83491366032c3ef80d701b2255c4a089510b9603842f886350a9e18a4583866913822a8c5278a4909a2158a1a4c9b301961f7c06b80d90c6a153c583866915462fbc0b389e9035225fc3bf88a7023a14b429e8d2a82f7214c42a80d701b20e6c4a881ef104e080c4dc8b0507321f7c170878f160e19740bd8aff153a33e41ad83490cf2336c5ca82ad143a288421b843f193a2d4407b4d2b8ff2155a5f7c9b30a9e2c1c5858486828b05145f74045960a02341bb837b00d201fc0224d278fca1f5410c42459236265c12242918522155a692c66b0cc206c2336c66d0cb62122691c451153d34863f2892c9a3f12e44e6482d9d5a27f441646218cca24ba2e1c11d03e6161c31045698a7e170c2b44d1d914e1b4a68dc28706ed0e8e3a58251049a19dc1d14d198cba246268ac08b0359344e48e86549a2314cc3f185f09a1f2c1424f834d06ed34363e885f10be614bc2b8877e9a171f5434c89449a131a645684a8d8cd22a8c3c841dd83ba2bfa49acb0715ca22e45468bcf1269341e551864894e329c40f6451981061462682c669154627b2681c83b0c953406752872d0e5e1d9c3b782bd09c215f47958f1b133a29646228eba99ff197c1b744df844e137a67ec0b10166152267dca53087133e62508aa3059d33de31b8c1e99eb1a7421c4cf38c76123a567c229093e2b3a493c49f00d105760b0815d0511247e48f892716252fde3ef8bf699e302a405280a7166d33be412898296eb11a45ba4ced8b8a0e640f74ceb92f6204a674cb070e722b041b14ce796061184155864a85030a0474143278e9e0c9a672c091011a0f5a671ceb714253386147830a99bf2a5c4534cdd93360dca66dc831051629444f34cd98fca06ba199c333162931b63358c6c99af19a454c40bb8c7602ea5fdcaa3111b22e44464a1d88d2118433c8a1c8e6b19e4424417b8e6a2fea02fc17b00bd2646582899106f121a66b489591b0a21a20eac67f0cfa075266ac6991155334e2998a510db102fe1d580be99a31cf415c4b6b888e10ea274cd7709d12c9e2c182b8863b2c0c18e8b6b06451b5e23b86990dae1f2c59346d78d3211dc36b4ccf801a0c44042865085e3266c1784b4d960e2afc5a64caf958216143c241a7834e1b2a2edc5db195d333611489169997358457f8d770a0e0b92609cd6115fe35dc2838c1291cb114c4724cc9869212e4663caff0b2232da662c9670d21330e29889469893171c6244cc182d22d8265fc7f50f690f461e884b70c2d32f61d7878a98931fcc62443ad895a0eb265dc11d141132e627187269897004c00b8c4a996f234c1ef4c4b88022f4219cc51b06722c5205dc0bb03d90cde3e786690da9098660e8c4b066e09845e98ba884ef12dc1ea8276996b1c5436946d78f961b5a56dc83b15b532ce57f8a0709ad31062c88afe808b146c02281f09823310408e4a8d960e1d24546434384b60d0a57cca1318223ad2417ce39169e394c5f286f51d461c84396882e86432154190423596222c5411a81ae94072be45014cb19336171c31c4caf84aa2c4a0c1ca53087d05f60c1817c83ef07ec0fb81f0995b3ccc2be4a1194223c8a655c665146227aa654c169100d021e332811c808b021c02245238a4607ba60dc58d12052dc65158a2d183505be0b78b7084df20ec1374ca59076124a4e7cd69139e0ada1e2c44f0789328e2d18637183d32863f982b4993f0d844c14c9d94aa10fa32cc66f0cb12f46233893b086e05f60be81ec974f13ac5e884869643365416141f98f322c840fc4a23944e2e9c5114c9b8a5e)))) (q (q (ReplayFast.packedGroup 6 0x171c30f4795917217fa119c2330cad1cd6320800303311a9e22986a68e5b294c287470995962b0c17646ad938a0dfa353c2cb0881055e57f8ac902ad1a8604689268c9b294466b4293852609cc1ba464785ba2cba0a7caff086a2b0c0a746218c4207ca322c2510496310430c45ff957e05b45d886108bfb284c2f4cc591d6d15fe16e825a8a331a843ca4509960e318424444e58f1e212226ec7970d9d136e113821e89a32b2c1e744c185be24ea1fdc3fb086d096e1a680be832b096c0308194890f159c2bf82b8890b12bc68a447b8b5e266c267408f8252023a158c2b11a76030413a8d1716ae34f2219caff159a1302218cc87160d10ae053873487e70fdc68f405f8022017a130c261160502b60568c9e87e32c1c1a68484875b1f54690437f935e33ba1bdc5ad197d09061e0824086cb11ec583432796ee2c1a18eca5d0c890c1e0078ad685db2c1c26e848485332c1c3238bc9090d08fe2728b06845b0d4c28c420185c2340a0fcc6a3064d06de57f84db0d15066e3ce81f8833320b4755416d95222c1a090c4a1154627544bb4029864a00a4325402d805a2d12071c77f03e620dc4c340878aca2c9a039c43716a210fa031c65b15cd013e4d68aa30f2501361cd89410b96013c06580d901ae2824031804d00e6021c581885507e6153c42280170002189c4a4895105c2038c1458b0481c729c441d8abf120616341b0808e810f01cc06b80d9009a153c0318941009e172c0658a090736038c29985ef0fc6021c0b68b0481c701cc0658941009e172c50486290c4e1dfc06b80d9009a018c00b839b05c229c441d80e3135a2afc4c340e381ae0364026854f00c6005c5758b04811f240c5ca858d0bfe17f40cd408790162c12039c04d00c6032c4a0804f0b962824313839705c2035c06c854f160611840cc82ab091e20fc5978831064a1a7452982ed0a66220c6048548809b018c0658941009e172c504862707360e5c1708073009a2acc21b843f0d3a05dc5298b0311660aac418832505da14cc4418c090a91013606a8b0700c60004027895712922544026858b0ff6021c0718706809b278435c80c10196324c06a8ca7126609b40908cf71ade18dc69485a10a1235ac6c285e900161b1457f807300c6250402785cb1e66255c4a4839b12a20e5c1c882e1009a082c27a8b07135a2afc0478610809b2c1c4ab89410402282411681b70c52189c3bf8b07135a255c4a882e1157e158c4c384a1107620dc0268b0306f60c92116ca090c52189c3bf89ad07ae294429985210bde1f9410d869d1812047441584c51106261c44984d0810f021c5834205889610fa091c22b0759048603180010196250402785cb12ae2544583885507ae14cc2f78d2115fe162c043c43508d501ce0398467160501ce0658063009e172c1cd8397072225042348a0900e625044ab8b07040218b44a4895105c20fbc581812102460a2c5824073960625444ab894114122c1c5828201010e2a8c25084690c5a2524170846108b611940b6812300e610cc2158533086217bc3f2823f0436094450486290c4e1dfc4d6820114a208b452887e5135a001414e866b0cbe081435d81b119821c2422f854106720c72116c11d114e19cc65589bb10b6092426841b7850e2c120c7c3071d6e3a0c349416d935a20c41438a510a66220c655811d112613440c8412380020ab469581e9157e002448184770b1a17fc2fe8827063104864ab8951160e2e9c1f7894905c221541b282ad157e158c481812106c1018e06b80d90246018c250895712a226b40b6849f160905b655f856282472c1c2a78809160901963ea8d0880c7035c4b382e100c62acc21b84611605018e2e580d901ae03540658c931282013c49989b9173e0e6c54380630d5a0194694863713c21ae4653826d19ee03040058d6f0d8a16842848d6b1b0a17a44b38f3312ae25244a8839705c2023c1f88b9d081e0f5c4668533036e2c8c10d408f8196080406a8a090c52189c3bf89ad0c6e329c6948f5d05c2048c0478251010e29a44c38627031e150430c8121106e066a047cc9312661684284808f086a11b45858da113a2308417d816c8337209c4538318810f18a4313877f135a18b42b1898515762ad4268847714b62924124892f0336021a100ca4f153619320c7cb2d130e0c6c41b8673023905b66bb8f031c8a2c0c64989330b421424283808f08da2c2c6d0821b1876358460982b70fca345c71d88e9149617bc14c8b4f1ca630fc4ba89f71d1a1bd43538ea50e423aec39682ef040230c2091c16702da26145348986811f03841168431043501960658941009e172c50486290c4e26e406b8967161e1dfc06c839b150e26b44a8839707220b845818bd108ce01945288d05157e261c41d8d030246016453c8831031e0dfc08e823d011d29e66558b9502391c9652d82488d5b172c1cd804f0196036406b89b9173e018c4a08a09150e255c4a88aff176a26b42b18a951536189c314867d1376296c52e88ce80c72a1c4b389411412189c31482e10a9e29d453c8a83091a10dc67d846917de250450486270c5225244a886ad119a14cc60085ef00c606fc3924bef95fe19f44dd4b9f9372080c0278957129225444018cc096c7112c5ce4b2d957e2c1a587cb551605279e68d8b048efb26b45484201860e3adc74b8cca836f) (q (ReplayFast.packedGroup 6 0x2bac24f81370361186623485d08bab14cc36645779176306a2b0c7f3116114a658384b905d911662568458890319bc635429992f62b9445c860082db1f5433286990e22334a017cb050f3e05b41fb856105320ffc20085c9041e26cc01789b90baa14a455f8bbf1596266c24088eb117a07d431c87c30f8a1eec30c858d0aee31ac63c479f82da0fdc2b08a31136600bc3cf8703005d1e7e37f8b6c8ac30a640b685c9136600bc1fb899b0f3e20342b087b797221c0c37f877f16d91e7e2e487b70f7632fa2b0c02f02da0fdc294820f15962b1455c85c913660a642ea899b102a18642b0857711fa28bc5b6879f15ba296c467479f82da0ffc20089b919611c1641081ee8a530a640b6899b0b921c141fb89b30fea203440a86190c5216343bf85290f861f14428882f18d61e7a428c11d106e261a294c5c913660a640b683f707fe10044dc87050fea214433c852890a3266c40688150c521dfc30c8a2111f632c2417c66f0f3f1ea4356c1ef02d21ab23cdceab070a3ab2382c7f5005e1bfc2e4829902da266c40689b307ee1c3c38289b3005e05b41fb8a310e062892382cb9103e517564cd8aff0fe632843818c3882db2c1c572816c8adf20ac0f944f38e061bfc5b6416d8b920a644d9870502d90f8e08e847a853326cc06a80d1019a153c5838ae511721fb45a687510add07e61c183e282f707f443186290c4e05ea0f4cac9196500de1fc8a1a805f26cc0fc87c3005e19e427b402f85322c1c20083ff143617240fc87bb1722266c406877f041e26cc38287c30ffa2b8c56e802f177e2ae401b88cf14b62f7c632879b03e6186436f8a490492224a01bcbbf102a11ec29f858d11fa31e2017c299160e10041ff8a1b0b9207e43dd8b91006e266c406877f13661c145718add0f8a1f0c0178209130e20e441b81f317be13cc29f89c514b62c1c4d9853f03de1634401847b01222c14467849f0356139c33581e889e7229c18c41e983d22b9a14ccae503f31c144d985c90f3e029c05586790baa036406b80d50a9e2c1c3fa8abf03f21d3c387865b0532184408e89d311f213ca2eac79f0cf2080c3828037005e35843618d29056235b436289b31e0608442e48ec113c21ae46988cf710d21fb41ff85511436324c5828ca71266127c3fa899b17da2e44632880d13a211a416182fb10a217545658489117a32c22eac8511ebe2c0c33c86a3015e02ac0538f131e661454659870f0a0e07cc74b865b08561eb43a28d770b661754525882f05962dcc21d8a5315a1214633c8abf03f21c3c63147ed960e1d3c5a6479f8e0a26cc2e4852901b2035c06a854f02db1fd45c88b07157e2d344cd88b9063a20340b6877f130e20e441b846d03e614fc5ef881514b60d22294c5c9133632c445d85288e0b0fdc5598b0711722b94658462d8c5a265c30f468b93de2e844f5467f92c22f1c4af402f805e1cfc583873d0e761f0c2e4840107fe26e44cd85288c5719a436c452992f61a2a0ecc54f02cd00be2e487d1150e2a0c01787c503b222dc5e141d98f8a32c2017c16708020ffc50d8a830aa20fdc5438851136600dc10885c903b200bc4bd41d9948a19fc3cf899b0f7620345718add0fa224f44e2894f03b211a44c0870483b310ec3158a53103a14a43bf8a790be2221c5b68aab03b2233a3cfc79f12f633c23cfc1ef10721e0a33fc7f5169518ae21d852712a5059e4d98b4c805f2a0c543847d174a19fc20083ff0aa21f442e48a1b0fda0fdc4d9802f107220dc0f787f517be2a42017c02f156a1dfa017c40107fe286c4cd83f7136600dc108820f0b9208245118a2715fe2b2c5628ab90f3600bc2a781f5138a07bc4b182170f762b740b3861f0c5618b43cf4ab58fea2e42548c53f0ac11e7e334879e950f26cc06c80d70a9e2d3253cca530f2523e647d88f90c3d206e2c6881a90a32144170897b061a11f42db89c490a30b745814037806e21441f68b06872707841c94a71923e3ab2428c85101ae26fa428c03710a2036431a485191722b946584405880a10240d5413d827a2c7a34fc66b169100de01b869f05ba2c0a3cbc7970ed3294433489188d3f00dc17089bf12f62c145c2830c8883024442841b58896110202dc05b06e900de5828209089a00dc5e087d5036a0dec547873f0cd633945a441bf8d3e34620dac037160a2b945e04037889a29e43e7821114c633ec2e4803704122c141088ce5095e06d41088cfb14e106d60da80c7037e25b453c41bf85da202c5758acb117a3004658867f037e1f0c26b403787ae14cc4bd87690ad61b3c26e87c5006d2a0e2b5880294f3084467d8b05041212bc67281ab14e31f54299813e94d314cc36747db95fe1e643ed4a5590620a544f741538272054a4f2ca5113c91a9e1fb86a694071f3c46449af8d3a10da4bac66909b9243e1658b52905f391472886f51d06138c5818e2f1c7220bc4878e4d1d563ab44fe8be5125234044a8ce8b172630724a4c8d70d1705a44b044cd8782348a154c02100462c0c165830f0552118458641278d16049c2f3416183022d5209fc66b027e0f72082c161110613340824771869a1dc24a0ca55140524ee29988c88a3302940b48518924f14f438a831887a3093c23283d08e47226c391872491d318ec3ff448b9596122a466c63b086d22ce2c88ac919b920b62c8899b0fe6) (ReplayFast.packedGroup 6 0x2eb41364be59cd22f92525ce69187d1c8673487208deb292c37a4b659496394a4b5c96b0de90b0e6cb82c2856f365c15b42b1856235b256bc2b11add002e158800a818303046b64a67818235ba48ac0c10015169648a85a48b6724542d945a3922a35aa0d1c1a30b451ae60d186b884cb09942d14a4594a611a421f46d9818a1b62351c73b0d45261656b8b068adf15bc58348b1930a2b9a149c293160910ae057842a915b2b9453340639362018a3e9c66111611df63be8b068b83007c52244878b82121a18ac315160d0e4e1c98afe8f2b2abc3e9448b957e122a266c23b0999191612986448a33029c28c43e78f2a2c1a067c3e71159024e0678092815b02a405649b796ca2c1a30ec54104a2044c30e466d936e19b2240c9b1090115de4cd857697a314f440a488190061ab243fca830d591b3e440887f0d9d2f264e28cb08c571a64453862a978f214c5e1c8b706fd1b6645386630db125d63e78974978326b467448c78d8a231a543c22f150d2ed66108296918f231c14b4bb195fe35dc28386c8975b099435c4ba795fe35dc28388fa822f2bfc6ba860711f5022608b808901e12e962c88ac916692e862c9862f08f52e7e2608b5a973b12dc58a44e985e613a25c2c66b15f52dde4bd85bb0cfd024e1a7809294f3114c53c4b6b8026333a5afc94701ce0c62133c67904cd27864f08b0296bb023424f897689d332442744aa195421cd21c7c38f06e92d5e5838311101502b6057841f01592d4e4cd851296a314dc02386ce95572aac5834b4f8b22266c48145e99d061a542f44b4d817a232a4bfcaa3135a013c0f98bbb12fd2d2e2998a96967f02345a4433596060cd41924b2d8b9616ec1094b2795ca24b2309c49f07ee12322fdc6131c8a17ea351c6a316950e2657f87fb0cee0e22591c99b0569009e5828085004d261632f8985104a07ba031ca3100c5195e25682390752195a58fc635101d2c3e1b08b06960302342a94ad795862b3621a861091a323442fa4ac581520294528852b09b92ab63f287cf043103360668092953f2b2c55f82ec8f330f4c06a834d073d185e3cc81e715fd12fe126846107aa12fc30b44319e662c1c7af835b18620fb42184a7185962cba20cc419153d178e57f85e30fca29c2555c3f70a511bf67228b030dea1bf4603896a953f107432549a18fea2b8c56289a09523116c5b549a194ba2682538c24d02ee00bc10f45e38fca05dc365450d94e2143453286b904ca329c3ea8b3d1a2d14365388d170d8234f460f87d51266143435c85e314e2345c3ea87e51255178e57f8591167a329c23d826d0bc6324a02fc1ed0c7600ec02f4557866a0cca1dfc53d0aad05ae0b583be951f21542db4a8782ee085253cc17908751ebe3fd87ae8317062c0ca4a719946068c6498265194e09d43ea80bd119629966948637132d27be3ef87d51ac23684463c8691841039666f86d081c3038407286d28adf22f4582849f0911121e463848682c7058c0ad856f13dd291600c8021009528be236837a86d32fb42d9406795fe006c0f081dd00ce06c41b481b28d0720e4341436786ce0662512c527128d288e5388eaa8ef32c141a987788deb1bd47228e5094432b24634882e93c30184233864a93ab119c466459f8346167a345c82b145e1a2a4e9cb3f056d27462698d0c932f34c460f474f87a62c0a336c0a7015602bc3a7866c931f26cc1fb8986930311a44d74651811a06bc62a8b5c862b26b45a6407b81061942015c02b062a01ec1ba495d82ee03545f88af715fd135608e84d4929f090c1278b10929b11a45b9493d845208620dac2cb036923f638a855691f7360c6cc48018fde200458946718ce22c0215ac7fb056923e629e8624916319ac5568d248b932acc40e45978b2e1e3a29dc4a113aa0dda0b7c467059605ba10bc2cb16e508461dd8a9e841f1dfc51142098cd6263c5e789ea81fb26b4415829d175a19ac5a340d18efe2dc429d407f8b2615a2017c8b1005e08442e4820901fa02f40688b05041e2c1c582807f160619a43e88b17151d01fe24f8aeb0faa294403f420f841e11f40b6420f960e127c5758b030e5a1f5403f416d8fa225ec34c86690a660f5c6698a970ad6229c4158ca880ff14cc672807f035503f645880fd15fe00bc0b68529160905b62e4802f02da22c43fa8b9111f208441078209106e266c4bd879f160a202417682171596214c428857713622caa3cfc79f160923e60f9899b101922c657285c9137e013445c899b16bd214641b819303220a6a416c383051e0dd22ffc5ff160d1e7e45c88bd1015001e7558ead070a001c48f40fd960a03f43cf87fc8ebf11a42338a1f106e1e9c3af412f8b221fcc09740fd81fa17245728a64903b118440e461985ba123a0a2c59113360eba07ec02f0a5205141768b070e1205b41088b03106e28bc064867d130e186450f8af510561cb44bd82e10b2e03f43c7858f1209207616e8436828b05b4416802f0f3e05b410885c9041202f40688b0305da071c3f8850f14a619f4384897b028a19bc4ee847d02d220bc58b881c905b0474416482f83e61e2c2c48784828b342c3ea853318dd04be416899b025e051230cca2f106e18645a1479f960a1d243e1802f04221724384880b101222f4581879f133625723cfc749160e0b8421b87ff091e11a44a6466f960e))) (q (q (ReplayFast.packedGroup 6 0x17e0a881bf00bd06561948ce080bf2bfc49a81951336017c2544195985605463e7866902a21a6459486e50f9e19a4562847d178e2dfc2e687b882a31f3c3348ac514a22e6c5728b0711921a64452853716521c643728b0308fa2f1c0f781ff0e8e06042bc846700c206540a888e90c760ffc4d2457993362c722b3c34706cd12a62e38ca0878311242548233878208ca27bc00b176113ce3c58cae83172844667829f031513066518ba8836f2b740db424188a20902231cc91149510f66c686171b1510be0118021115d0d1e05880b316110a6606480db1611006e00c801b115d07667178c510ba6292a0dbc9790f2903b62c1856719a1039e07680e71105062e7918f2514222384520863082fb29647af8578815f0d1c067405f80be1c040578b0500be327c1fb8528815f2bfc3998ac913ba02bc40f817d12f6118c1fb8181086e10f41708a53053206dc51f81f282fb017c0c085dc82cf20ac4f840e98bf63a2a06ecd31123d017e02f873d150502be57f8ac91095017e02f873b02d22f0c5bf85b680bf1c043e88181062a25ec2dd805f160a2c0c23382dd16aa2e3c21b89b30d160374581818108ce017c16e8437136602bc3cb85bb0e021f4437c84f30f921e040c540dd95fe2b2440f884b03e613dc12d87f2815f214c45b8cee80bf017c39e8a8280bf1c040be873303022b240b3897b160602bc07487010fa205f43998181160602bc06e8ac912f616ec374805f05c219fc37f8703167600bc358883709ee0764333882e81d3207c42580e905c20a645dd872d136610bc3bf84f2885f03b4445429992f606dc0f9882b0b2e1a2a0dbc0ed181903a656487330e02212c40f87d103022c0c05780dd08ce25ec2dd8cd7171e26cc34581f301d203b429785f9110e05a433d8765036d0766564873312f616ec3e884f7031620bc3c5865282fb05f439d8a0b15fe327c58385bb160a1c04581829905be1c0c37f842f1366153c0ec8b6c885f1bfc5828a9f167620e429f8b7e85332c0c3e8817d0e76282c3de857b15fe327c58385bb160a1c046258cd713660ffc3c181f503da1bfc38184f303b33194116818a837f00bc358417d8e0206042dd8b03015e06fc06e82990b7625ec170867f193e2c1c5818aff05be119c0c08b0503b22bfc64f8b0305be119c0c08b05085e05f457541d9887a26cc0ec822d031613ca14cc99b101a0a644d987b685332c1454f86ff0e062e4429f8c72837f2c0c02f8afe83172b74571897b0b7627420bec151031604ca06eca5102f9017e0c080af08ce2e3c0be84371366327c583897b0b761bfc381847d00be2db43c18ae315ba00bc35880dd1a1105f64bd8797037e209465440af88ce05bc2e88797136602bc054882510a61a0a0b3cb050e02059c5818181121d059e0be8aff0e662b240c08167103e212c581897b08ce143c27a8a5305c2300451f89fa82fb2c0c14c873f0e76130c5838a0b06a60d441f687bd02fa143c4078b9f14a60544099866b12310a6658184670b761f440c0816709ea143c260880f0532294c5ad8151026614cc33583dc9a13134c4684cf9849600bc10f4c9f8e7e2b945fd48a58dd222925c5ce8318b5259660e8a4a80bf25ec2dd87d1171600bc50583ff080207fc2b5805f12c92e2e5c58b7686ef2c141de808306ed2f9663e8be4871b3aac1c68eac992f38e464b4c17982e30b248dc91b120930f64f9851e899304a461e4147828e132264bcb65193d2bf64d98cf88bbb0fdc2ee457b8cd22bf227bc0e9192d136626c8f330af5126e4d884f686ef2c1414a849b06ed340e05980c501b625fa680c02f1b4133de5f78aaf9a52329c64989330b422aba5edc3f717b50b261a683a7059117ae57f8d770a0e17aa5f2cc5b12162f92674c507139d284e2838b668bd317a45094cdf86b204a266ec2d918a1330e5288ad1114e330c0f9434386862bfa0b9c013001e05cc58f416787da059a08bc1171ac221a266bc46700e51e0e0f789c510721e0a215c0ab014e1e3c215495f92be0b845978b028d6b16bc4d4442988521ad266ac7cf19a9334e71d85d288df2b0423747f39336171c3f983b292c30b8416e8960999f3c8c5208f24915f22bc5814ccb99221c82089c1130c9532fe31b8c5f1131328e31b8898993f2f94648ce451c99323e234843e89d313a46024c878fea1a642b94c858fca1f3c10a4c6f84a21fd41094c6b830e238a5acc5af12f62d625f1c97b061908161f2846105960812557c637182d293e3348aaf149e2bea57eca5114d1068e0d18c1f17c62bf42cf4c699132311a0d4c82b03512b365608acc98c730b45b382b7046f141c60d416b84ea2eb435c8d17194e324c11b816a98c3329c49985a0923f307c0cb826484ff247c13f4a0f94b629241244a0b82d22dda4baca5112e9184e3098aff135a283c50589b3160a202c45e8b4e98b319940af86d2988300bc10f4c3f862212e219ec5770f1d0cce199833d0a350ce661086fc86670ccc19c4613935a26cc2948b0484ab0954492892103e512e625c861292771f7c49d4c3b8b3e22624bac52b12e930c630b8652983735d444c4c1388a63212600c53312f6221a5f8caff1aee141c6bf8b2084cb099460f8be315fa317a5f7cbad14c92fb668b8637191d231e36188c6976b245453386c512b22ed23afc4610ebd1ede38087b684db) (ReplayFast.packedGroup 6 0x9e444281f305c213144c684f480db1f943ea86ca8083127402081c514a214cc34e8c090d5e171458283c7069a150c56581d500821a7424e8b03038a1abc582834d0a862b2c16e83ed0b8a0f1c4bd8a510a6630241e980d50f322d3c0a283a1107613540368777027e07020eac1450b220f8a0e2c6af0b8a2c141f68187030a0f1c188848d15962d3c5f1883b05c205a43bb883c80db0fb43b882dd093a0fa441f84b1096a259c20788a9010a01b20e0c97b15861abc4d6867d178e21440d88d2704a227240b48ca90d5a275c2dc86870a820c6a0d8c97b14a214cc66180e50b721de2099cd29192604cc4d688510b3904ce789801f19c63c2451a834e80832c0c528853300821fec24e83ed05ba143c57a89ad0cfa103c20381330a7a27643bf83dd0b0a1f943ea81b104361e740de841682670b7427a8ac117f90106581849d0a6625ec456820f0b5e0fb4287840f16320c840e381c1038a06f424681330426131c0ea8ac10082189c31488cd19e611a44dd432194a214cc265416588be32a40f7816518f1083e456897b0d5e294429986cb0fca0f744e589e30cca0c842ca8885110632a41f6877905c216d421b84bb0ff211a41fa820e8f17047451c878a913b286c465478b913a0472354c313074e0e7a0fbc01b03ee2862099c1390265009e5828295004d0f360de8ab0871735846498d17034635a431b8c6286fb20c41bc837d08060e4461342f1879a22ca028c2cd00a107ee45c8ac305e102de04581fb071602da1c4c38915fd159e2d78bab16250b8e6b08d17034635a4171856682c316bc0b089a88acf358431b8c6289d3006c2b34485933622e466042819c5e39145818eab1d5a27f449484e88043337431b8bdc803f38bc7228b031ac21aa47558ead13fa24a431b8b930f160a0200cc021003e00642578485009619ac4ed44f1976e3cac67184f084c3391415b88a104c105860b08467030213d45e582e117c508de6b08c2d046d23be3148715077d1ede06086c28a0b024428282b8833b12a40ce8c5a814b029c05285b90c0911ae055874b08d5162e3f28d271746041c0818ce689972bfc3fd85af1172164434f8b2308f627242c585d70995009e1d38026819f1edc0678c3f06a6061c67944c78a66131c64c821a91d3259c31d84f48d3f25ec57f88b9071205a4186437b81222d221bcc83101220de21abcbe310a6266c299897b0b5e17d4401811d11862caa0c1ce451c9a22e455f8c7d0532060c1ab85eb183a19f43fd82f10b2210d444481eb0f090b6634c869d0425064e45c837a830738ec5b28ccb06ae0b64628408f92f614cc581800105160ab455f899b0aee140c094882706c207bc0c9808f143a229c4cf85f503061b4c3f280910d3d22ce1d0839e914b024c4b38bfe86f72b942e2899b16c231d41bd488b8aee07ba09fc4af027d215e2c384ce827f13bc6938967010a18340dc813e86af118c39d885686ab0b741ab835501351cb6493872d17e509ae5c9826a83230644441413f835a182c3f2813e87131d2c1c442c981aa0b22425cd2910950b0e64982c28e03324c6538700910f324c63044e98c6e2e4c2744299992a332c30488ee833b3584217801b05322f4c0ce8c688a473c4c29142c3994e24cc1b44237964208dc161484b9a2e18dc61d483d83fe259a2e1c1f30b86161c2d88a4308a9207e51281ee901f06141fd47bd830e036410947b7830a054a242c1e3090913264d684c88f630d441a989668e5b0944693470192660aca37fcf090dfe1454380872c8f2f285c51a85150ed51cae78386ff0f2a1e5c39547a38bd630123cbc5151e551e5628a86f88ef31abc3ca45998fca0f72214c77905a10d3e2cc842884fb089c13e4027960a0d3c013479589f207ba3c5c43d15411cee74b86d91d3e1b9439d47838d722992181ca5902fe1c0451a86b11e560c0c16a478195ae25623b7c32f0f451d9627082d48d933a2c52c8e9f0d910aee1ff84010aa20aea1d9c99b07650a7e14f81f280bf017c59c86be833f27cc0cf472996162fea393c8b7116515f61568576874b3aac4fe857c814302841e583a48cef19dc4e246cd91ae18e21dcc32b07720c2a075c0eb107a1b32291cbb70a2a1c9a1c3c8d70a450b16162838387060e1c58847278ece1d92136c729189a1cea0cbc265032e09b22becc971c721b64726872f0ece1a0c16a86570afa3cac5db8a59108e1b247568e9f125225420bec727108e1cbc0be47658d063cac3b282d48ed71db4396472b8d621caa3b2c57d0cad1ba678386e88e771cbc52c8767176e1cb63588f2b0e570b54181c57d09c1098e1818eb704c50bfe75a82fe8e0329343b546ff949a3c7237cc99d0ed51ba64ce8f1c8dcb3a9475d46d99d461caa364cea31d751b1648a86c88d872454362400b80161b1235bc6c30d891ac67ae876e8d473d7435b44e19eba1382341cf5f0edd199e7af86b68caf3d7c27042b981220ae2315cae5160d17e64d98bda8bbb1a0c0f745d38f9e18aa2e7c9f5187916de5668b068b4b036c36c45a3889625022abc0a512e90cce2ab83328b2f1fd4351456f917215ba0dac3e50369160e16f8c6a86530ca42d2448788a2195a1f5c743090d054e1f581528a33173c28c457b8d3a1ec2254cbe516050ca60d185a284db09b460f41678efe059c0f941bf89c61ca20a8cc511d15)) (q (ReplayFast.packedGroup 6 0x1edc7178da108e625ac0208b690b6214841288b3d1e66089c5bd8e8309c614547898e2f027e39145c44143870a07ea016c02d156204dc0c68b7c827f3c0c4cd880d1612316c09f86411d2e05f209fc3b3124e24b457f410b893e25ec528853300822da42d8852104a205dc11385ef01222f5c5a281ab0cd60634085853312f617bc0488b4b1936267c0bb80fd125e2c0c26a8a6f14e629ac53a89630c021f6c301843b125611a4319410b92f629442998b030a1e26cc14e84d5019f185c28789b304a2019421d82df11d62b2c0dd8aff0b2219d4342406588d22f7a020c041019e01941938b04819f033c582804100ca0d94565880913661a643ea85bb12f6294429980e510560642032c0cf0faa01044bd85bb07ae2d2c582810b093e0fdc28482ed117a2b2c4bd87d514a214cc0328d0b07ba0f6c0f9865f116a13140b48109120d042e0208b051e66033c7418e97021625ec3ea85bb16961f54528853300ca1a6468581f3128e1dfc26286e10dd6287c2fc8a9e82171454789897b0faa16ec5a58ec11c5e324c35c8d610f6e030468b81a310d21bc46b48a510a6634a431b80651a160f742cf823716121904722896b1712325462d817d1e0613444e5813e819f2c145818041019e20241b283ff080226e4085811f0822349c4b381cd0c19042e0678041101210041ff8365159626cc193834d028605240854143819e01044048365159626cc193819282670bbc29140cf893e38bc64986b91ac21edc0608d17034621a43788da1184225ac79980411d8224cc2d780cf15563a5c4cd813306a20d4c72289671712047c3f283ad00da170410d8d29194e0b041c582510c6e0ca471c8299101a0bcc5ee8b9304c2076460286d91d1a3a7c3728a5902fe148c78183ed079e143c0dd840f156104ce02080cf1d2e24cc760849f1c5e324c35c8d610f6e030468b81a310d21bc46d08c2112d60b3c24484c3026626cc7818ca705c638e45b28ccb02b20eb4694863717ba33740ec86d90e5e050c218415995962aac0c9411f8b5e25ec64d85330806266c528816107ba036c415865f07b6047c65441439d061b22067c5af12663b0424f8e2f19261ae46b087b70182345c0d188690de23684610896b1e6601046b48aff1aea35fc06787e502b222f41a883531c8a259c74b8b8900da086c4cd859117c6329c12882e105c616cc1d9868f091e38e414c88e11e26050c56483df0cea1a1430b81af15620d74755817d1e060fb4207850e82b3033c24f80410a120b3c24489b307fe1004565810b02931f9450d86cb1a4e259c08780851511050e717826108c5042e57f867d0ff616bc5288533133616445918851102e187c342811d0dee3162067caff0b5e25ec5288533080617c464d81c1117a266c2c881711592033c0ac814909561a240a1810b1655070624f80410a120b3c24489b31596064e4bd85af1696326c3bf8a510a662e5c0b04133893e0b3c066810587fe1004099404180822c12067c11d07b62fe2020c0cf008204141f985c7135a25ec55f813f8faa29442998699027d041606788ad15fd033e5828b030082023c1f989ad0b5e25ec0678a510a6617144cd8abf10a205840c9869d18120474082419388222f1c55f89ad10a222e44cd82dd0b5e25ec29980d701b201341c8854f100e25a457a883115022f7c6878cff012215d2067c04114a214cc06a897b0b5e023c1f98bf5049a1a7469389ad157e04fa057c461064a0c7c41d82ab0a8223144b387a916f101060208ae50d69010658180af1e6636840208b05093e25ec7818a510a6616bc74b86b513362a0453e8a6f14ee2d6417080cf07ee12e42308b250325033e06781a903020eb412584c71696135433287e6819f39147178d611926345c0d18d691a52167c31b8c631c72393435c87b7018221a43788c2112d62e2414c897b117233c42d78ec114a214cc78988510a2a33fc1ab86ad0122021c7418c970db21cbc3b3816503c6079c5c98ba5183a17ac067419386a6026a067ce8b180a1a4c0674165963206bc33585988267259c099416189aa19941ee4133943620d2067ce9f0dca30a427840af8b5e2bfc3fd86b50d3e266c2c88a8109f2115c31488f8811f2bfc35785c5078e25ec0b240418082023c1f688451605023e0b08b02808304cc047804115fe2c0c24e83ed030e061405785e5159626b44288a510a661a74604811d019e17142d7899b020b11ec5f38587020a1ab209fc85101c904ce0478b03093a14cc4bd85af07da0b7445c850f0c3213d42078469135a122c5ef8b95023a13542fa87e506f62c12047c04115fe04cc35a899b15022d641708b0507da06140c388b90b5e17141888c3f011e259c67f81ff0d5904ce71786371ac2324c68b81a31ad234a42cf8c2d00822bfc2838d771096311c71c8b03027e329c499858118a2064c6d087011d1a1ae40608869046e2d940ec8e450b5e0fb44bd8ec10f6e1bc44b58ccb093a14542998e970d6a266c36c8e9f1e66143c53e8a7716b21b94207844905c2296458c84f5097605fc0ef81e508d21194789876714322f7c1728132820b197c68e40cf960a22e40c2818707da1a744bd849d14a214cc0678311019a26b424589670c760a2c1568987145a27644eb83dd0da61f8c66f8104827f25ec52885330b5e01b41ee899f1696272c4f189d90cca) (ReplayFast.packedGroup 6 0xd407f8a7714fa29fc014817b02922c0a0bdc5af16062f8c67582e1038607cc59788508293052401a8819005203fc53b8a7d0c8e214408e897b1336256c675847b02f6183c2e141d58d3a2fda0accae714a2128a0a4c6bf005103fe07f8029127503fe59e8c8d005236847178c930d723c0c5828e9703aa2aac0ec8783155e2c0c0ac8a67178a35dc5da8c211afe25ac79980ff02922c1207fcec113a603fc74141d983aa089c49640ff8a2a3c4c7178e3916ca332c72280fe82b3266c2d789dd02b20ad429f878e83ab1afc01441c5938a0f7a0acc99b0b5e25ec3fd82b51592205c42886e7183205ea01ac0351605021e564867d0fe220ba01ac08702b200a42d78034838725ec1f5862702d22344330886b10ca2a62077c67d0ff613ca01ac97b006a2a8c45c80a516162232043c1c302b2021c2d78b05155625ec7608e830cfe3a5c014893b191a3c0c7228f331b4214547898e2f19261ae40778029127621540bb85af13ba05a43c78a57044e1b2c10d8b2304a21bdc40b40ef9aee03bc1258c5281df34a43c18781176a30844b584e301fe2cf45578d7f13a5021e58281c302b200a423e85bb0fa224ec4bd8b7714160b8439e856b117604cc668808701de218c31c885f120223fc479877f02ee1a044c781f305da2bd43398b4283872bfc01481c310aa214c39b87fc838705644bd85af0cfd07060678a5882b300a40ac84a5073212120cec45b088610fa0acc159033a0b74582834d005224ec0c883d102ee088c548817d07420f2c1cf80d701b2153c405417d962215340be419d805216ec2cb8a8f178e27143568b7f1035064624884b3091105f61d48231092d05ee4098bea82e316c42d6884082b31afc014414999062022099c56b084d049e34a85fc819f311437240419d2e1b62014c029019e01043238b02821720e459d40d38c2e2242049cae1185d00b657f87490ff900a6581810b029200a41ff80cf080216ac02040299c5e358464987831ad201040168b05093e033c0858159024e35dc6bf85070292024c1618c471c7216b43fa806b1a52221c5c88e830d721edc06088690de22fc44b584e31d2e0d9416e83ff090e39145c48029033a0e5c1e586d91c9a034c0bc80850b36070c5a240d387da3c0c24f8f3315222e745a2808b010a2e4c2a78c1d11c63a2c1b380d2805338bc6b08c930f0635a435c80c110d201040168b05093e033c1a6810b02b2049c5f88e4517123a0c3db86f112d6138c6bb8d7f06ca2b2c0a489b310a21fd46948e97096e0b7428383ed1e06121c2d68b91110e01ac161819d0efe07cc62386d9131e019471c883b1c9a00a419283670666211c5a282ef011609ac21840d39d3e211c640813281270b741ff809302f22a441b282dd07fe1004243834d093e024c06985e30a9e0bc402e8031173a14d46278b4482b3033c582810b029200b40208c77136621443fa85ad151e266c5e389a116362bdc5c8806b03e62f7c3368a5b0d5a0d245f3410b805a2bfc33e8a8f021505265818b050292033c4e68809135a2b2c020802d0b5a0b7403980650fea214457b8b9100d607ca0a4cb05019e20240168aff0e921ff20a1ca470e45033e58280cf008200b44bd85bb02860fdc24f82ed0a120d441a98b0302f233cc2128b3282872b9445c895e824f2f1c2dd867d151e281c5d281e7168a02444e181ef0f1e212411387d282172bfc5e381e881ff38bc64b83a502f9033e582804102ee089c01680ff19f22c0c6458f03005e136c12885bb027e01ac5c8877f1c5e324c35c8d610f6e030404a8bc50de234a44438a8f13362f1c085897b093e170427d823712d6033c0bb84db044e001441b8c370b0623ac56581bb131e19ba067c1f30ce6049c74b82510b7605dc09f806b044e17045c9899b0486093c5e38f330a2a3c4c4bd8ec11c5e1f143e18481138a2cac2c682b91c8a3a0c5a285531712138c0678c5b0a9a1e6c0be412796ee32c44b08bc90ade22ec3c7865b037601944248b45171e1eb4048817a81ff2c1457f8177005e136c12885bb093e03fc12987f300d6266c3228aff15921c0c3a3867d151e31ca07fcaff178e1d1c3d380ff024e2bfc564897b0f661f0c3ed8481168a1104356412796ee282c1b8848081ff2f1c3a387a715fe19f45818ac90b7625ec0a18b7714160dc44d8864f024e214463681f3012214bc07f85f482872f1c3a387a715fe19f456481770b7625ec3d987c3024e050c3bf81f30ebe20ac428898918e21e3a0a1c52f01fe17c209fc227005e190a085c02d137d02564998ca7192635a40cb8cf680d7266c406402d808200b41fb817700d62074581406b87ee1e7c5f182e1091e2c0a016c53300822da42908177044e25ec582849f005a320c1cd839d009a20244e68439100e02740c6837d1562025403581bb0a9a050c57f402d9d8201045b4852104a205dc1138c930d723584060849f0216143435986c70d8227bc016804102161b043ee86c70d661f8c4bd8a510a662da42d8852104a205dc11389ad16062dec09f80b3018a0a944978a6f14e629d44b186010cb210ec302818d0a0a2d1a09fc9ad14a20a74581849f12f6010408e8a09012206ac0c6850f090626b44bd86b51172266c5378adf17c62bec4f6885b06f228ac13f402d827e28c433986530c2e2c0c152802c827f2c0c64986b91ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x666bb8b031b4238bc64986b901fe35843db84730182025468b81a310d230844b58e451712141c6b48d7f16ce0a6471c8e9700fa21540578021003e00a45838abf135a21440268ec11e662c1431b85151e26294429986b503262b6456f87e5075a1f740368d2910961a742cf8261175230240c184631e0601042578019027a22bc39a8c05108e3a34473817a81ab0254057897b14a214cc014806d024e0794441407d812a02bc010801f00522c1c55f89ad10a2013445c897b06190136126897b14a214cc5ff80d50d3a349c10c80e513b616e42da84ec804300a4583801f157e26b404a80af1336064c2e280211aee1abc2c881ef097a0f22010ce2f01fe02546d08d1719260b04653838b1c7235844998029160e007c55f89ad03260eb469480211e66141c789807d1c5e03fc04a8da11a2e324c1608ca7071638e435c8d610182068c4348c211c8a2e24499802108c600a458385070c6e1c0474680cf16061edc239896b0532010455f89ad03261f8c3ee8e971d3e047c0268158823f2c1c799899b1266145478988b91c5e324c5b08e8315be1a4c614817f03860bfc1318731144501f6760813a803f00a404a80af00fa047c57f8b070d5e29445618b03003e11844bd853302a20b8442a8169086a1de40ff83c90212075434e896718120aac5868549110620ac4538289138e277c1b141d59606118401b825108b905460148b07117225ec186411f812a2c0c230801f049a01f40a882e1101e162c08f4037901e084c01b843682a300a458388b912f60c32093c97b14a214cc0368b2d07ba2d2c3fc8494815f29444128594803f3a5c03e8ec100522c1c45c897b01fe025452885331b42329c49985af17c6266c6788853003e02540148b0700fa294429984cb012a0eb408f401f9a52132c283801f1aee2b0c3578591086a0514595847b02c2175c4e1401f960638bc64986b91ac21edc23980c11a2e068c4348c2112d639145c482e3053238e40108463008218dc79982b31d1a033c52c817f003d01f658182dd08c200a458388b901fe0254528880f160a02bc0ec8aff158601f442a895710a60752057cb0502a201340ac407d80522c1c07f809514a2076457f86af16060f4c06a82dd12f614cc6008807157a22d4418812703ca1f940368d27030e1a74057896704ae091c189834115e601f40428a3b03e20ea403484a7067d07965288533160e0f740d889c713be209c3a6836283b32c0c1e980d505ba118412684bf114a086416c82ab06960ff411589db064a28ec1b6836b0cd60ccc0d641d5930a10d40b1cbcf09d5056604a899b0b5e00a458388b912f62944299811f1a4e13bc128869d1722203460481f31056220c55f88d482a3266c2d78b0308c20b740148095160e294440788b912f614cc40388b516c220c40b081270fca26e452f82190d3a09446048b9117d5049e1a583fc803f3a0c0938693003e1bfa09dcc93034635a46bf8b670d7203044348c211c5e38e45b287b708e625ac66584630082329c4998e831d2e28cc74580cf1d3e29640bf81c30f2e0a0409340d78c5233f447e40959606035c0bb822700522c1c45c816314be148436585b104a22e440358be305c2025425d84f5135a019455f81d8812b38bc06b8029160e05dc07f822702c6297c2d88e451b42324c35c8d6101821b2c04a8bc518422e243db847312d614841288b911e663b0478181d515fe35dc2838b271afe0b0c5b382611c720a6423181511e06035c7608da11c5e324c35c80ff1ac21edc23980c1044e05dc0148b0702c61b2c04a8bc5184225ac45c8e451712075457f85071aee35fc5b382991c722c9c161826108c62f8c1708ba90a422c14020872f049e088c799853908a204ec602815882a33c4c0a88e8283b321440f941d580522c1c45c80d701fe089c0bb81630d962f8c4298a5f0b621484128806b1722266c4bd8cf115be2b6456185910e0e10d4316861f135a1dfc3248b05152a0d2452381d9164e0f34335820914b60a7442d81d50e3507662c88ac31172179c427867b023a1ab415c80fc83ab1b6c124416380522c1c35a80d79606089c0bb86cb04fa0e741cb80d701b216c410d825100522c1c58f85c9135a22e40358b9113362afc3bf8851130e07cc41d8bdf00ca192c52d8a5d171e150430e834908aa1df40b188f515b229ea09dc42f003628640fb84a715622d1409d8aa882a338bc15b8e3903aa190421e889f1752054439d41d584c23a2c605826c838728d43b540ff960603fc49d413392f61f7c299813304be17141b081c281ff00a458385af01fe07540ec8ad915be26b40e1cabf134e070c23888390f16261a0eccb07135a0f9a0eac3e51021070e4bd87df0a6604cc676417b8a2a0c0a07fc029160e26b45818029038624ec0bd85af00522c1c55180ff19d6266c0ea893b02ee2074559827c83ab340c5e38abf06c62ecc585853f0b85070e58388b912f62a8c5f18cf110a62c2c55f836282f700a457f816d960e2a8c5e041599e063a340678a590e560526741812681df032407740ff90322ffc34e876881df1ce407740358e661e2433a8560805300a407f8035173611f40b640ff806a00a407f8a6f14fa05240ac81771a06322c58141598fbe14cc331815903aa0fb433185330fbe2c0c2878a5307b90526014893b02ee05246458b028293) (q (ReplayFast.packedGroup 6 0x20dc340892106b10e46583822d0a9e331400b8aea81db02a407641678d321ccc3f8833302cd0e3641589e480bb017416b437b960e0fb453184c306a2259a1bccd17197d059e33e816686cf07cc4538b5e86cb262c6474345974203c219ec5890d09015e08c8043065e015a183c51503b10b7e5838b0305be0ffc2008551150e24ea16fc159162e24ea134c5310e2a20cc1be425798be0aaa0acc25702b209a213cc5cb135109a62e2827884af095c0ac8bc708fa1734658899b179214fc45d894910aa1a945c1826885772f1c23e85cd036e02a434c87cf14a227145bf80ed066e0aec31c87b919860d6436e8344857702a419b87cf16fe1b8c3e4420f92ca063c10742b793361b3212bcb0702b224ec54381770b960aec4cd879f0c710906583822906ca202a0e9cb0b12e5072e58383f70a51050e515814280ff266c0ff828d00fe1ab20e4c47d151e21fa0a2c7c30ab504be4cd8aff025e035c0a24167909a2882092c655024a24120acc1590392340c0ac816703922a8c5e58711018a02cc5288669135a19cc55f8bc70efe194c15b87110cd20314059877f0ce6194c3d08aa314a226b44f88257178e0e6456f8ad917962b9454081cb13362c0c67688d702e616344018be709ce1d840e988c904822c4a15bc649067e2c2c3a988270a561692120c8710e49072602f81590b8a072406d80c5160a0c1c4d982410f1e2a7c1bc8c868483059c58381c9160a26cc17684b3096e2a7c717805f1a5205643888c1909ee36842398aab1c8a2c0c7898e971d063c0c44f8ec1067a281411c869d0a1e26f41268243194e0adc4ac8c2112d62e2449d8241088e28641b382de86f328142bb43078e2219a406280b30efe19cc32985c514a21e4c3aa8763118622020e5c1cb06f107260b381590ce62c1458383ed00be1c4426182ed06a20d4c4b38b031916143c66a840f137a09440e4830716b623a431d855108d20dec20385371805059e0ac871118322bfa0acc15902ce2f1c1c2c3eb19d9059e0ac8ae515be2b640b383848717118446643859546294433489ad178e24bc68285310e2a0dec05e85cb133633b45b88be682cf05645518ae514a219a44d68bc702ce14c438a837b160602f42e581730da6266c676869d0b1a26f412888d282b31afc0ac8385173611f42e280ec870b24ec0bb81cb150e26f42e5825100d503b64e280ed0d590566582815914a219a41c28837053a26cc54f833c870b2f1c02f8a5103e6229c29885d306f602f42e5899b127605dc4de825111a60e14493433d8b8a0cf21c2c58d104d056658383ed02b224ea1bec53119690dee52886690ab62324369869d1909051657f84d70cee05121bcccd5017a093441a8aad0d3a22aa1b6c92703e50dae4cd85730b0e139c1b9891d0262249423b84cf0e1a19e446b428b830a259c31d8001051615f467643678f360e344a7415382a62b4a0b9c22f02ee20440b9821507de15421adc73904a209343938ba50b22266c46b88d306b50d963d8821486c329640f2c72f03c90c162e5830486bb2c1c551804081ff2c1c56180fe86b72b0c3b98cbc86af19cc518871117c104fe0bb813f06410d561138177188214821a7c83904fd0d061288b908383064c3978c0f0382079219fcb070e8623043244333946219c2107c193041d0c961f68a6286470fdc1ad846106a90c8611381770d950c7e4b3821483cb2edc37c81e4846f08dc260431d846e2ea2181cae5145d07960ec81e50ec90af651a876d03860c0c15e400995760022181c4e10a2a0762179ca5b119d0bc64d989ad10150b7e65c82de85cb249c3bf42df98ce083a16ccbb703b10b162d78cea856714b4159400b8562002a15bc0dd15ad0ace31485f68557305c152ca1318360ada151cbdd182908de217801b17a5058e74b8162831f033c11b416382c6033c74f818e853314b4477429193320c72140cd7715fe141c362427f8252197213ccbc70e5109b6313885681d3334c074426b8b260dca131c5af197509862048413059d095e3d28a390ca5091e6078e45114108e62ac8b87054508de7418c0e8463229c19181f2841f29640bf876703aa083c16a41939d2e064a107cbb703b2195a077c0b101dd035629680d483ef0eec11c845883d32c1c053846a81bb2fbc5d680dc83cb3cac35141dd9e56199a0eccf2b19590756799868283873ccc35841b19e66169a0cbcc950db1064e39086d88307138c36c417b8bf6292a0b2c5fb1d19058e60e8e8c82b3204458140878e66021a003c38d000d05462888b18806b2b2401a406588c2019209ecabf09a102a60548556827706144b38a1b16d503361a980cc812b0fdc04a4127960e2a5455b8562823f00140ee8abf0b260eba084c28f058903fe58387391a0d039e09b83cc81af14fc15a40d58a7a035a02cc059092502be0cb8782812b0b2c472408f9c8a12a203ec52d09a9013644e8d2880832c1c4d685bc80532c1c0b18610803300640148a8f160e2b9445c899b16c2214c2368314804311841f28072803f28544814019803200a40478b06803300a4583801f157e26b4010885100fa006442a824d00522c1c55f80ff135a22e404a80af12f6294429986af0cfa16dc21a877903de2b6456f895506c6229c1e481090572128454a816503ce1e143f580d50d3a30240d8828903e6175c4ef80e70521) (ReplayFast.packedGroup 6 0x2cf45b48c330b620944035417d9276056405880c9018a021c57f8b9b027e1fd4035416d8b5a2ad20acc93b02b22cf40ac893b003203d40b78a7105961f0c3e287bb1682253409f89b302ad056649d801901ea29c416585af02b21f0c0e4415996f62d044a683551366320c5ef8251172207cc0718acb0ade00645f1886d0d1503be54780ee82670324062811d18b901f605a807c8237038c4c387111072207a07fc06501c5013e00c83ed064a1ec402740f5960e26b41f3811b01ea046c0b68aff01fe0d745838abf135a2a8c19f8321049a1d6c3ab87590eba2b6456f88b9135a2afc1ab81330d3a209c54981a7165a000441c8a1b15e2261c26985f70be614b449c851e82670d5c3a08ad915be22e44d68abf0a3a04cc28e835711722a8c4d68abf09a627a44f6825514920564098863f0c7a176a0acc1f3034220841ac881e826704cc2fb85f30a4e24fc49c85dd069e2c2a099cc3512aa252c41c827f1305046e58388b902362c1c56f85af00320814099411b935a17fa07fcb070e7e0d7207acb0711722afc1ae89ad0eba1d643ab875b136e2b7c56c8357154616bc4cd826d157e0b144e0877f149207f412a88ce80bb064c067805c81df11f435640eb982a03aa076ce45095103ae4b28c0702f502fe4238a59176e076432b82d503ba1d9c39781931216065a041c46504ed01ee694837880f32b8c148405d8e5e29643b38bb703aa017202fc1b109b20b5202ec1d90cae0b5201acc1501d2301c607402180420ccc03d40219606017401a8021160e0b7412d8b04809f308c583403580422c1c02e8b0305ba1afc01a8177152231fc0768b04806b2c1402e80cb00422c1c02f804f190a19a435f8b0306460f4403d85910ff62b2433e82dd07560d3405f839f133600d439383cb042608540e881cf044a0fc403c845b13662a745c7870f03ea03ac39b882e809f01ec02f87fb0d3a126449387fb1592266c39388d701ae0712010c02100f603bc45c8ac9135a2e540f9805f00ba032c45c807b0d7e1fec49383990d321a741ad82128043017c03d805d160622e416e84610106008427a804e810703bc16e861301fe20fc2478a530d3a2a3404140e18b12096206fc0f501e101ee06f8aff01c22c0c03d805d02ee0b745488b0501db017416e822f019605dc10f824f04860d3446d8c9f079602fc0be40e1960a017458182dd01c2017c03d869901be032c1d587f7069a1e6446d847d0cd2268c3fa89271342171c66a81b714a203b40f980d1053a2bf41c640e192da01ea06fcb0712da01ea05fc191160d01ee02e80cb150e24ea027cb0513362afc45c869d009e06140c3805d01960c4c05f81ff00f609ac676404f839629441f58269009d02fe0c38635051501fe18980be80bb01fc64f805c815318c414f405d8d7e01fc55f88b90236056458281d716060b2c02f89ad015202f402e822d106a245c2a7869d030a259c3f28311050e0b1c1568987175e28c44cd8903025218541b340a980fe085c55181d7157e046c1cc88b902b22c143348b030596266c11c8a530b462fa4054821700fe046c4d68b051606075c11c8a53151a056455187e913362afc02f8399117219a40ff80c3051a164c1b984e71206067c46b882703de28044ff84cf01be14fc3858131177102a607089670152003c56940a982b22c0c0eb821712ce0b2c03f89ad0a9e2bd400480a881c320c400083ff164a0ab42bb827f104e07bc38a80e1070d037e004899b135a2a8c55f83991172249c1b5857309921f8456c858710720f7406f81d2847301fc55f8159059608e403f81ff039508e611c83ff050e2c941568577039508e64b3807f135a0564165843b08d20024054421783ae2c140ac8b0305960fb45318187030a0c4403f8abf06ee061c0c2831107da01fc1454167971222840b341d780fe0d743a181cb978e33b20b9c18b10ae23820b3c965031e064c1b0412f94921c5c369411b82b22c0c10b817302b201fc4d68469001202a6326882510e62a8c33483850352193412f8ae712fe229c43e8b71077d020e3fd833306d901fe16f87f50b8e2c14583815900fe072c1fb8aff0e662c0c08d871d0b220bb4384812f062d01fe58382df02b22c14581847d005e059c04180a903ae01fc58383ed1366266c02f82df0d321fd449381590cd21f3c23e85c70a9e07d416b8a51138a150415085cf0ada151c4f5858d0e0a07ca0ebcb0701520fb44d9816705be2c1423e802f0576017c16f86990472266c4d087f5124e0564334847d0b8e07d416b89c50a820c6440a856d0a8e157c38b858d0efe07cc0f78837172a208447b8a4f0612075c34042bb8a9e01fa054c159160e0b7c5828b03059611f40b380830b8e1fd434c87cf0152323c5228953066e1b9c2ef88148153017c16f86990fea08e40b38159160e2c14581847d0106171c33482bb15ba02a2041c02f077a08bc0238b170106266c0fa82d70a8215b410340838a9e020c1a2828c840f16343564167960a1afc0ac8b0300ba0e4201ac9a10d321fd449387cf0e6600d45d28591010e059c62487870f1a20dc52d8add12362c4a08dcb07058e02f41de83f70596118434c82af091e026c64e82ed089e11143e78669040e020c5a884b50962046c07840a988fa1f3c34c8a51140602a459486cf06fa03b4437887d10f227141b3877f0a26))) (q (q (ReplayFast.packedGroup 6 0x29640bf87670072145400c80231d823c4c52d8b751e062edc0ec805f1e4e225450b8a2314a214cc3ee8160807300e45f381b0839b266c2d7826d001226b455f88b9154a0c3428b8ad9150225bc67f81cd03de20e44c38a2b145a200406841cd933616bc5f385d9100504ae00489ad133616bc5d281fb0b2219f43fd81eb099e0bcc6324081960a075c09581cd12ce2c9400080810046171411d8acf0cd62afc581827905b629bc53e8a8119b60dbc156888a83af04ac0e68967164a0204114802304762c1424f8c55091a06ec0eb41cd8102008c1148015018626fc1128b05093e0d4c5b581cd091902060958185030e08a4011823b07fe120c2a78551160a020462a81b903af26fc49e412b804608a40858691047622e44cd89bf03ae26f410a8ad915be29bc53e8a8101a62c0c06380c30a9e143c529812b047604e45678b04825707b40008b250b8a0954335836f03de2f9c2c6880311a60ae4095892f10b206ec305425584762b3c5824139933619ac09c879113da28c45158a2d01a202a41174153804608ec58284b906a62c9412a8967198a08a4567866b1336042c06989bf15a6054c1018a51135217145378a7d150227b446c88030b1a2f9c09588d30efd095658284b906a62c0c592801905960fdc230809a847700840774093957e297404942398b7e2c740f7422f9336215a116cae51172008c6584225843226f40c285508423113c10842238faa29a210fc229063d01d603a821f02ee2b1a10fc023160e26b410f87ed040e1a942c687ed0d5a05a429588dc843f088c0118b07043e266c2b4846d178d088e0118314843f087c57b8afe843f008c49a421d8c5e03c20e4c21d15b503fe0e48b0680eb006422982d300ea05dc21d407580ea16ec581846102ee008c0178b07062a2dbc4d68abf12ba01ac5c880fe80eb2c0c230822702ee008c58389ad00ca1b2c0118075160d08762338b02842f297c583417d82fa2c1a0f8c9b31681002652e800883bb15bc65841d7821626a20e9ca95160d072e45c8b0682832b3c2008140839322e43be41c5841a329409441a58d3a1a6410a419f933614f42c88624831b25143f281c9028b0d0410d41019c8a31f2038c011002a01c4583854f002e2d5c582407195ca04040388b04820300645b98469135a244c5ef832100eb2afc4d685af133609b40718b9104a20d52039c06b184901c60388ae5004208bc0bb80731866127c62a835115020404246407380e201cc0bb843903963b040e28f0300ea2c0a080c1bb0ff901d65728017002a2ba471784cd0042358411781771b422f2c008819f13aa11947898d290a2a26b400582b113362afc032847300ea329c5f78869184225ac0a2810101a639146638021011a35841178da10a0e154c1118a1902ce2d9c4118d770eea32da0a2c021008212840c68aee80eb05dc05e821d028a1ff2038cae5064200040e281cb13660ffc0388075002200545458b03034a074c4be8bcb00022bfc67884350ff9074e00081c5039626cc1ff807100ea004400a8a8b1606069457f8ac302ee08bc29d8363086a040429f8b22834b2b940bb8a910a2a3c4c76084cd004202346b0822f1e0636842838691125a06946538d2906760edc5f782b10a762afc43488c706c6308472286fd03ae215421a8d7710462d9c0e98e2f02cd075e4cd8b5883a7114c02383b883972b940bb8ad4838b0fbc22641a58aa6253c290416d802a2b4a085c5cb0b8e0852080c5cb0f8e0852069c2510fea26f204cc18119f224b2025caff0b22012c2b4842280972bfc2c885691965008e02580230196072c04c8b910b5a2b1c346869d124d012e01180cb0096026612887f50701012e0258b04812b079c0698afe8097008c0108acf0cd60d34178822918aa072c63b899b0b5e01ac3bf804b01b620dc4c78987139a1e7c66440678efe012e45381f30ce630c2011c1cb00320b4c5818b05069a31dc4cd82f1039e16bc011877f0096019c34e848f01c6261c5ef88390389019e025802303962c142d780951336073c63b834d00ce0c9c52884b904622bfc3fe80db150a0f7a033c1cb160a073c0118095069a0bc463b80e301b608c4528404b8046072c04a8b05039e0d341788c770ff62bfc25c80e317722f7c33286f305122942011c1cb00322c142d7809501de2c0c4cd8c77074e127c1a682d3000618a40b6853d053204045c88be7056a164c1288aff0c1a1ef425c854f0046209c4c086ed0215008e4a287e5043606144b381a5050e0264025802300cd02560e58019160a2c0c0e7834d05e231dc1698355012a25341288bdf01c605b45c885b116d1073e313858708f5016602c81f08397072c00c8b0505922c0a0e5cb050afe2c0a0e4c06d1289071641386f71639052e3bf8a270296223a0dbc48f01c501f6059807c8363171435641938a0e35846d08ccd1842329c0c984a8834f172c2e38218834311841fd419f95160e2a0c9c0dd139d06461328d290c6e095a0becae51699056636286c30c0e3584060411b811a08ec25681ae81eb1dfc4c388390f4e1f5408d40ef9606006416580f502b203bc49d8095167a2da429085b104a22e445a08b73060226cc032899b00d6038c565856f0c71017662d8c0f00b903be07787bf039103be2dd87d102b224ec0178177044e151439e80ee82b324ec0ac817d02ee) (ReplayFast.packedGroup 6 0x2bfc0dd8354814331f425480be811f008c0ff8a0b000f00c405a8401000e0b9c1748428800f00c4003894d160a08ec17680b51366026c0188bc7160605bc24f8085168a2f7c0a180a7011e1fc450381c70171023e57f81bb06a9001e5818b050136008c03c8add006208ec0fb80b513660ffc53c846917be05e45488465000e100423380bb0a9e07d40478e971ac234a41588ba700160fb47818e831d82055c5c08c2105f60b6437a8cb90e5e028452c88471c8a12a20abc0b50a9e07d42dd8157138a1ab40dc8091100906e60188b05047602d42a781f507fe05e41138a7908d2119c0478aff08ca2a440fb849f168a2c541da80a3186e00bc47141438476026c5e381ff160a0bb456580b5093e02145a289b310a21e9c2dd86ad02d214940f9809502861fc433e81c70679050e582823b05da127c0428b4515fe06ec1aa40078c82050c00340bb97de1e0c65380bb1925055e33c849a811f026c5e380b513662c142dd849f0fe219f45648a070172023c11d89c30b1e02443c281e7168902e63a387a702ad02d60188b05093e02e41a8835318260b2c581409b960a127c13b8353160a00c458182c708c20b2c1fb809a816302c405a410f8faa251a05ac699016a1f54661408f8476127c6728327168a07d40e3822a8097214c42a8aff0e8e19f41b884e480773a5c78180be80632c1402587c30ffa0064140866b047608a462a810f16ba00bc0bb804b09b6023c4cd87bb0f8606e40dd8b6b04562c0c31d81f5007600c45e3842b0a8208e2087c04b0f8a00645288b05050219ac111408f8032023c3488187056a2c12047cb05011e012c3e28a5100320a043358222811f012c00c87bb0f8611742c98b050476127c04686ef16060b6c18c404b866e008c11d8b05093e006404682f103ba2bfc017817709b62d744cd8cb1116e22ec3cf8ac907fe012c581810f011d0776017802302ee136c0dd81dc866f008c52886990b8a2f2432f82228667063c2748846864f1f64356411b811a0cec4fc842f0036046a191c16502910c7e0bb8ad285b70b6c038431d94ca2fbc13a8ca70642345a183cd6105562284075831d060508de2f481c38dd21e5418381c282f735844b2823702f5036e06d866500cd0c664bb80ba810f021c57f41159aea2bfc694811711f621ec4cb4113822a044a0dfcc97037d0c5e74b8196862b023414a876f1779021e3f8867d018a162404386850f3a1442184c847060b3c0c52c82ef01433c4c781851501410c0e4b2818e832f065c5c5407580ea3b020c1ce831d2e060a16ccaff1aee33a2167c22900a50706644873515f1016e582808d0576298432884a100b5046e28d811b0469028e4168b0481431d9c16c81c280bb316c02e81c0813f028c04f80a080b32c0c165805882db004c0b641d58452008435041c3859e07540e1418d9a160632120c621160d067e3fd819e806b00d4120430196622c1a13cc0cb04f22c1a12ec0cb0609020e12e808280a7008402942f3804228f2178c02114790bb61a980350ef503ae0758b0285cb008426f428180422b3a0acc159050103e607c8ca682d700846b080c1056205ac69442d590d2231c19c41919a2e0642167c2cf05a90b8e4b38ac68043008407742df81de358464986b901810b3e27080350cad0b2645c8b068127024c58342c5935a2c1a15dcac3160d013e01a804e817f00d405f405d806a0172107c035041d0ad601a8390856700d41bd400980122c1a156c303160d098601a826083ab00d40ea411f823e2c1a150c8b9160d00b60168b06853f2b9458341fb83f62c1a148c6b5160d0a363bc8b0685172d64583428788de2c1a056c0ad160d08261048b0684ff22e458340fd81fa2c1a13bc0350a1109ae1a48b0684d333fc583412182422c1a133c90d160d09965ec8b0684bf26fc583425b806a2baa12bc6af160d095645f8b06845b2a94583422b806a23aa0fcc92f160d07ae4518b0683b3117c58341d7883e2c1a0e6c435160d06b623c8b0682c326d4583415394da2c1a0a7c74b160d04ae3a68b06825326b4583410595362c1a07acbcf160d03ce56f8b0681ab2b6458340cd86de2c1a05cc035059d023e05c828d0175020645c8389166d00d64bd8023117200d43fe899b0b5e2a044b1407d95fe1fec4cd85910e4e235c06b814e80bf31ec484403998ae261a01ac153010226b44cd8abf117200645828035027e033458182cb0072041402f8153010222e44d68abf172a266c06280b10b0e11e4131897a80bf017c34e8181030e06144b38311050e0ab448189870c2a0b9202fc0cd020a0934581808300320b2c09f849f0b5e08ec41a86cb00da2bd467d810701e608ac5ef80e3000614b406a807d17e60acc1ee897d19ea02443358445035a2c540fc851a807326b44cd8abf117216bc57287f51a16099c3da8a750ea203d40948133107214fc58d4035845a02044cd85af04da22e40a989ad157e2e5400c803502ee30cc581825105962e44039894d0ce626aa01ac02302a6073417080230b5e26a4741823b1ac2020464986b9018224cc65380af10d2368461082e3011e345c16088b902a626b455f8b9500123a5c31b8ad9150224fc67f812b0bd62c0c00c8609004608ec6b08c930d7203044998ca7015e21a461088c705c61bd40c1899b0b5e14547608f131c8a305401a818f1d3e)) (q (ReplayFast.packedGroup 6 0x19941ee848f0ffe0c940368f131a523c0c653820f12660a8a01fc0071b42008c11d8d611a2e09d40608c9317da21a461086370066003c008804b05562f1c61a8e4518fa013c0068b03059a061c57a88c70dea14cc4bd85150c123b045828a9f00ae184c5e68f130ffe0c946948f03041e30542f5803f0cfa283202bc033000e061c4bd800f001a2c0c16680570fca01b410d80a104a2266c30d81b680af2d2c4cf8629036d013e019818713660fb4026800700660fb44d98187178e25ec5288c35009e02cc0c680550d56326a027c023000e00cc0078b0303ea271411d8d611a2e09d40608da119262fb416a8e4507da26cc31b801100960aac4348c210c1229445f188671956190474b83f71e260fb4781851500463b0463e80bf18b63a0a026c53314a2001c32f84fd07ba01542e584108097167c02682c0806700cc0c28057000e00cc58182cb030a1a74027804b14a208ec33c865f13b60df403780c9160a127c115825b15960ffc2a78085035e02540e781850276286c2c98259043101be0f9877f106e0a745ba813d1451015e0d881ff160a153c12d4033809e012c003853314a200cc34b865f06fa0f744ed806d0822086c2e582511606015403582cb16ea06d409e814a806700cc2a781ff036100ce019800719262fb411d8d611a2e09d40608da11606391416a803305961824027804b000e3684011823b1ac2345c13a80c119262fb44348c210a6625ec28a86371d82123c3ff83251e2634a4781859f182e0a940808b05153e083c428803f1829015629983dd053a1f94036821b04a2266c039404f80962f1c2998a5118121a7441381ff1606153c03285d08097001c6d080230476358468b8275018200cc6498bed10d23084299897b0a2a294431b8ec11366184c7898b031c8a0b5430482cb0ffe34a42cf8c17054a0404582804f04562a7c12d8f03030a2bd41078c150bd619f459d8837007e10f438886651752175444c87e51aea074410d403f9926345c31b8da1047616745ee8ca700da1352019c033160900d657f8ac90cfa29441be8067012a0cf2019c007045208ec0ea8c55004a2bfc1158097006608ac1fb842104b606142e8403380620e0401a809d07da05040a3843280632b24140866b047608a462a85cb017a030c591854f1336164429e879f075e017c0334025847608a462a822b037626f4112818507fe096a003c97b000e1a640118031004a19e4019810f10de14ac4e28b5280672c1411d809b0cfa2bfc74b85071ac2001c68b827501822e9c6bb8bc70cf2173424f80b10ce619040188b03059639143618a510d3214547898e830dc21c6436f86dd14ca146441181ef164207fc2bc82fb0dfa00cc4258c931336081c11180570c4a304413d40338046141c7608c4718fa12a405f82b31e050096582800701620094064803314a21a64111866b050100ce00385bb011d00960198ac915fe08ec565856f15722c1424f80071606294434c8079006200fc00287d5004a00cc11487d5004608ec565856f160a001c6728a51093e00c40d5866b07ba21bc5a940258b7614cc111899f021e19ac38b871902a207840f1851b061e012c58280250455012e0258add0456142c02a806e8097008c2dd8bbf16ee18e443088f1053500fe582823b093e001c0588ce50d32029a019cb050476127c00380b119ca1a640198837014e001c0588033106e00fc5cd808f10760834582823b093e001c0588b0319ca294434c80310faa14cc11186d10cd609ec38c808703c20c3c0508b05077a0f1458182cb093e020c02b8b0d0a36116c0518b14807f20dc0038699007e229c02588370dce1b8c453899b0b8e04ca025c023009619fc42a8bc90136001c01180310d3200fc025867f10de2184389871714a201e44d8865f16da0f7451687d70f960d6423a86310ca9029e0f98cc301b63362050c99b04d9023e52886990faa14cc54b823080972f1c2e687c1093500fe299810e8067008c04d80311676012c01f803310de171c33f4033960a008c04d80071676012c01f849f016233945288699006230246588bc9117a26c44c8898700661dfc2c389048097001c34c85190a561b9c087403f978e00fc56e809b1676296c0038a510d322f1c03c8031015626c424d865f130e21443d58a2d01ee137436a86d710f20d6448e8124807f15dc0f74007800e00c458182cb1681001e003802300622c142dd8453013601e47898e8313660fb41ff84011e06023c2a782d114f200fc2348bdf009602d433c8b6d160606540508091011a25ec5bb886f014d028611d80310a2a127c5a28c6d08561d1457f81e10e6a146c011823b1d2e0b440bc8d611d822c0c722816f11c634a405d8d01056221a416a82d91842028205ac023011e153c0fa80071791012e011808f0a9e07d4018840105a20ffc53c817904762c140fb83ed1366001c2dd8079093e0ef44be83b50cfe21b4437886716062a4423280b50062001c0118b050b7625f433f886f077a026c200808f05a20ffc53c8469136601e433c8b6d00960244053404b804600c4200808f05a20ffc53c8007160a2c0c2328179152208ec2dd897d0cfe0ed40fb849f168a31b458a804a816b1ab44e287470c722c544c98b4502a2024433583b10f9a27aa053c3b117aa17d2047cb0504760bb424f8085168a023c636842b0e8a) (ReplayFast.packedGroup 6 0x9344cd85c5040e0ebc039403f92f60024528853300ae251c4cf80e50e2e02ec0d4403b94a2006414c886110e602b401d85b10b52209c396403b80320a644308873015a145c44d889710ee1c543148d0b14a214cc02b80070ff234442fa803b0d3a249c14488010cbe13fc02c809500a100ee3f2806d028900e601b8aff075a05c401c8629133d00e600c803303022c0c233843b05ea00dc58280271e0600b45288aff075a092c3ff803b02e2001c01c803f0c4e09b40fe854b025a04142814007800e0d7a02dc00700b501f6003807d160d02060038081160d041600382c88207001c13c4093800e024a080c007058903fe00382ba81fb001c0be40fb800e059a004c007001103de00382bc81eb001c15640f3800e0902076c00706010106003804081c7001c1504029800e00a206cc007053d035e00381fa814b001c0528b0681ab001c14840cd800e07a2056c007015903260038984818f001c10440c3800e1df205fc00701f902ee003826a8173001c13440b7800e048205ac007047d02c600383a3160d02be0038266814f001c132409d800e095a04dc007042d026600381f8812f001c0ec4095800e075a048c0070399023e00381ac810f001c0b04085800e2c3a041c007039501e6003815280df001c0a74065800e0f0a030c0070255016600381d280af001c0944053800e03d2028c0070c91013e00380f2809b001c06a404b800e2f2c5834049800e18aa01cc00700662c144cd827f006e2bfc0138f03005a092c1d687ff0302294401d812906be006402480070066266c030827f006e2bfc125835f003200e40888393038900e6003806104fe04a41af89e1083220ec01c404981c607cc2f0815508360fe408f8a1b0686014201fc00715fe04a41af80e302aa107420d814d009200640f9800500b100ee0038aff025202cc06280db15a21bec5ef81550836076a016c00715fe03bc6b082df0d6e2e9c016850716420bec6bb81290032089c4a682e5027e244c04c8bdf05861cd462386f5000e3c4c03a8e830a2a03b40c181e514b23a5c4234027800e00640198b031336009c145886f10da25ec1af8129040a2144225803b000e04a400c80650cca1c445ef8b730af60a2201dc4d50fca001c00c8b05160600ec4cd80270516218414c897b0b5e097c1af8129040a214401b8aff04c6038c04880a100a62e8a013c00700662c0c01d835f025200641028851004e259c5b1850101b22f7c277811d0b5e267a01dc99b000e04a400c8b03040a112c1f7836517be2c141af8851095e00ec00c83a70696279c048897b04c500ee14581cb12f62184131829901c6161c0d640338066006201bc019006e0b2c5814037800e266c0e581eb0076012c41b8839007e00dc026403b800e04a41af867d160600ec576899b0b5e013c41d803f0226035a027c0071336072c0f5404b800e24d44cd81cb043207ac003812906be19f4581803b15da266c2d7883b007e012c06b404d8fca089c453869b1449012e08181070c9500fe00388370b5e008c41c803703e608f441d812906be19f4581803b15da00243fd899b039616440778019039a1ff40208ba5160a12840f3815f02b603340f782b9035e012c0038009160600642a082710c960cb41958331061e00fc23d8a0f04d5012e5918625161a09ac1988a0e807f04441ea80fb016e088201bc99b0b5e1ebc29f80368077001c2d7802313361dfc3d7853f0b220d7c12a8037800e0a32016c00701de35840948019192600ec653802d0b5e266c31586370096345c0d18823182e35dc6ba859f049a34a433e80230302210c081810716062e341658467007e20ec01b877f050e1c0c3d7404b800e00b4315803b0642329a016c0070076329c0778d6119261ae4025804d005a329c57b8d74805b208c5328aa715ee00b2026c0070521012e003803b194e03bc6b0812906be324c68b81a3104635dc6ba8637182e167c69481810096072c00485af133603fc5818611024e08b44b1810508ce0184095896f08ee07ac39382010b6e209c08383e11449012e0038ca700320b4c0e4899b054207aa01fc00702520d7c00c82cb15da00dc18d403b81de35846498933065202bc68b88230c6e35d41138c170b420264694403591422e24183803080670b2c58140319d2e0cca011c629033d003e0b9818b17a1001e003800f003208a401881a50432094410a8185030e008c5824025818a036a011c02314a2001c0078019045208ec1408c55004a096c188866b04c200d44d9829c8063001c0078019018e2c14012803115fd008e003800f0032008c11d8b0302ee2da40b685cb018e266c2a7879f0c720b6c0f68b5d1609003e58182cb160a003c4cd80070066089c0f8894d0a420c840bb86a7045609440858bdf15962144039400f8046266c0038033044e368411d8d611d820034007801102ea2c0c16682bf18661b2c0858c930a2a0b7c1288ca70142186c49980af03e225343538869118e30e47898bdf18422bfc6bb82d901c61904283809906d21bd4722813d175231f4075803a8067001c019803f030e00440078ad2807f00cc007800d16060b340c3803f13620c94026403f809e008c11d8d611a2e09d406080071b42324c5f688c710d2308431b8033001e004402582ab0dea061c2998515001a2c0c30482cd14a23b047228c7d007e)))) (q (q (ReplayFast.packedGroup 6 0x3246bb807b18fe0352015c009020600ac25080c2805700140048e83045208645828019180a1a4c6d080211ac205ac6668ca7122234a406e886918422e2462d82f300d206f416c88a101d2063c0b18e9f05de070c0a482ff1d8201d47558ead0e6a2b1c494892301661a74528823080473a0c6078163046d0066004800504520084580824f0486046c2568a188023002400883bd160900460048011011a2c12008c0091606008c102801904520084003805701862c1425080a70ca219ac0084023800a002400c802f004235846668ca7175a030417082291b4221544298103122208646948bef05aa21a40048005005e093c12180071d2e3914010822900ae030c0648b051d0600dc25080a71aee2c04328819300d2011428d818303320a3c051884706ea15744a78077087e008c2048395006500660048b030006010c197886d00562c0c10288671336000c00482290186006405380c710d900ae0158009011a2c12015c0050012001c017899b05c208a442a8103043a08642d780d511da187413e8ac70b1a09bc34e80850a06261c0ae83d88033001c5008c568023001458280571336146c147837504e602bc500886710da27aa002c00515fe1ff4037808300f90016004802f000a00e4563818700562c0a002caff000a01bc030816900a9001600284a101062bfc07f805700a10016004899500120014010822900d100361198008801700241148021081e10340d5400592f6002401780bd04520124002818704290016004802f1b42006471780211ac22d34694800b08e60ac40068ec11d2e001474180bd1aea2bfc01e800d0002004201ec1ed15a625c419081ff0d3a14cc18e8823022e30844b5803d15fe1624058800d03fe05a4041830c807b02745288c0902d21cd458488b5197200f41428b031c8a211c5b388a114b207040bf803e80ab020c5f14049801208a40c28214807f221445a88a70da6278c78181c28023025c040400d805e00e4006801100562c0a006cb05005e00e401f8aff00aa003402487fc80ab00241d5808d017a07b41898971146e04341cf404980120194171403f807e0b74581403f81060b841864029812200a2011cb0308b60cd2002c0050046020c57f80ff005201bc030816906fe03b201ecc5b1c8a2e2201dcf1301ed008e00480bd045200bc01c8215030e00ac5814005800a036400480bd045200e410a818700562c0a002c009003a006471781991d2e10bc74180bd004235841148d751d8200bc07e809b1b4208640b583210d3a1adc239831d1046045c0118c210dea325c0df884714b205fc0028f030386285c1238e9e8057002458282dd00fd00160048a51000a00740108b05011a08a457f8b3f0c1619ac1be819b15fe03fc0708066803300240108d610056011c68b8275018200ec0178da1007e03f453282d51aea208c00c8005022a308457f8e4505fa0bac17b80431d822c141de808d1d063a5c0cc8023197212a4423803d095e0a4c06b403f8076020c57f80ff00520334030816906fe0ada00cc0090056011c68b827505f20bf417582f7008600ec7608b05077a008404680bd010608a457f80ff0aaa2f4c01f8009005e36846ba81590042358406088fb18420a5c37e8e8313fa3a5c65c8e45160a0ef457f80fd14ca208c5b384a9108e00f4257801901ad00fe014803f00b500f65818305055e118420e8b0c8057002401d8b05077a00840468229017a02242aa80f1007a04640cc802f1b42094c0028d611a520ac407c8bad022a30845f788c7051e3b0474183211d2e064437a8cb91606391415482cb095200ac184403f814a021c048403d801208a405e802f043100ae0048b05077a0234257844b00560c2a01dc009160a0ef404680bd045200bc01d82d7007a037c3de403b801200bc01c82d3160a02f43a786a880730024009801705c5008e0178da115fe2d9c2d780230e3d00de0048b0504520842019cec1060900be4cd80830b8a01245b0885301e900b600480491999009e4b2818280332c14045838e8013009c7818b05006e00cc0778057003200b42998a51007200ec2d78009018a199406d87111956302427e80990baa2094433869b104e12843f280950b1a06bc15c807913362d82004c009006e2bfc0198b05004e3c0c016803900d600bc2d7803b14a214cc02b899b12f6171402a865f0362081c01f8033160a009c7818037005a01ac01785af00ae002452880550cbe1714103899b0106001c1d7403f823a23b40364009806e00cc58280271e0600b42d78a5100ae1a74047803f053a1f8c35d8033160a009c7818037005a00e4035803b0a66294434e8c0912f60024105802f0b5e015c144865f0126294429980191456296c124889310c221cc43b811d03e6145c056847f0be9024e0d8806d0352091402c8566811f00cc58280271e0600dc0168039007614cc528869d181225ec4cd808303e6098c2c3808e80db04740f985650bd901ae2d78a510a6600dc0198b05004e3c0c0168aff00ae01b434e8c091336002401f87e31a4e0944126806b01a201cc0d4829d048a016435d856714b615c2036cb0501c616bc29980370066009c781802d00ae001c277806d01261a6405a894700b21c5c38980bb105217c2036c03715fe00cc58280271e0600b42998a5109de0f74332865f18de038c2d780070426) (q (ReplayFast.packedGroup 5 0x4c42734019800a00240058e2f1e06003c00d8a51002200b44cd822904a2006476080cb0b5e255c4a18533034a302445a807280330024002802f1b4200846b08229002224b469482b1005a329c06e8869184239147178b8905aa006418b800b1e06003c00d819111420c0c177825114a217144cd89951606012c1828461000e2f1c05f8017040e235c0f7890300be07fc50a80290ae60fe44d74017801200147178e45005e0084008802d194e08a44968d611b4206444508d29056203744348c211712259468b8c5f00163c0c31b809d0f46008a007c005001200bc0108011005a266c6b08229125a34a41588ca701ba368416a8e45160621a4610804d009e080c0098017007206140d0802b0002089476080d31e26006400780fa80570024002802f0452004400b8225004200b4653892d1a5203746b08da105b2039c0c84029801200bc2a8821e80370024008802f0035002e002800900162c0c00880210452012c582808d16022cfc5eb83c10c1619ac01481df000e10145288415004e015c67a819d08ca21441be8b1511be019c49b85871885002e0048995001500a65818461004f00cc004401b80e20c7a000c009005e172c46b8001043d0046041801113362d82008c083160a00a46bb8005001200bc0108d61199a329c5d680c10d6e08a4580808d00220b842838da111f6308417d8b031c8a1bf4233846108b6119401e8e2f0036009c76080cb158e00e40c3802b062612bc1e0809f046900a60088b0301fe11a423384610cfa0a0c0c4802880370024002822900422c040468e5b085e006c08d885d10b62ef428d84a1170a06ca013c005001200bc6d080210a0e35846668ca717de208c5b388a1175a030447d8c2118fa3c4c114808d12ca009c01b8bd700f62ea46028165019e29640bf803b064500f60178011000a00241708b031c8a00846b08ccd194e2eb406086b70a0e23ec6d08c2105f61bf401e8009020500f6004845b08ca08a410c800d000a002422d803d1d82368401085071ac233346538bad018223ec610846717de208c5b38c7d08c23c4c1148215150e10b403d8ba9182a00fa006c009000a090c114802116021574006894e806f3c0c01b403f800a002430483bd0042023411480371e0612bc18a80a2807b0024002822900422c040658ac7024608640c3894f079600e435440378a2a0174741400d895a0032014c0ff0051004600482e1002200ac019c995001208a40108405001610fa015c009000a3914717802f1b4200846b0810302d633346538229122234a406e886918422e2416a821910a6215474b85071e0626545828019032e00ac5d480c300a6) (ReplayFast.packedGroup 4 0x5e0048229001a29444ca80bf00ae00444cd85c50016013402780ab0d2e197c05c8079026a018c07988b10d7a21f44398a2b145a1b4c23b80a91a25004e002800900420044016899b14a208a42e28995009a013c1018013059e061400080d3020202fc10388d3002e0014008802d13360094039401795620bcc2508138801b00240028b030022002c165802f004200b411481770a4201c4229804715220c7c09b80b7021604041278b05001a0ef41dc819514a22e6452a800301421dfa005c0111606002c16e82e100962f8a007c09909420bca005cb05000a00240178021002200b400589951e0636846b08229125a34a41588ca701ba21a46108e451c5e2e2416a804d009e18dc007801b1a2e06445288c5f1142006410c80cb1d82005c3f787fb1aee17ac44c817b006a060c1778a590386008c1918c05017e0d1c444805901e5005e0048011005e00644de869d045208640058e2f1e06003c00d8a510096008c00b8e5b161230244fb887504b9005e0028009001600bc1148011004200b400c899b125a008c10c80cb1d8226f434e8e2f1c8a329c6b08da11e06003c00d8191114229442e289951a520ac406e886918422e2416a804b062e0c0c3978305002e001c05f8573040e007a011c005001200441148019005a069c025822f0b0e))) (q (q (ReplayFast.packedGroup 3 0xb400180a10461003e002800900422654581800b059608a40138b3f0782182c225846508b6102c0ef8315054e0422000c0050012008400583bd16060b2c1148243049e000401383c108960a5422d8315070624da000c009178e094400c8a51132a08a405f8013002a00245288995002e000400d80c5004a1994007401b800a0024008802d0452171400b820714a2265405f80071336012c02f81f2802700140048bc700260034528802f002208a449685c5009a013c02585510052069429981ff124e30240f781f30cbe161c369812f09ce1c4c23a401980120014008802f005a08a4496853d124e1a74413810b0af1) (ReplayFast.packedGroup 2 0x16440488041166a128431140038026078400185eb003a03ac60a819903061cbc74b803114b2070c50b8e9f1d06303a001c005001200bc114800104320894007801314a2265405f89bd0d3a069c001851a8027002402b8a51132a002c008804b04520bcc49884a10d7a2bec433825c800700140068a510022)) (q (ReplayFast.packedGroup 1 0x34a4158802d194e03744348c21001a064463e8d1718be2c0c30482d50c6e000410c822501963b040078f03000600240028bc7000e008411485c5132a) (ReplayFast.packedGroup 0 0x2c140048005001600bc0108e451b4235841148011125a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a0089060000000a000a000000004000800004000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a0089060000000a000a000000004000800004000000824000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a0089060000000a000a000000004000800004000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 86, 107, 122, 157, 159, 173, 175, 205, 206, 212, 215, 219, 229, 231, 234] 0x4a0089060000000a000a000000004000800004000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j17.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
