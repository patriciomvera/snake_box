import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16224446889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e2344678c9)) (.fork (leaf 0xee19c2b837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xcd593242)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f841) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11f88e)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e31c4784f)) (.fork (leaf 0xea1cc32855) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb5563234)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e821) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1181c7)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1021f42e83d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11e88c)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb155b2b4)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13583a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc39857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb956b236)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x132834))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124898)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43a869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xd219431825) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61d439833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623c45883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcf597242)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722dc53837) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x12622c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23a473869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c460881)) (.fork (leaf 0x1da2b45582d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11b806)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2cc51833) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x19222424809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744a88d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc3d802fe)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d439865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb355f2bc)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4e899) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xd2d9e33a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021c43786d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235462895)) (.fork (leaf 0x19224444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4d897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x5d03a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbc5712e0)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x14224447889) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x141852))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x16228448889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234467891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23344684d)) (.fork (leaf 0xea1cc29833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15623445883) (leaf 0x130830))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xce595242)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d236464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1722dc53897) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f478881)) (.fork (leaf 0x17a2b45582d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb6565234)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2444788b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd55a3246)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233448851)) (.fork (leaf 0x1021fc3785f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x128649276))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb255d2b8)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee35c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b448831) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de39c6786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd1d9c336)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x16e2644b893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x1762744d81b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xba56d236)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227448821) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c63847)) (.fork (leaf 0xfa1b43284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1822e45b899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x122894)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc4b837) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21dc33857) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da39471865)) (.fork (leaf 0x1b62744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb8569236)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1c22844e899) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd65a5348)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2644a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f879) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb4561234)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f89d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x123896)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c437851) (leaf 0x128820))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1a233c668cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3544a855)) (.fork (leaf 0x19226444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x121812)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbd5732e4)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63cc71873)) (.fork (leaf 0x16629451883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12581a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c64851)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc5588f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c71867)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcdd94242)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2e45b837) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469853)) (.fork (leaf 0x2022043e879) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2744d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5d64234)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1b23542c855)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844f899) (leaf 0x140850))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xd4da2342)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16625c49883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234466891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d88d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422644a889) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be35c69897)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c456891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de39c678af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd1d9c244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x18628c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45682d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x139842))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb9d6c236)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd7da8248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xea19431825) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15626c45883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x122814)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1622b45282d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da394718a5)) (.fork (leaf 0x1762744d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb7d68236)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844e899) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13a2644a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x17e6f55e8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2844e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc4581300)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11a804)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44888d) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e891) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x123816)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1021c437869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b23544a855)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcbd9031e)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc33857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x6a054)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da39452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbcd722e2)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16224447889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0x133836))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43b859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbfd782ee)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19623445883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3345686d)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xced96242)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635469893)) (.fork (leaf 0x20220438861) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023e478881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6d66234)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x106605408))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f891) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x102169) (leaf 0xd55a3344)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2a452825) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16626c49883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de39c5786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xd259d338)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6584b)) (.fork (leaf 0x10116f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c69853)) (.fork (leaf 0x15224444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcad8e240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbbd702de)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x12223c46889) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59833) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd8daa248)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xfa1b43282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13625449883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233464851)) (.fork (leaf 0x102a03) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744d895) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61dc39833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644b889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd0d9a244)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2744a815) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc2b837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124818)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de39c578a7)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f861) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744a81d) (leaf 0x13c848))) (.fork (.fork (leaf 0xda19422825) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb4d62234)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744680d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d459833) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xd45a1246)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c434831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2844f81f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x121892)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbdd742e6)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d459895) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12589a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28644e28a5889f7002452789cf146a297a27cca15145a132227bc75509cb1d4c26244e190d62ce443744cb943e288c17044c9941e2d1c50544c792ca259c15a44c590f621d416a44c394f206d40ee44c186d6115a25ec8dd097912fe12788c5097b237c16a44bb84c20aba25cc62b12ce181225bc6af163e1aa225ac11f02420ada161c2c305820aba127ca7b1182093c46244b39e7e3d3a1cac3951afd12c61ca8d7c895f0e546bd44ad872a35e2255c3951aed0bee17d8c8e89530bec64644a785f6322a252c2fb1911128e17d8c86862f0c5c64044a1862e31fa24fc31718f9127618b8c7a89370c5c63c4327864e317a24bc32718b912561938c5a89230c9c62c448b864e315a244c00b189d121e1c98bf888ef0e4c5fb446d87262fd221fc39317e510f61a08bd286b70d6c5e1443b86b62f021b1c36317690e5e1b18bb286472e941cb8323172d10e61cb8b928867244c5a089168863287c296871a885f28e4405898c885b29cc04b841d86ba044220dc58114aa1e221e5c2bd055d0f2631286ac878f179c2f48a88878b1fcc4cf882687870b6c29288a10a310e8608a8a72873f36444068d92872b35cc0008d7486cb1d043a187450e8e0b544488893151100965398111004a045a1abcbcb179a0d362978a76864f314c16e8c54862f31d43188c7685fb318455f8c6285f7320c1778c84819b15d40668a78820330fc61e8ab9182503de61380f71851002e0058c39184e30a417c800b071e0e4c61c810117d22fe4605800b07260d0461c81011876307c6108c13180e2fdc1cf8be485f32ff455b8bfe820330a46138bdb15562f72005c3a102020e4c5fd838f17da0d945ec835b17920bf417d8317064e0d3417c800b1e9a3d2c5ac400b80162d9a17cc2f916e90d361a68b7e864f0c9c5c64317862e2e7217dc2fb17590bf61ab8bba82030e4c1c7834106b60d8c6078c1117fa2ffc5fc8be917d62f6c5ee8bd517862ed4080832305fa2e545cb8b91170a04245c14101974a2e7c5d0810107290e861c9838f0682308c6128c13073a302c5fc8beb073f2f4c5e58aa517990e766098bfd15662ffa1cbc39717020b645c1439785fa2e121cac5c114e50e4e5f782ed17e10e3e1a0836517ad0d061c7839306820c8c17e8ba717522e845ca8b9717222e140838b8287270d8c5db438f86b62f121b2c36506c60d5c5dc436586b62f1a1b1cbaf00062ec21adcbbd05b62efa1abc2fb06822eaa17dc31705f62e6a18bc327062e2e2a193c34d064e2df21a6c34d06ae3d2c7a48b5686af002c5b2434d85f22dca1a0c2fb06462e6217dc31705f62e2218bc327062e2dea193c32706823d247a38b548683002c5b1432785f22dc2191c2fb05fa2e1a17dc31705f62de218bc31706463d1c7a28b528647002c5b0431785f22dba17ec2fb16ee0bf418b8f431e822d3a18bc00b16b90bf617c8b6a85f70bec17e8f451e862d4217ec00b16bd0bee5b682f994de2da2005ca6b16b500260048af300150bde0048af100150bd60048aef00150bce0048aed00150bc60048ae50015001e0048acf001500160028a99000d0bbe0028a97000d0bb60028a95000d000e0028a93000d00060008a9100050b760008a8f00050b6e0008a8d00050b660008a8b00050b565388a6d15090ade5378a6b15050ad65368a7115010abe5358a6f14fd0a860058a6300110a7e52d800a853b295c005429793be002a149c9dd001509f64a9800a84cf209400342559046001a129c821000d094640f8006849f2074003424d9036001a125c819000d08ce40b80068453205400342279026001a112c7d90005088e3e9800284431f3c005421d8c8a001a10dc643000d08663208006842f18fc00342158c7a001a0ffc63b000d07d631c800683cf18dc00341d58c6a001a0e6c633000d06fe3008002837717fc00141a98bf6000a0d1c55d000d06462ad8006830f1564003416d8aae001a0b5c555000d05a62a9800682cf154400341658a9e001a0b1c54d000d05862a5800682b3145c00141578a2a000a0aac50f0005054e28480068297141c00341458a0a001a0a0c503000d04fe2808006827b13fc003413b89fa001a09cc4fb000d04ae27c8006825313dc00341278996000a087c4c90005043626280028213130c00141078982000a081c007097e001207dc007097a0012078c00709760012077c00709720012076c007096e0012075c007096a0012074c00309660002073c00309620002072c003095e0002070c003095a0002069c00309560002054c00309520002053c009094e002a052c4970011028e24880088143122c004409f8912002204ec43f0011026e21d8008812310e4004408586ca0022041c255000901fe129800480ef09440024075849e0012039c24b000901c6114800080df089c000406d844a0002035c221000101a610e800880cf05b4002406582d20012031c165000901860a0800080bf04f4000405d82760002026c0a3000900e60508004806f0274002403380ee0002017c073000100b60378000805701a4002402980ca0012013c0610009009602f8004804701740024021805e000200fc02d000100760028023000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x218e2368c3286af0d5c5e747dd8fba2f7a430ca770a56217653b87450e290a6e6f1829b1bc9216e68d87491a39216620189d506d20fd2425ce3311c238d2424c92b0d3e244c41882b4908f137c429483d804a0ada41dc6c9034e209616a8823800a0ada410cd59041a355a40fcd291a362b2c68e481d9bc621f46f2481b91d62a223e2c23914f51f0e26287c305a91eee06581e88b73286450a8a888b17287c5118a7b04720ea2244c3f515b20fb223bc23908c20ea2106c7bb14f208343e28a72887b29e40f7866a83bf29e40f781df073b06dc0da82ae872718bc352438f86e210041d4434185b21332030c3f507e2007c030432794ee1c6458d8714862f29dc50e83118c221c42030c06100e20aba17ec6270e861cda17dc8a1113a0ad207bca7307422aa408d40f586220c34543400b85fa206c17d831706b631cc1938477087a002c1a0838f0726313c61e8c5117fa0e7407a8bff187e162c5e640f597a62fac07b8bff17fa30fc61e8bdb17ba03d42dc8a7281ef2fe45f28bf7181a307c07b8c34887b10f460384890202306a23bc489020211dc60f8c370016314240dcc9119350bf66588caf10360bf464f481b86b631bc25084a9092f324464c435b892e206c2368c3706b611dc610481b989a11b46188c271852312c61f8abb187911b61ad8c1d18360e741b1c32318050d6e191843d18110c8e236881b103a0d6c1b18819064520761ab8bd090371f745f04819973e13d45d048179aca001c6b348159b3e00146d048139b5a20dc6d74811902229cc73783611cd9204673689511cdd203e77184051dc9201e79782f71e61121e79b80091e7111de21e8c0d090e1f741c78be8887b11dc40383570879201e3ee8be48fdb186c38847e58c5e1ec439d47df8b22145450347dd97b602645ee47db987a30fc2fa87d98bde0b523ebcddd1be237cc6f18de51bae2b746e747d58c5e1ec428b47d385da0ada3e7c92b09ba20bc42647cd943a1b7450747cb848609ac11547c98c4a1aaa3e1c7f110a91ef63a2874309891e9e293871a8f431c5c53b47978c361c5a2b1c9b1132d0f6676183d91d8915862b0856305691e5653b8a1f0e251aa653b81e7039a1c4a0a9c6a90eba054c16a47558eb21d542a9470f8e1e29da3aec6a503aa1aa23acc7590eba13123c5c08f056d1e067198e350c8223cc53d43cb85720f2a039c2ff00e60c123bdc40902e907fe0e681ff0d4d1dd653985cf0e621dbe2ed82d4808712d415b804301e51dae201837307510f461e883d3056d1d8605b80bb055d1d5e1c28383055d1d4e1fe8407150d1d46447889505a91cc653985cf02c6172a397c8c114f51cb6230837108ad1ca64e986a48e4717c42f98a888dff26844ce899b133e0b542f586fd8bda2a2237bcec313463b12379c4bd06021bb647788f505a91b5648c8b1712351b4e0a6854a84e309c41f946d187a605341d646cf87ea2b6c1f746cd94f2081c0f046b99276251454446b586ee0fba358c5f70bf22a2228ac8b50a291abe41782b48d4326b44d38a888d3f22cc41789128d2b15b445a89128b7f3c2c78685bf144229ea348c75115111a3e3ff85fb0d1b26944d58a88858b0b1415d85670c8518564a486148d17332c67046898bba177c3074687928e2472341c5370e7119fe316866282330464539467d94f2192c3c3467b919229ea33cc9d70cbd19de40589d30a8d19d63df853d0dea1672336c56d116a246228dc51b0a5d19ae0ef8a788ccb0f7c54346639476131c330c9911672265230ac7c70c29197e1f68ae707e1197677b82f31df118ce49586328cb72b240ef454982ce152232bca79040215d2322c8091319190e41589188c8338cc18a8e348c7f3b0c76289b113660b5231ec11b14e518ee16a87f1119104565398aa7022915165058b311421026604c854514e518e67038e1a8c6f39ec1788e7c8c433c5c3104635900a08944c946338ace20ac48c855b968e156a17ac2f51e45188617a8f208b9b173453d461d933a266c54445078c9218ac2834617935a2a2230aca4f14bd183e51a8a2d1511181e2e88afb0ba506e60dc8a770c071d0c39e460194a228d43de8a5e8bff17ec4c689ad146a2a222fec7ff04a217ee4c78b4d132517a61798a868bcf254427985968bcb158428c45e38dc218122cdca410b3517361728ad305cd172635a86b91511170676183d51d8916fe78584671e1916f64388aff10dd0bd678e82f51e3d16a641788b30fc61f822d2c62f1319168e3df859c8b2f165c53945a19256156a2cfc4c7140d167651d859b8c5e1cca2cbc5cb161a17322c8c6f50de60ad22c7c56d0b591636415851c8aeb29e40d781dc8abb1cf459787348ab7159c2acc9471229155e0c3821505a915563528b230d4d154e43b8879151115462d68b0d0b55153e3ce8a768a9b064416a454b875a2b4c1d7454984ce0b522a3c869167a219a299c1e114f112fe25f8a7a8a63131c21741dd83ba29e2297c8b50dea15b428c451d915624fc48d45178de228ec399451591660ad2246c2f50919144e1bb842e8a231fa4426425f925615cc2d6425984be0964157450f87520ec403283d1056d12ee13284ba884b108c21286a48a1b287c53d4509947a1cca283c2dd0dce18343024505943e2822281c62b0d4914060a684fe89ef13dc3e844ff86260c3c15b44fd9492) (ReplayFast.packedGroup 6 0x3892255c4ab11f63842255c49d11e6380224ec43b104237aa21dc39f102a37521cfc39f087612742558d88873f0e7c6e0443b8cba10ec4768d4e8cbb19744748d388cbb17944738d228bcb128c40d8d0c8947128c40c8cf88947122c4078ce2891709644038ccc84b300c42518cb88063126c2458ca4801b003c00682d900ae0964018407985b602dc03e81ad00f1178e360819f107514fe329895f05ba18ac30885e28a6b22c429082db0dd614fc2f2451b81ca034c33f448f85b614d428d43e7891e0f9a191c32312a90e5e1918c2d072e1f74622449b8646126c3d78c2e8b7f19742df49518cba25424a0c94112a127867608ed293bf3afc76949dd9d823b424eccebf1da1275e74b8eaa93a33a5c75449cd9cb212c24e3ce311c8d27167178e46938338c472249bb9c5e39124dbce071c3926d66ef8df4935737846fa49859bc237da4bfc4a71b950e566a1839492fb35141ca49719a3234b24b7cd171a5925b668c8d2e92d333b4681495999de3412005c00b19b1255e0058cd692ab30b424d432392aa0c8c602495598023062243cf27090d12a6792848689433c9c79544979e4a3caa05ac0b5198110e605a8cbe801702d40058cc286b710e465340b592aa125c25484a1016a0d6c6384955887232b24a9c4391951121e794848685eb3c6417a45bf9e1216fa4a8cf070b7d2196782886492933c0c432465d9dc219724a0cedf0cb9173e76e85ce92733b6c2e745019db21402498ced70a01248e74d881192423a32258ce6b096112be73484ae8c6f399c31b88111ce918de31b8e829243247c4908e61102239c2490c6371cfd247e72589019c6e23fe71088fd9c1a23ee6fe88f39bce20866e88815873e36f2253cd8f094d12966c684a4893f362c24f48139b0e12721cfc4ab102620546c2839f1b29205640a8da29027204c6d843959aaa0e52248cd53092110fe6a8843e902f353421d44ab91da12ac40b8d4b1042356a40bc8171ad123b669a88e99a3e239e684881b99ea206666f880f9992201e65a84a38916328224dcc43072d122e3ee88070946126c6328c410915201e6488c928fbb30ac3d7cc0118290d5e5c8835689672e3c1ab44878966121c4038f34890f121c79e44b389661ebc4038f328f5f121c79d465d8cba3bd44078eea8cbb197477f45cf8b9e3bcc4078ee88b9f197477e45018a023bc44078ee68a03197477d44b18962204473c44b18c6e3a1a257c4af102239da257c6371d0912b625688111ce512b631b8e80894f129c256839f1b3912b640a8daa894f204c6dc44a5894a129c1cf8d9a894f20546d444a5902636da24fc49f094a0e7c6cc44a5902a369a24fc8131b69127624e849f073e365a24fc8151b4912764098db2872b0e5424e88211ac5127640b8d70892312c424888211ac1124640b8d6e887f12bc21f88211abd10fe40b8d6c887712b421d88211ab910ee40b8d6a887310e425380b518d6127a21ccc91192d0e5e1cb84a5093a12446334397992232521abc43f0fba0d5c21d83970872206227bceed13aa3bba1b0c9630c221b9c30242e992a20d84539407180de29ec035807105d214041d44007800e13da110ca730f5e173c11086a68fc338cc71a87811035158e3ff85628a3f000441988050fc1146616d851f0a311f2635987c88f8b28745118a1f0f8a0ec23e5c0010f95050e16e836f0292050a2c5ca1d0b151ca602a84f50e51239606581ab040607a2391c2db012a01e237fc3d30da518564cd899d0e461bfa004c0090c2916a600085a891c70b6c2f2451386d2144a2f3c5e714e514be16d852e8c03002430041b9835e06e21e2c005078912e616e84b891c30c1456b8306919b161c37183c2823729cc015802702351c661848aa906051c5e4898b15123501fe53b8719160a1c5a03ac07500fe0eb23e3c7c7001227644a78a5e822b045408c450792ce141a055c2ed01551c5638a8a768e271c4c53b48c98e3229da3e8c0070fa10b861708a7a918f00043f048c585e62782413c005104d124e17b84928f071e0c53c455f85da157a461c8c714f523064618a7a89f7251427d422b800208aa45ec8c514f5142e001850a91730b740a142df85be29ea171c2e314f50b961728a7a916f0ba453d436785e20d9a173c2e714f5191e177864691330b6c03c486385b200c212bc00504ad110617984408c0b0b74302421f800e087a3c3c2f714b11e163c28a788e231c4453b4113822629ca088c11114e5078e0f18a7883cb079453c41e183c229e22e8c5d114e51df616d85188bab175453945cb8b9629ca2e9c5d314e51ba63c38a788abb173c53944998efa29e224ac009093111b63a1855c86c70b7437486290c0902d624a80b5188e040461e8c3f189217845398c29185a305c1b18bfd019a2ffa17ccbfd0b0a2ffa05ac86308da30a461382f908da309c43180b506c63064600843f0fba0d5c21d8397103210e45c78a9d17210be66098c1705f20d8a05acbfd016a2ffa44ac20303d11dfe53c877f164a1e0a135c9270ae610ca064c26b04de0aba062c0c9018a0aba449c78f0a5a16c2448c911167e245a447ca73041e015408846bb998a1aec663488786ea0aba442c0090931045e08b8a72899b0b6441684f109990f2635983c890df12dc3ae86b705a9206640c8ba288db11b461845bf8b7e3c42432c5bf1e1d))) (q (q (ReplayFast.packedGroup 6 0x1cda005c4b312ae002c659819a801710e40054b2f9d120ddc74544b398c2318c0a7435786ae137c25943cf879e2cbc53d4bcd9cbe24dc72e4bcb9e5a121a5e4c57b0a7a1df25e3ca790162081c59c4bc588420fe22bfc57f09da13525e1c6bb193d27ee50289fb1319013e027803510c528860c98a2095cb29e40588ae497832d9453782b68ff7090418787188fc71f8c3fd88c697172e2c4ca415586720cc2084c15502120ad25dfc0c1017e244a5deca73177715ec2bf82b49773015c5dbc03b10c52ed6496833912312ece2ed84d9154a2ec658085ae958714dc5614baf8bba177c5444bad94f61fdc5d5c52d0e5d2ea61a6852d0b992e9e5cf8b0114b92e9653982d509d21dd22e8ca730bb214dc2e84b2986a20ba42628b2914c12e8e429885509be10140b948e38a7a238a5d0c79d09ba154252eca770e8629725cfca770e8618643d04b9d901626625cdc7990f46154a5ccc84f049a21325cbc4df10c52e563d28532842b1c4410a8714957f29dc3ce8abe972729cc2748596972300fc4314aa794ee1aa45534141829605042d5459794e6150c2cb4b8f8d6618943534b8d83ce1a9a5c5c24b13192e26235845908ad2e1e53c81ef0a652e1620183ee9707081c5394b8180ce0ada58dc4c516352bbe7018e191c562bba3f9c4c505aa1fcc42a4b7f92b6282a5beca3b11a92be657c885496f72754435447588ea115a5bcc3fb150d2dde53c820103b92dd635982d496e70b7415a4b719d7a27845768b6f9d9a3b3c2e08ead1d6d2db675b8ec88307060c0bd440d881a2da2246c46309192dae53b87450a560e5a5b4c46509252c6670986839c4e38f21cbca770e262c6438a4323898a1ef43414101864604041cb4b679b86375a218c6130f3a10c25b2ca7b01020c4c2e6419b998a066c6634b639c660c7c71a4b61856e2554020817a96bf13ac16a43cd879a0ec25aecea11d6d2d6e5398b59812e04425abc497095104e61c9862f02712d5666286c9198d2d4e6798cfa8d5b188c35682190e792d46311873b04321ab25a7c11900e612d25a5c1610e791bb671986ed1c6905860b38161117905ae0d1816b117911b6311846c968b1fa44634b4383fa082c1e64b3f835606b41574b3d83fa14ca59bc86b166e21b259cca7903de14ca598ccc50d82331a597cd810476360a1e7cd810fee360a1e6c3cf079904e609c86ac965b13ac31789d30d6e1a9a594c2e906aa13842748a7295df271c47989cd1caa27442578aee9647026417f4b038e822c0a58dc2d50f861fc457ccaf910a52c562798a7291ab1d0c46a4b138c0a0ad2588c2170f412c16539820702212c0e3a38a8895ff38ac7204afb94f2081c0ee4575840615d2579c09b150d1ff626282d50ffa21c2578c61105692bbe4ec8e9515da3a9475d8ecc95db250449c82f51292125c31084a895cb2b9453c43cd879a2a1a572c1ef0d9906e60d78aab161606e256cc74505a9157e3a2855e95af080c53946498c92193415a4ad399f6343a567c84f16662142566c4f30ced2b0e3a28738958314ac4654abf8c261c4255dc7450a761ce255cca73129a29cc2a184f30b952ade290877c9567095c15b44cf899e0d02555c623154f1d0c39d41f5843a07d439d463b94f612fc25e852b0c752a9626c85db0b652a7620186ce953329ec3fa8a290e5d2a5e26e89c310992a5649984dd152714b43ce85ac952310ac1f641b98c4606e2547c62f0a86290439947938f2629c2546ca73019628ae101811088cf28ac2338a7a8f3f29ec295879e95171c440b587a08cfb176429385b0817b1e3433e40b9817202f41574a8593aa0fc2541c9d50856219a540c2b514d20d0253fc1b3036223fa53ec73b0e72188c29b84c491ab189c39d42498492235417f4a758f1a29c6325878882f705d455e817a94df29ec11b830f116d1d3e4ea842110cd1d2e262874f0e9529b629b85d90bad29ae269834094d3195432982b48ff3026404b85ca8fcf1f9c3fc88c694cf0d54059833082a7219c435822902a52996328864f0569135626a834094c729ec2928a290f3f29ec3fa879e8c07189c3014a6185aa13143ff887094bf1ef42628a5d8c321c4a52dc95d12be0ad252cc7eb118d295e53d852b0e2a068c45e4a5188020fba523c5370e8a291639e8b210e7128c63f4851e8fdf25743f7448588f21214503499f933e268416a4a278fd6147a3f7c7ef0a3d221e1b98886944729ec4f1895501021732117c22f045528860a68178942f06cc0d882ae93ef08c411549e38326065c27f415b82b622e24aac193032e0ada491c0cb06aa0cc2490c46108ad247e20086b4807b00f443149018af21df247fc27304ea0aba47ec96112c60ad23a5c5530e96131247dc9611006231a479ce411c8619047138e091c251e7e53d89250e5d13f653c864b0f1a1e1217bc92905ee1e7c27e48ed9d3a3ae2474ce9d1d6512b67478e630959239e71c8e4c9163383c711483b9bd237fa1cfc39f1ba520866df8dd2902f36fc6ec4813902e204a40dcd211a6d20666908d3c8947128c685481599ee342a408ccf71a21122e2458ce0806300c465e480f994632f2403c031196d1f766518cb68f5f19fc76389231d6119fe32e89231d69197633f865d12423a4233fc8111d3d197632e84ad123e399232ec65d1202393a32ec65d11fe38ea32ec4ab11fa) (ReplayFast.packedGroup 6 0x1ba615d8c768c9b29e43db86e88aff19342bf475f81da1d7a599c0af177120a64148b32974f2e9c53b4b958f1e2e5247dc78f0f4a14ca124c483049122be45788fa95431b8c29289009463286c4ad8a08913b22745184a2792ba289a01ec26500790db61b6824513ed29461318a5086ff0154550422f84c20dfc11749619166258262ac3e318a9330e1b982a704621f2a634cc6914f123064608a7a857b06b406782bd0e4510361a1840c8fdf22743f7480f92a6203a660c20d0f66078265fc5230a8214ba045ca730116045a456c6db115932f610682030e6932e651c8a10996f29cc08c8ab5022532d650f8a0c87030dfc1c082ae99631b945044caf8f6232b653487889873295461c4cab943e1b9c2644ca58a5a3292654c4d910a5329e3ab822a994b1fd451488ca9947183438847938ae61ec43788792994320dc4928918993b226c51c8b7e8aef246436a85770a65326e25d8c9988020fba64bce55095d325627986a480b301644314c938f62054a648c0d1055d323e50f8a0a879b124c1e64c8d841a14ca645c6090e862322625c6dd18950de61bc837b055d2c9e53b8b270e2122b629288ac9133033c44c4c898186031c1574a9f94e6045c54f8118939b27344e84aa1815e2eda245c25909161a2c0cd8cb28c7b29cc08b8aa10c79321e71e8c858fee394431b4c83825a17845394af58b622bd42d94b758d6e2dd2640cc3f187a04b45f18a728baf1dbc2eb4add9bc621f46f248e79bc62b746f244ad91ce12b263fcc250d5f20c43574b0f928e13cc43545cb94e6251c2e54785928e249c48e449994f212645878784963b1ce458e873688cf119c53b4c7d8aee2ffc0808c29184e2f8c0588c13093531ee5398203022d31e62b685210db622b2593cb270e1d31de1548a7b114609aa63acd0710b6343c6924c73819e23fa638c94714e5308e2bb8c2282fb01040cb817c9757287c5d54b25975629ea355c62513a61a9c59286aa98df29dc3a1839698db150437a8508915b22b42a0877c96f30ffc5bc481f9a56207c6838d0e98d70aa423c872c98d3079455881dc8c0f181c5394c6784860a9c4fb4c65818e218a5e8c89f17a1318e157876110c50d06278864d09a20d02630c2e9128e009262fc92b09ba16ba62ec927122519960618c5687b33b0c76283d90cc9316e68d875b1a3931660f78174834b06840d28a8698af024c44c40ad815a02bc1574c5587c20adc4d88c2c98a711f475247878f2226fc3c34c51925a16b2568cad105c9313e2c485870569313653d823715452abe0888aaf0225312e51e8a129893203438c4ad5860a2b541814c47847e0ada551ca7b116e2a8c1714c45846e0ada123c80d048e2c7e4cb8b1f1321310e04b83048a3329ec0b0851898831e3c29685ac986710246194c3b85d20bfa61cc6e5143e284a61bc6f11476284a61ac00306360ada619c04702e530c650f8710985f026404b87d4985b000c16a48c79012231a615ca1d1425296649f867692c3258452c4c258ae6308e495891294b320bc52c442f93a610ba610c2b5098e202460fc82f118d13f627e8a78983b083439d44fd8f6213f21d0c14f02ed00de1d080370221306e60a802500e60ada60cc81d1bd9305e51d8a06982b29cc08f808d022d304653c80bf170d303e15280bf06a205520cfccc5198e067c0d382b6981b025c17f476f8bb21dba265c2390995018e0b9806302e9302e539855d160e174a604c82b12562452603c4f30ab930160918125150d08be1538245045d300e04182b694eb1edc53a459f9476167a16fca7b05be2b7c1704c0185de0b525fdc55f05a924d647e8a58925f24bc49a8a8897f329ec50f8bac97ef29e42b98a550efd2dc627b8b708dd315943744aef89ee2f345978df31c0a37b45774aed89ee2bb233fcbcd165e0d5c1e784b30cfd27365e689cc895b2cbc5e684ac926313dc498465d89662cbc5e68357079e197475c4637979a18da4a9c4b312a5204e1e78812893f0f3c24f44a5879e12924bfc3cf12fd10e6259843886b712cc1ad403186ae12cc01840b5896602d2255c357079e12cc2558e22887712cc1e7835708750e7e1ab84b3079e0e7a251c4b306ae128a2f2c4b306ae179224ec35709660f3c24e8dfe900f0d5c2598806891712cc1ab848a84b312cc1ab8258893712cc1ab849a820312cc1ab810092d3002c4b44959801625624a0c4f7128116fe27b85be92a313dc4a845cf89ee173a49cc4f71271275e59789d693a32cbc4e844af979a12ba258cbcd1cb612c23fbcb2f1d2511f65978e9486b315ac2b782b484771fdc11d8a7a842711f420f8359042612522bdc57b116a24425fac173005205e23baca7b056a2fac3f4872e8ebf29cc07784e70ee91d6e3af875b05a92fce53b86d70e8a0c9a5f8c2d5133e1ffc4c94bef94e60d7408b83a10126015c1574bed83de05ca5a2c9d507d92cce4028b449183230459988bc97d7229445382b497d328ec5bfca1b16fd173653d82a509fe17325d5c92717552f9e27989d310cd2f9651d862f0e752f8e61f85e118792f8653d8e0b0c822c625efc99f12b619825eeca7917b708040f24bd988122f5e1f78aeb07e12f5641a8bd3927e24725e8c92512250a6e14d8dd71b76370a5e5c2f5129218845e547358e6a2c9c3994bcf905220b415a46df8dbe29da4abc7450a6e)) (q (ReplayFast.packedGroup 6 0x16b409e85569bd31c442ab871482b705240ad4cdd94f6225c49388bc99b7336c36f8cdc9bcf10241f74de586ee1b3a6f0c1330225377e01582b69bb31ffc6e04dd598a63aea419c833106a0ad26dec0fb01de267c4d884011b791e6e3cd8c5e871f08e41c74dd39036204a6e6c2391b9901e604a82ab00f110360f8840c9ba329e41018c8903b9373623083b09b970d3433243418ae220d41a04dc9916212b26e3c9d30ffe20d46e0c4f110d936fe3ff886c955b0c1c5568308963f08a412a8b1e9b7b118411c8371076136e6066819f1902122a6dbca790406032c0ee4bff840607bc05881e892ab25540a6817697fb29e40658b76893703345398c2717c6096217cc49b019b2ff45ff82f9019a29ca6a1ccfd1a1e350a6dac22704a22c7a6d9c94710e536c63fb8dda983f22a460f4daf855e025417f449b893604045f18c289b5b134c418892b10a536ae1b88a9c9b5329ec492867a8aff20c42bf4d618fc20d446b04da788120fc23b1c7a50ec625c259dc99316762652547c7bf151d0a8e11d8239175504c609882a306cd36460468d909b4b00ec0b94d73863623bc6b94da38092011c429452f813214ba6d0c4f11b3135fe53982031afd367e15b82370a1d36762408c0c9b3315c45354c45988a13fc6cc82b69b370c4c04688e08eff29e43c7877e9b330f4412b4d9794f21b943bf4d958b0a24ac611891d019631c2441cdf10fae378c6f288891b86220c62d8d93887e349469d4d91863e23826c7c2a7055d363635885b09b170bfc56f8300942328445034d8997c232126c2c9271b092eae5d58a7a99af217466b4d8782920ea26c2c52d1195360e36086a69af729ec2968d7a9b03057c0a1443f93ae10fa409c9d7102512464eb849092fb275c4be439593ae0e5221dc9d708750e7e4eb839e893b275c24e4d7f94e60d54152809711c2009427f4d7d88c20dac1d84d7b94f6287c3974d79854a0bfc181835301e928465958a108f0b159c3c24d7794f60adc27f823505cd35d62b3892b123935ce60082b696f710845bd423d847a08aa6b8c30506060ba440688709adf3ab431b8ebb16e227847508aed1d321bdc766467394ee14b43394ab9819615a455c41a7928e054a020c041034e31626b6c45f092535ae3df862f0a6e1cd26b4ca731acf025c63d4d658c520d826b1c36907e7100c1f94039861200e417f4d61866a0a941984d5f8a2a0b746334d5d89c213ac5304d5b922a35665a389188c67251c3194d57926613742d64d55943e226c5054d5384da3546215865e855b0a9415684328a0b227c2824b0594e6016c5824d4f94aa22ac5034d4d808e2fb26a5c5650f1e1e225a9cd29103e216c5a94d498a66196c60e44db898a1f0c26d8ace9a8f13b42b7475b8eb629da5a8c40907dd2ac653c8bdd15622dda356c6ad16162d426a2c4f30f6e1d72444cde3111237926a1cd2719e2205255ccab90f7e29ca5a4c83509e2219a58bc98d1692263a27ec92510561b5205ec6d714f21ec427e8b17017934f675683ba9a6f275c75688111a4a34ec21f8dc31bae37b47018e131c4e38f464286371d76278440a881b1026208441d88b1095a3a8c75b8d369a731efc317873e9a6f3b3c49c85bf05ea2d5c3108865126223a67648ecb0dee3a644744d359d863b144d98b129a5f2eec15a8831123134b61d4814e9a5729dc29286eb0e21348e4928d0c94eb29543728a749a4302c4539406580ca0ec268fc7a5041a079268cc7a50e21345e20486ce9a23295461b4d0d927e190a685c6e70dd60ad23a8cde30ea23792359c6130e861acc3234d098c5a1812681cad703b933e65658a0699ef119c2308a0e99a7025c1aa82fe8be317cc26c85aa8bd717ac2f8863e93af35243d28d46816b275c05a8ac7197502d605a8cd2958f33146638ac7196533d66fd8df9055a228c53d4b139d863154762456f8ade29aa47ec8fd162533be53b86e5143e14b40a7878f0e2133ae2b683c299c31ec43df8ce114f105660ac81bf0569339e2338443141d15f64ea84211329133e41884ce833315e42be82b4832b06640ca8a8699c7148c3be4ce1819629ca651ca7306aa0092339ca77143e1e743738ca28ce319c4339871086f30e741bc88b899bf327c4078ccf19a2066c65987dc99b329e405f81ef0cb729e432d853298bb0bec62e45758aea29e266bc21505a9335652184731319333607a8306999728ec36e88d515b21cea664c4f3156932963a287431651212e71e8e3f1096387c4584acb855a227c53d4a978fd62a5a55ac7bf0725165e539894d0b2d25c653c866b156a07924b6c97112da346c68e8d131596341a650cc2303b9324615682a51121297e492889f123905a62d781690b5927465398c2705f2040241eca7307960d54039883c80530eb40bc817300520f42258ca5f14ed11f6258847c893f12c44e8443f887e127a21cc43919a5275e05a8cd488fb11f44eb463788fa3a9a253c6371c72394a252c4a5079e129c6e64bbd894a37223fbc4a51b8d18de31b87f6895f395c25747e1819e3242361c64114f61bb436386c30fc115a6066856914e51616066858514e51e963d28a768b0703342c18a728183313c53c80c10a66081c5de4c8b91fe328249ac0e71269319e06482af110e319a0dcc6df0371295e52b8a769873227c61c4c77926632925dccc8b14ed) (ReplayFast.packedGroup 6 0x2bf4129824d11953be63d2866a9def0d546214bf1820603bc07d8bf0963319fc7018b1919093bd61f083b09de718dc75d4ef183d607a2769c7a5164d2ba61d68ae9074d1ebe6098c9f1da61a2c00287ae9ddf26cc00a8c549ddb20145f34eeb89d2302a774cebb095e314a773c9a7175d3b9653b86db0ada335c09ec13d0b593b8e4068d8a813f053404f4ee193a20be45728c129dbf29e43b0843c983330647014edd94f202fc21e4edb9bae3b1a734ce6914e50c764a38bbb14bd0c667198e3506320c745434ed9854a03d44704e919b9e20747484255854a03d4184424b84aa092a1e9c2ef056d0ed61db83b507a600e276bcd3f0921333e6678ce49da7304c64f868b019a2cc43ed4daf879636ba768c4ff0611178e2f18cc69d6b149475a4ec79bda380a760c04718b13a165398b61096a3a1275fc925189e10ca024c049008e213275cce131c4d3ad636d8bc887871b6c1e142998532095a3e1c9330f853ace69d843f1b853ac670a8ec498af031462b4eaf8d1633f2755c80d13193aa634588149d4f13fc3c54ea586aa33245394d739c6638d45b18d729d3f189c4d986609d3b21943104d7391ea35ca74dc8151ba53a5e6f68e031c25395650d8e549d2b3314663819f05da2c22749ce1f1a262d4c69f84910fee343c69289ab1bb634ec6f8843f1c0a370c4db8e919bae13da747ce27190d1e2e1848305047e1e2a746cd3b087d300e3458cfd1a1d00e618480391805090e12182fe9d1704dc543488f812e223a744c24304553a1e23580a1061138561f083e3056d1f0e26287c296e31364427484b9c2a389c4258b711c793a160468a9e807b0154057803c9bfb1c5438987a51bf93a0e0d8815a8eb31d642724c3b8c4e26cc4c74445888a0b0c02f83a8955f203461d47cb8f960aba271c097155d133e27184ce8fa31f445444b4b8e8a2d2a740c821107519ee11982270cf539fe36c86db056939f646f88c09cf72abc53947ed94ee28a43f64e6d9a361d2468e4801900239b273cca770f3a2afc73bca5705a939d610180cb03b939ce15d833b14cd174672b85d09ce311241d44e6f8c521812437c3c905aa139c437449d87620eb4233849c9cdb26c44c74e6b94f2032c57d48c58d1a2312734cc0501ed2e9630d8b268aeb15cc2b3857514e52c865908ba4986b32cc61a4e67928e24622e8cba50ba104f609e85b09ccb1b7453b4e6383120442730ca770a5a0c5a188ca2906212fee25e8bfa9cbf1e943aa4e5d924e16b261ac80718692f2e2e78bca953314b454c4b578b7e21945ab4e5b96c60adc72cce33063638d261ac68b178603325d2c0ef01f6267a2e8c5d117491bb67198e3516c630d43764e5781da03c44cf48e38a46238a72ac7f50e5d394e3d281e49ca31b04355424b84962bf2584c6c10d920b522eac76f0ebe139c58485d4933f267c4cb86610ffe189c16a4e4f8ede16c2567c6270cc11f0e56784d90f852d661aa8b58971b287c53b470f83fe1c3c10cc219171939363d2849c9c97093c0b582d49c8f023c1804e4595ea16cc26f81729c7718b43548561056a1dbc2778c0a9c43388416a4e398dce1bac3ba41fb83f629e2025ce3914f100d601a804a9c7307ac0fc81e4858b251c1624e3782922fb2451c8a30ad224644a382c1191229ca718ce33063238d2717c4d91c5304ac2d54e25935226bc5444dfd829e05e26dcc57109a616b26b7c4c51ab92bf64368afd10e1146629689330ada1b6c45085190b5a2aac12784d905a907ee0f581fb03c934de36d88e29a0b1b040ba4cf58d9205d2676c9b105a9336e53c81eb03f614ca5e6c897127e246259eca7903d62cf25b8c6411c1122063a287431606220416a47258e561c944c64b5785ea18845ab47cb85861f2a337c79d152619bc38848e99d5a3adc474494992921882597c1490fc12bb6493889715d9116622c845d150d2bbe2338a2907512bb62b389431231275e36588c48f5f336c6dc467f9bfa35ba245cdfd19ea34da066ccdb019a122a280cdfd16e113de67a8dfd15dd12ce6fe8aec879f336c0668cf513ae19fa1abccf519b603344eb84f709662cbc5e683cf06ae1ebc280465d99ea336c06689d70cb920ee67a883a936f33d44db463999ea18e2018c0cd006112ae67a80cd19b6275c255439f819a336c1cf44a3819a336c25145e5819a336c2f24807819a201a12cc0cd04b1040606681008d17336c345496999b625a2005ccdb001633b468242f59bfa0bd2310cdfd0c41380e67a8e0299d3336c6744ce599b63392702ccf51c09388e49984df0b592a664998a989c431ffc5308afd10d93876316898c95e72534461c4ef10cd1d561938af28283050425e82d5049a230a272c75509ca154a025c04b10c5386e2b2876f0b6d38461278de89c1f093c2ab4b3b8c4a087459d4e0d8bea16aa56cc74315b1003601f800c9a5b052445c47838ad2032c3c14af38e2a01fc2338d2c893b053c388409f875a2bcc1d4809f075910ee66d8cf5019a10ec41d88e709392f2e6fe89511795381e1548cf89033206421f4e01808e37fa658ca1d196137fe0a4841102e5069e39881a6996b227c65a48e791ce373a6fecf1314863c524acccdb19d225626fdcd15103d37e653b887510f613146fbc5271beb37a45884deb94d21edc3c44b118b622bdc2da4705843a2c422abc7051126)))) (q (q (ReplayFast.packedGroup 6 0x3cf441b83eb07d229dc63b8e6714e609f456d8925106e29dc55e884b14f2275414f8a7710960fac53c826504c20e74154847312410a7e14f8a77157a14b463b884b062231c41548473189224d214fcd0d055211cc38c83c084fb289c01f891312320a7c13e862f07861e643d1861d12b627d44ca4f3d86e22e1277cca7905b236e41ce8ef88e1f29cc58784f30e1e1312297c52f05693cee53b852d145231c425e8c79056a1b6452e43c394ee14b44928db90b5a2c4426c819114ee28a43178b270c32184416a82b50ffe0f0c36d8b170e561d52621c479188500fe53b852d145220dc2b8856d14b60c44130803e98e329dc51488df127e200c43884c5096218643b18b268b27161463843118a5a28a449287f50ae215b415a86110db20c4438985930f7a214a733c5671ccd3ce604c859c9e6f16146448c7198e2246203fc6d715b201fa799c80b127e14fc7994cf594d233d415a4f358c4a2c5a799cb49056933d627887b10725182e305860493af1b5c66b8b27064e2c841d08881160625ac4eb403f94f210242c285670ae215b453982b51642184436c862d164e1c4c3d28ad90cd614cc36684eb073a0834353803f19e93cc629685850ae215b433587a50dba0c5c15a87ee9e5f18bc5c54e79892e12a25f8c62f1cf12c865908bf098fb29e417c8c7d1672304a795c2b50f4a1b641884bf794f21b943c78bf69e5318944c74f278c321d643d04b0b8e7a2c2c5554f2598ea3a32774c6bd0d7e2a22175c93309a63102016c02d05d519363c7864c9d1707bc7454e0382021f7262dcddb17f737c46724b938a5a29cc2a1876f17f629cc4a68b9309d208347018c0a97b72f6c53c44b3896638f47748ecc91df1b5c6a548899d8e23bc444882118b6374a2cbca7309e61efc2cb4f2394ee33c442d8e9a9e433a8c75b8ecf127216fc25084871d3a24c42e08ec89e3f36ec7074f1d855203d41824e2d8a7e38b275ac95b1a213a0e6e98ea11042321441d81589cf329044058b169cab0c141838a43101a2c5a716c7ef189d38667168e409c2f313c0924e0f902e20747634e058b0e04921b5c7e91631048e08f812302420daa2f1c5e3198925f66628b09198d1c0653d87011c1d0de6009801106f112964be84a4872b0e54252497f92fa25fa6a0c39512fd128617a84a0892f0bd424b49b79c0a26da674ce051c3133967028e16887310e467440b5816a33a2248cd41092133466688ce49c7738ec5394d61849e39e20a0c14114f5155e0588f1c863b20ac18e44518e02155a12dc25b1ac1111622884449c732cac71c42c592560b126fec3971bf936564158d949ae32b546b848f591ea29ea40dc81b14f5368672a8a7a8aeb16142ba4bff835e2ffa6ccc8311b41351e32a8d4694eb160453a4d3786ee0fd249ac0e1126930164508eb497c30dec7414a998a4234da425ca9914f51d8e36f87628ddf20c46cc40bd817a29e21b6c2a706d905664258be0824f049c0ac44598e621312092c92517a5027e0918125180a027c22c83db0755166e37785410f62166a78ec1ef11293c6e04f81149c4b38947624311862229da758ceb11d853c664d48ec49a6334c4746468394821ec43414f178f623c5636b87889033349440c46fd9d863b144d78ec50c7e17ac4d486fc8bab29cc07785d49e2706bc10187ba8e6f18b436c87369e2314ec46c4f0f90f613ac4394f0d8436263a73bc68b1021396e53c8203035e077272ccd0b1aa937b66f68a789c0715a40ee4e0198a63a8475d8eb71d9a37be7648b57927224c45ab4621927218826f6c1af1b6d36a652085430f7e1a0e317873487331a0c257439187220e6454dc179153605da66fccdf19c923be6f78e02876b0edc1da87190006335c3f888ef119534fe0a7871289331ec424c436b824a0daa287c1ef1c010dae1b584590a1d059e0b388ca9a7729dc1278e39042a39da4e8c9d105f22f1c60945e78132179a571c4c5161d2af654c8ae318ed219661f8133187918862df893105ea21942508621090d25660a1814907720eb240dc7f111de36a2409ce99193e0d6c05a895919d233fc4b683951a2634a469f8491094a2ef46ed89851be238144db8e171c56271c4e68c13020232cc3ee87af102a206c4098dc51bae37b47018e1311e6389c64b8c530a023a84642884b1c7a20ec5b18e591042067c6dd839f082230fc61e86d10266396a1d5c3b1157a0eaa006c0c7001906960d282b688bb29cc04b84e309ea117247ac52b11ea230258cc46708c21cba21fc9b50c72341c689885b1a523a647568e1f19f631d46a084910fee376c6f88e051c2e38ac4e389cd1d2634ec7618ec5087e26cc1f18dc30dda375c7208ded192e2c6222ec2ff1836203417784c510d90cf6207845d06793a2e10381e8867b0cf40fb8492813f048c092809f09692a8629e8aa0830700ec0c14135987a04d4745472188ce1184708471d95b21c8438e8b8a9e17058439b44e594ee13945cd87149e13291c46a82d48d5329dc50f86a9132a085c10e8794960f2c1c17e41d3903a3a4a0c1c1d303053c1e6a487a50e293c16253867e828b051409586a69e07269c16a47d39d863b1431f83e307c21f4a024c04902f53bfe53c8c6903c202ec1ce4e2f94c238bc4354efd94f21b344b881b51911138e2718a7284971ffc12589969df718c44ca424d8ffe) (q (ReplayFast.packedGroup 6 0x53c39083a88bab0aec2ea46878ad21e94588468394f20e7476e4135826a30fa33dc94d1599187e10a863a8c2b13c42b74611901a202c669460b898a38822eac3551885169e55d863a899f14ac73e427d966e249413e44bd81da1752188c27318ae23fa0efc4c503bd012620183ee807f0dc401f8049119e0c42257c9470f6611d652383c287d3160434343c3898a298427484e0862329e476e81b5036e23fc5c24049809200fc467882b124a29e45e381ef14e6251c0c68576834f38f42574167897a3c42085c0b11d1500fe1b88a770a5a28a401f80490846289c415892513aa042c18881670f1e1b5c6208bf3042a2c9c26c82d5034e1f0a0b3ca2714f2059c0da81b711fe2e12133ce6b0cd629cc3d2876f1621069e4b58b2082cf14b44928e6b14e630145c28273065e3be4795866a8217098c6f3403f8092108c49289d514ee28a4296803f0ae613f4135878f11263104711893b128a293430a84d90806275a01fc049084629dc2968a29124a20ac7338a73144e275453c803f06ee0e0c1c28b211dfa32243d28ef91dca059a01fc049124a20ac53b8c771cce29cc5138b85030a29e42968a291056108c49287f513aa0fa401f83c30f4a1d8c77e81751bfa0984085416795e22c9a085c7bd108d012649289d504ce01240858a771452059c66c81a706e22a720d3c82b1c5a11d40d38a27145224943fa8f33127e14944668677119613ac30841a787d629cc3db8b0f128e13cc43d873114c224740d3861904321d9c3b887a088eb289c415853f14c61e7c53482b51e66133c278839308f20aec6a2875d14e60834059835508b90fae158833914ce0fac23c82b106720d545338c4314fe11d20d3ca730f6e251c0d3447585ae115a0b3ca770092099c492882b144e059c29f8a551d7d0e4e2628dc705a9054e5de8dda82170124133892513aa2bac210882b14ee28a4085816707261b94425815306720aec1aa8a67188629fc16b847482a729cc2c087b7161e13cc4a3891d10ea21ec398815314a6293416a87671e4d0e4e4928267009220ac0b3810b14ee13f4174894714e60e4c1548c43062a31da1c9c84b14ed0bae210882b13aa13140ef84c5128e29cc174882b1886367440d880d05aa094e275886c82cf29e40f78bff0cb633642c9410b8842099c024816713aa24fc41587f5124a29dc514870f021618ea0dfc52d0f1e08520b3ca7903de196c66c85851a45042e41587f514aa22bc7028a691c2e1be44b1861f0c1501264ea8a7702ce01240df8a7700921b5c3d88a29124a2754210882b05d627543fa8a77145201243d886d70842042c2398167057620ac1c98c7711760c5452e8c4904a629dc36b8a290f1e2182129c4b110da13ac12982d48727212c53b42eb94e616042798947161e1cc4649891d098a1d9c5cf41bf8a7e0bac4ea839305761fd44928a290c5e14fc1aa8a2719ea06fc53142eb94e62a8417587ef05690e4e3178a410d06235c58b429183ee35b20efc42116f616f4275867b05a9042e4158925127e2344082c6230e862c2a024c16714ee28a413389250fea275453c8c1103de083476e86df0c5e042c0248a791dba06dc0da88ff1822083451487f50b4e237415d8104809329cc02481b7036a23fc607884a809320ac2798947161e1a9c6b78aab0d821af45198a3f009226fc2a94167919e059a0dfc525119a232c04c83151ca9059e1c9862f14ee099c49287f513aa29e40f7829110562fc451382a9037e27545f882a914f207bc3178a290fea02c44b88b870dbe08340b38adb0e2d059e0858166837f29cc3df8cc909e6251c6028d2f037e1a9c48c857712be291c2c28b21087a2c24024840503be059a148c84b14ed059e10686df0c5e28ec2ce8b7d089e2c5c04c8aaf1add042e295874502cd04160db80b1170a112c3ab803b10c6042c0828abd0609059e0b3873c83bf0aa456d8a7903de1b3c1c183850ec23b7c0ef844b0076218c027806305220a3c768471794f207bc59980b112e2077c0db81b507061f2a2d3ca7903de2ccc058897103be06dc0da83830f950e4e1c98a5504d50e4e210882b14ee099c49289d507260fa452d871714f207bc4158a77145224943fa8971016206dc0da8b870976083446e82a90b4d1c5e53987bf0e2e2c3c4a387bd1232161421e86df13ea29f252dc84b14ed24d60da84ba8b4f11cc36f81ef14ee28a43fa8abd0a5a1c64122839d1b4a053c3898b270f7a169c42948dd9056249449f81b911a318ec387c8df158118ee26287fd09d62cda1c9caeb17090bae3d8865509da0e4a13ec4eb0c75099e492827d0ae629dc62084d918ee0bac3c7852d14521c3c4ea86d719ae1c54119826704a618bc4c9898f14b61cac466425398ee2374129823310960ac43c78abd0ae627542108473105616f46b8890701323c5c466893514d1233e50d8eb48e1f09f44158a551849187661f86b11879184625e88cf11a23cd2297ca4319aa2034399829f81320c1a13ec9d514f209f44158a7718ee0a7c53b852d18ee28a453c892513aa108430e827304ea0cac197839d1e6219ac0ee87a5041a36e42d68b1109b206443878a7710960ac42968abd18ee28a453c8f3b164e23843088473189224d4297461d95d62e1214fc29f07d60fa41398275065e0e745138f310cd61e941e1429f86e22e1213ec92513aa) (ReplayFast.packedGroup 6 0x344c5398c291a52040476b87dd094a33444da8cfb18ea3a345de8ddb1be226dc4dd89cd0342026c1b88a7908061b3c1f7883713aa07bc0588971170e1b7c10680a5086a10dc1f3844f0b3a2f9404c87450f7a35c40508083062602ba0d0cc130f5e14b440a8dd31b8a375c7638ce91c56390464b8c531d7627845c686dd0e262c9c3a287a512e206dc64d8dbb104220ec0ac8c851d422dbc75b89390b7e125c2548e9d12623b24474863f162612b45aa8c81095505ae41b892514ee05ac50f84791cce15d45398919012e0ba417f81a1060905ae704881d1b9e20dc7568e491c3e34cc4928c9f06b632cc65d80b5001633c467f896d14ee3a64683885b0c5e344c6948ed7094a26d431c812714e630a408087dd19a233ec63a8e8d177a376c6f88ce51c56271c4e68b8d14761b740d486dd147618bc53c81ef016225c46a48b87089e05ac3de8cbd1aba02641748d7103420bfa0d4cc130f5e14b440a824f1ba61f6c6e28dd71d8e23cc64b8c531d7627840d4816b1e1506a67568e1f196625f41cf883b02b222c46428ea116de3adc49c85bf092e12a474e89311d9223a45898b63095906864068114824f251c2798be70f7e2ad448c83c3100a049c5234125905611cc01f8371080629dc50f841f0da2048c00f8a79124a14b47338a73035211846be83a9076e1b740a78719164e1e5418682d109fe1e943a48b69079a06845a181248353249409184211056399c539803f06e2100c53b852d08e6287c4ea88c10dba068c1748aa91236077c5248a4f11ea23c42728d70824b04bc10f4123803e29e4492803f06e2100c53b89d507de09cc13a832f0d060e7433581dd143e1e94106852d1b7204946f68c6b0aea048c5394125924a29dc2968db90c5e28ec5938735029e0ea42308b19049e14640b087e905aa0ad40d4813880e700fc0398371080629dc53c827304ea0cbc1ce866b0f4a14b436e849d0775048e5d98d3a80e70dc45c2401f803e29dc4158a55147230e470281250b12131a00fca77143e007c53b86e5009306fc53b401f94ee287c53b86e5007e007c1b8804900e60aec492840314aa111c21983a90b12161c0a784c70e2e12e444e8ebe81671b2435340af98aa0f92039c1231b5611e41b8840314ee2754057882b03760d542ea8611067a02cc1f588f5098a01ca091c925105629542b98912822b20ac40d88f505aa027e2628252803f012401f8371080629dc4ea8421082a107c057809f05760aa427e82e9128e0b04161801f124a048c2ba852d1882224c12784d90fb1007e00f83ee813f275421080af124a04541aa8d9d013e175208ac4fd05d2310c04f8d9c803f007c0108114858306c46c040af94e61edc18f409f876e35f447a82ea809329dc50f8a770dae1ec45be809f007e0dc42018049015e11841d583a9029e275453b84450a4a0b02222ca7709fa1b5c38987110e8e1d043c886b91352295461b851b12ca3afa212cb85036e24d21dac49f1c4e276425940af86e2100c53b89d5013e1ec431789250dae2d2c0578525058102be3178a770dae1ec4492824f0e5e0b543f4813907de194c41b8c4f0daa244c275893b128a29343b386a70eaa1b1c581409f807e27541b88403076a0aec01f83710806275404f8355016602bc2308155075209cc13a8149055e0b6c16040af807e0dc453b862f0dae1ec449289d5169602bc29289d5058102be31787b10806093c39782d50fd204e453483ef05b623fc0a484eb075202bc1d643b594ee1b5c22e83918a5a1e3c3aa42c18c5e1ec452a8717186e1a9427884c6815f1a9c3648390813f1ec4201837113aa1b3c18f404994ee287c415841f082a00fc1b8840314ee1b5c3d8892513aa012427e82e9128e29cc04f82a9076a048c05782c101da040c3a186230e7a026408c84f50eba07fc03f87650ece244a160ca770a5a027c15489250e5e1fa40248a77049e0b0452a8ebe876b29dc36b852d0f1e15cc59387010ea90b0636b87b10ca618a42128b4b16bd02be160840306e202bc056844512b1027e02484fd128e29cc1748473007e0dc4201892514ee1b5c296878f076a1272024c473007e0dc42018a770dae249415d84590576107c20a803f06e2100c53b86d70f62275419e856b15561d0c311873d0132027c415894709e61d3c024832b0491027e53980b3013e0d5408c84f503fe14b4389456b807e0aec210882b08e60dc453b86d70f6224944ea831f0ad627543d88421063e0aec415892514ee0cac2968473007e100c1b8842114ee1b5c4ea81a31afa1e3c1da456b81660d540aa852d0635116635e852d0f1e29cc24e835507690c6e20181a38da2093c4608d910636068c42e87130f4a053c014431b898a0b5400184eb056e21b418d8c48863f20ac5398581128e2c3c2798458837711e453b878f0a5a1b9424e875512661af4388821514e6053c30885d50752118458c88c114ae1c043f4831f06b2315431581bb1325117653b87450e861ec43c7852d12662c9c0a783a908c22c6412787010fd20b542b58a69027101ce04b807315fa21b422e84f5014a3c6a38bc65514d2131c41444cf88060dc453c8b8504e609d41ce837114ee287c210870f0a5a27542cb89710f4a2c9c0a783a908c209f436e821484fb133c262827c8e1f20dc1f746bd94ee14b449986e50f1e15943888bb31126))) (q (q (ReplayFast.packedGroup 6 0x3fc470411594ee1b745f440c5880600a405c8a7915d60fbc53b86dd0a5a031400f86dd17d103161e083bd07760eb41d8849d029203143d28c73191900a67048421103a3b5405c8d331b9e2bac00f8f011c3e327c1ad8cb31976341c0148c1305f21f74668840302c202e457583ef14ee1b74425852d065a0cac19783bb022a04620b0ce490c6629cc61487af1a863a340b0884b14ed058653b8cf110b6204a08ac49d041a1e942994029880602e453c8aeb003e0fbc387811515d602e453c84210e1e07bc00f89d5182208347328a77143e00a44258a7680532494196832b0a5a00a45248a4f120e0584517848309ca2c3c4388a730492068c04c846c82c329dc55381df0e8a058439c4029924a29dc50f852d117a28343c2848314e60c6c6c887431a7e00a208ac925026a2e1c7328b8d14ee0834492842113aa18bc1e0859d077a2df451d8b4b013235bc50582e91312045418041a9962a172a09ac0b10b2504661e0859d077a2c8a062c2a505ae0c2438c85e7060502e653b801f0de2295465a8a3a815f024c47040a5926635ea050c26316a100fe29b873c807312842434037811a0462009c03f08060dc400f83ef106e02e4499801317c200dc1b8840307de20dc01c8be106e2100c53b83ef106e27541398a7f11fe287c53b878f0a5a1b9423c80950d7a1d545398749194a083c0628e63039500e652a8c24806f29e432b8c730ad2228c0928e6712323cdc53982e900da11e46064013807e0dc42018a770a5a007c21183ef106e10ac4ea80a50026202c01b8a41101629e41b88a770a5a24cc41b827304ea0e747358a1f14e62a641268af3172630ec05783ab06d60ad201bcd2315da24fc2c28a7310e22bec36687bd0dbe397a009c01f085620746e78c9f06b602d401f8371080633c467f819b0172304c17c880f199e33ec68a881f001625b453b8c75092212944da80a51a663a345de8ddb1be226dc53c885b1a0e14b4499842307de20dc76a84290832275474c80a11c92399c5398c29040e00dc00f80a514f2028405c803f08060dc421183ef106e24cc2158e6714e6081c6148e49103a373c64f835b016a33c467f819b18260be44078ccf19f6345440f800b12da29dc63a8491094a26d46998e8d177a376c6f889b71a0e14b476a89d50b0a030c611891905d2004c64488a3193600040368dbb1b86375c09a87a50ec628840f28039147627f435440399c3e3b1c6f88ce91c5623cc64b8e99138e27346dd8a7710b614b46788c9f0dda00e407d87450fb603342458e0908c20ea40a78794807328ec4fe8449089e0eac01c8563185904d653b852d126616c46dc85ad09b239fc53b87210752053c50f8b26806f336c57d84c30d9a2e5436f81b7193607c43aa849d1b761d0c3a287bd1b86375c01b806f00da04d41748e2e826b387c7638df119d238ac4798c97138e273464f8e87150e04d471880cd0916382407a844f0e3100de499852d14e6081c5ca8db90dbe0e7402a803705d2298427584e0806f044401b809918aa33ac3178662802729e40098149036a34b477e81810f4a388c0bb40a1803e10ac1b88403017229dc0528a790a5a24cc1f7883713aa09cc13a839d1cd6287c539824d065e159c13386270141029601f80b90376007c1b8840307de20dc0528a55184902964ea842b106e24cc1b8840314ee14b43c786d70eaa1d0c3a287bd035229cc1398ca511fe03140498a9f0ae6097c4498e2309b204cc64180a5104906ee1b8840314ee1b5c296878f0eaa24cc16e814907522bbc2308b19049e2c9c3f4835908a106a62a884d91c41068652a83e882d72df423a412784e61a0a05cc01f08060dc41f7818d031e05ac05c82bb09fa0ba44a384e31cf602643ea40b9803e100c1b883ef031a05ac0c7818b030a29dc372812717c2287c0d4847914ee09cc53f88ff0172025439181cb069a06820d4c4fd05d2251c2714127803e100c1b883ef031a063c0d48925106e0cac52a87d507d2049a0d4c4fd05d2251c73d80990fa906863a48dfc82d729e45e38c69167229cc0db81b50b0a251c645416784e60cbc1ce81e8824f026473d4125924e15d45e640a5829a0eb40338176810704046148073924e399a00fc03f00e6007c1b8840314ee14b41628a73171a115422386dd12e239341d44073803e249401f8371080627540398083127e20ac2018a77143e24942678919123602942968c790ae202bc15a87e9100627f460f40a586e229dc50f842113aa09f431d84610a561d141d4814f0dba1c4a041c3ef0d9e24fc0924073803e275404180a5007e007c03983710806020c53b8743143e040c0768925024e20ac733412794e614b436e8cd70e261e940a78e7112e1049641b880b06e219ec5398a410c5e263c4c681231876085c1d58467024a29e453b827304ea0e744b8852d1da504964fe891a82473c3c0b3863a815f29dc3a186d90c121c4a052ca790c4a29dc3a1852d171a28ec36e8f070d5227f46ca40a1820603b453c8a7704e609d4197839d03ba08346654083803e29e401f840306e2275409181251daa0fbc367816b010606bc6354083807e0dc420189d5003e048c0928ed514f20fbc367816b08c20ea40a4814d029e0eac320881d1b9e20dc7568e491c3e34cc4928c9f06b632cc65d80b5001633c467f896d14ee3a64683812710b6) (ReplayFast.packedGroup 6 0x7c215889f147629e453b86dd143e32d45058377170a20dc06c880b127e2a0c07f880b12ce259453c81ef178e030453988ad063d03fe4938cbf01fe14b4263890f065e041c2d682c51729036653c8a3b113e29dc36e8b7f143e282c1bb8b85106e3a6465a842b1daa3c0406c8a770dba227c0c282c081b303644878907065e0b1460885330f4a14b442e82151bf22c440958a6081b334cc53b885b1a0e327c1ad80b519e233fc6898d291dae066c165880f199e33ec63a8e8d177a002c4b784a50856373c6ed89851a1e36ec44189b7124a387c7568e4903a63b0c76289b1136606340c280d90232304c73387db06350c7e57984c6858b1b741068b7d05890c6e614825885d7374c42d8a7685af29dc251885b1ba504ae095886a859729e40808c7d040e309a162c2071ade291c53940d994f2100c5c380d918b10b0651d8a77143e282c20186b50a5a09ec149c17b0742346213ec7a50a5a1c42134c3750fc1074e6e78d071b76074a08cca7719e200a408c426786e22a7208ccdbb1d660462129c371193509363d281ef0a5a36e2015c73300561cea124c2691d11046640e8df11b9e375c7638ce91c56271c479849f1b763ab464b8e910cfe3b0c7628c8513620f840ac8e950232077a10fc0b1170d007e44f801e841f2cc45aa860a83eb29e40db80c303b9077e6e7881d1d01072e3ff8f08837f10f40da81b7017106ee0da81b7193504e651d862f0b3a2f9409c802b82ca00aa0d1c87f110105861318e728247083467081dc82331a2c0dd40b989762d42041ce8d005333ec63a401f805204640418a410c5e007c4ea80b90f621bc428b859b0fca32740b2840302c233bc09141618caa29a42638644824718bc52081390d5a00ac16a837710020eb205cc9d51cca2a3c5398a7714f2100c065862f1482045450f852d06ee1ad45068a9d014220dc4058f07131e1d0c3a281230f86252c49e829d05262c0a041c9db023200a400f8421017228f453c893f157239945c6882b14ee020c10685330f4a14b442e861e823300a400f8403148232fc08c88370d5e1ad46558a76823332fc4928a4101fe39946aa8a76822b1b746aa40ff898e15c45e640c58c463c1a05cca550de228f45c68a0c810704142d3405f86b21dfa014c01f00522954041402b932a2e2c0fa82d48053100c7328029003e275451d8a77143e14b45068a0b06ee1ad4367883714ee28ec31789071492293c1978f070e8a1d0c3ac8a6109d61382014c403003e2754014802b1d32017c64f835b196632ec60982f90fba33447568e1f017239246838c9f06b602d46808d1316a6002c4b68d331dae129476a8a3b1e0229dc6788a1f0dba32d42968cfb141629245278c7506ee247c74686cf106e09dc5de8dcf1bc618cc4da8ddb185237c43d789b7037637146eb84f71d863b144d489af13622604272887110da241435c84eb0f3237d205cc01f005200ac699805f182636ec64f835b196632ec17c87dd19a2341c05a8d011a262d4c76b87f71d323924005896d094a3b5451d8ead1e02387c53b8cf1143e216c36e8cfb141631d41bb8e8d0d9e370c6e78dd70fae207431989b51d263b1c4db843f18523b0c7628ce91c1226cc1f089b11c56190474a87db138a390421d84ab139a325c0ac8f0480bf007c02f8a5501071bc451d8b8d1419017e00f89d500be29e405f8e65080628ec31781ef1a923044106859d02ca29dc50f8b7d141a282c1bb86b50d9e20dc4838d6e80bf29e40f7801f147618bc4ea89250806017c6dd80470a1e05d453b8a1f0dba32d45058a4906ee1ad464d883705b602dc2638b871a9215c4278820d0e8e1d0448c81a30d4d017e00f89d5005200ac2018e990c5e3ab465989251c9229e40f78d331daa28ec7808c9f06b632ec68380b5001629dc6788a1f10b61b7465a8cff12de282c5248d4106ee1ad436788371b9e020c40e81350fba352466887470e821d0c3a28cfb1d2635bc7618ec513521ae2016c27306e60fba015ce6517d100a676a80b91a6610846e78aeb003e3c0470f8c9f06b632cc65d8d07016a002c40e8029018a10240508bd90e1e392404189250fba33446808d1312da2d4c76b84a5136a00b413d8279081229e40f78d4d026a3164031843d170e017c25d82ab00fa00bc0798633005629cc27f80fe805b18cc5398c290f5e29dc6788d43102a216c7468dd3177a37146ed8dd70fae26dc08a8a7314ee2af436e87f50a5a287c492827b04f200b43d28861164e0c9c6dc8e61096225ec4b98857141613643958ad919d60462016c40902e625c46ff83a309760aac01641159d32170427b8d3d07820ef41d882cb02c103162018e1f00521904210881d1b9e02e46998dbb193e0d6c05a800b196632ec062882b01061f746688d0112da35044da8d071a262d4c76b87f71bb637c44db89bb1c923b5400f8f01022a02e46998dbb193e0d6c05a800b196632ec210882b01061f746688d0112da35044928e49103a29e46e78aeb003e3c044ea8d07026a2e1c732820d037e007c7328be8837f3a642e08a7719e2216c67d8e931a7a0ef45f2859d07621ef404c82cb05ae35c208ac63318521ebc6a18e8d1b86375c7638ce91c56390464b847d037e007c08a41bf9d32314c53b8cf10a02216c40a8e828377341c79141a38d961ae20b0c2d70e3104663f382b481ff)) (q (ReplayFast.packedGroup 6 0x251c331484784c6369a41dc4030dfd18064a786008f6b1ed442a4495901a202c556446b8a2a12121a9c35309290e7e235839e904b05340c98a9a904320b4535460794e6159c4a1860689db0ad42768a80903f13d42798ad70221204e3d2878f0cd510e621c8cc5016a0d6c64f8ac5198d059e13a81668f4f2be45d145058f4e29e2222c0d30889126624c8a7881df03b4077424d924a093204fc0ed013d01fe03f8a7685430a8428247f994aa2f423a6c95d0e99051e00781468c2b195430a464d8c9a29e2148c347052102960528a7a826b02fc09a46219e421882371c7b311dd0de600783788caf194c37145b7810216da0fbc1f70cad1cf645a873c89fb083427e4359914a0d6237cc26f1665005600c8015033d169e45a8ab68aaf16c43d28e448637023c1854311911e29ca179ca79167e2dda0e3c40307e901a641b81c714aa01a44a387b705ca1be43298d4b14ed0b9652a8d471025021627f8aac80d3071c52a827504e6207c59f826d06560cb4197883714e6025c1018a8d18f6200c27a806913a602142a3880d100a0b9440f8a7304ea09cc59f855685cb24ac2b9891d14be22ac45a8a7b155a0c6c27f851505de0b7426283110bde0d3453b878f16210216034881f065629cc04b832f0406200c63d81c706520cb449f89451206242417288e503de23943d28a5501090b9648488f9128a01a443d887910ea21dc40f832f065629cc04b8c7b038e09d41398b3f065a0c441a688950f4a03742d885f714ee1b942dc8df4810b21ec43c887510ee025c53b86e5010a0d34293852d098a29ec17784ff060a310c1728a4308ce2832042ca77162237d42fb85b880d30cbc539881f04ea09cc59f88950f4a0cac04b8a8d09ea31ec0e38a5504da0cb441b81ef03e229dc372892b0ae602140f78573125629dc0f887a514aa0b7417986550a2a247449f894500d2203443689d285e715cc52a8f16810b0c441a68db9010a1e243dc89d310d62cdc4368903101a01a2042c573125629543298515123a24fc4a28069101a21b44e940698ae61b9403487a514aa169c5568a4308f211fc2378485010a283454384c7142a286417985211b19071e40f826d04ea09cc195832d065e20dc410883b09e6251c5f3880d100a209410687f9038e20923fccdaf05fe0b745dd87f890770cbc13a8273103e1e9c5394825967e0772410c93f0cf619dc53984f5012e28aa40fcbf714ed1f661d787d902f1206e2a986b909c116ee2dd8b10902714546ba45a785fe334c04c8a730f6e169a401ca73012e328a400ca3b0fbd1fbe09e8e1087ef10041fb45918b22167a3b2c9530eca32ec659842b1b4d017e53c86e500bd1fb67648f0117951fa611b83aa8fcf1b9450e8a0e8fb32fd45c047d794ee28745d347af8f5e29da3e6cb3f112911d61b4826d08e91f2e5d982d48f6b2bdc42847af8a4e21723d3c203167e07723cfca0f0f9a119c6cf479588123b023c8c2e906a222421c2c38509111e16200837107dd1df665382ae84d72954135477185d20d5448a476794ee29ec50f8a950a5a19cc2b8856d0ee91d9666786bb19bd1d8e4158ae28ebb0e0c1c284531dbd1d363f588c68e7b1bd45e4457f8afe1ce628382b48e5724ac5d947178dbe06bc2644303901a202c18147138dba28ec264470193a62c5a371c6f909711b66174893f06090f3674e862111da0f3449846d59c7e3212366c2f301e91b263728c2a8d7b30c453b44b1913e29ec11b84b0815b29cc05682af00aa03da2a6c13d0a99147e26382b50a2a147a135c89f04d51ab64558c208d1729ec44f8baa8d07100c6c34681969e29ca01bca73023e00da33fc7b509f518867568ea31d6e23a476786208cc720ac52f4657868e103a322c4031c6d117641584da86cb117444583648c3f1e940f785ac8c1729ec56882e28bcf33ec68a8b528037006c00a808d09fe0c122eaca770f3a2e922e2c52d124e16c2122c2a7048a1c622dbc313011a047c05545a789e6172a2cdc2451b39126653484988b27100c016458789ba270c340456b8dc61df2295c3fd07e1149643d8ca88a47058c52240ef81de136470d451b9c4a3b0a28cc94d0a72236228bc37706e2282a282c74d0e9514061b4842307e9077e6dd81de89fb02642e2811089ef1bc460b44f18de2281a267c17b00c6377a261c6df0dca10f2259ca391a9d12c6565830f154512be27f8aa289570c141748866894310a444383f4881f103c5b44497947614dc39f448b94f2080c59f81dc890f3564604448393ce27bc330447588062f1222ecb03111a0d9222cc93309ba16aa228c5231aad111e29485b680cb01941d44445898e342215cc7b31e29092615c8248887f18e44dd44378a462bd221ac61300fd0fae29687ec87d31b9452a850487cf1b941f2ca1f06790f5e4198784828f051c0a88378879b170476443b787ae11021d1ced512710e7e2388a8687233c64761436b86a20cc21acc96510510cf65068b4d1411022e539811f01150c9e6928490863f1d143d3431b94d21852165c7f718b50b1626c85db0b5d0b063d4873a83a70e4453b412b90561b5c257401f803e227c009401f94ee275400f86f11476036652a8cb4803f007c21180d8823329e40f78edd017e1b7c6a44017802e0462093c275024d046600a801916c1036606c889f002503fe6f889b681b3) (ReplayFast.packedGroup 6 0x13844e984eb14c10a8615082c10aa5190e4a386428afb15f45c58f0293a302d421c89531966274241cc839108621aa52bc32f06d524c612e893086db221c54e40d987d22d3406c427384e60db2529cb3f1b020aba2d9cbb10b6529165398355022d1d6e081875a91d738cc4758e348f2f29dc3ce87968a57105c295472f94f61cbc00940538242014c08e40598ec20abc064803b00b1245e28a859e8e5f08ec3974847808e1024423818502e920c64188d4692031efc52246fb916a1bec48085c7122d156e2ad8e668e670c1c38c809914861cca522c4f3128e29b250bccb30d7628ca4d5c5e71dad261667885e692fb15cc72e488f83fa3bc23eec415083e2a1a368c3690da115ee4a3857a804f24ac34a40238046009c0ba474b986a2052342ca43131919364598dea8c07202c4e98b488baf256c364441383e2104c6b642c3930a26ac4738dda8367301c53941b194ee06c4614810119be223c3d884530dbe1e3c41581b3142e089e495857314aa1a7c34a8cac8367100c1f741b188a61b7c0d884530dbe06dc0d98a7714f2193454e89470bad06c611381b1036a29dc53c864d153a29dc4a385d68573251c402883310cd089e53b86df0e961efc2298c9f06b6291c11386030aca1e3c52a82b8844f223c66f8ee1196632ec667897d0f6a1a1405c822684870abc16182428f6b274c66446038dbe1d2c30184531539180e4a385d789e615943df87b5100a1ffc534853d0c06175a3dac4f313a6151a3a5c1af17ee29da348c2f90fb90ea611d83a8844f20ac279810310ea1d8c6d986cf044e10143da42a190f221dc15086910e9521ee3a187bd10f5285e1398275142d28fe2b9877e91cb131443dcb710fe51a76292887b09b22392342c69d0d0a32cc6638a32911f29e4699888f1d19285e1ce8a171a610f4e43283d30fb5285e50b8028946732ec6674387870e3b0a518ca7b01ea2a8a21bc9270ada10da115c261045518160348a6689971ec4538436185ba0d8430282af029e132a11ac01d003208d2517c1af17b528ae36e8a76944f07e41028a8694430404506c6331851281e4ea8da6834320ac0d0488994e60d546b34817902e22224f3cd131a511ace31186b293c330d474d48dd9b9e207476d488991ba22224edc585112e348a365ca7b175a2a5400946c5998a331c36286cb1511275e1bb83ee810b0a94042473d8a421cf24e7c83704ba2f9a4e3c64114f514e63b789a2853309746d3423589fe08d414c4367948611e4507434986920d9a274c4e90a7126a6022819702e9268e3c78958932724ac686413b827621c24b9c42104da0fb22c4c78f0b1125ae16a8ad90a761cfa4b1ca770dca1e824afce33064238d2468c92b11a125761bb84b2865f0cbc3728a769123290c67347ef829a0e9a305ca7714f6227c50f87ee8b7729542b58c7e8b0729ec27f860a865f160c197837306ea1f843b08c8914e62954495869f14ee1e3c6f5856b8f1e295445a85210ad616ec4484511926614424acc527162125364ea83f4928729cc0288de0865f29dc2c18b85106e0cbc53980cb12561e3c52a869f0d2a29a478b432f8c660cbc5c2493588c213022acc46105521562498c40108560fe22acc47908ad0ece53d82a514dd043e263810e847b20ac2ac4193832605ea116c22d0479079e23084770472268c1d941a98132025c53987b70b0206a20e6c1cd03cd246e15a8bcf0c2924262308e1511e2152c47ac14d056d23c611b8ef491df29ec2308bc091cb2cd442741e783ce1e822aec7310aba052c16a48df8c9239ba0f9c207016207cc0f442df94f6119c11c82de91bb239c76348d9913e28c2468c6af1229130623984c0919f09945c841658e76059439948cd94e616044a3873088b32a543ce852d161a1162463c95b19611ade05486af09a912de27386b7096d22ee4d98f28915f032454848ad8a76237c46c48a581c6036c16f4323948e23541918e20825704ac3d988d491470e7422b489d9156043a447c1af005329dc6788028892707cc249436f82920dbc1d6488d94ee287c29687149117251c4158d74910729ec19c85cc89c7080c2714881841a1ec42994873880a27541fa4835836a34b23f4cabb09891dae1548a088dff1bfc3f4417d82fa0ada328c27506fd185e1af88848ba72cd44294501880614022c4ca770a4e2fca29cc87b09c1146615788871a59132e118876a84432b2c1528be914f5064636f8588821f28e465c8b2b140d00ce03e8033068a132a083c8ab020e24ac2b88d0c821b0ddc54e41079b32274c49f88351016043c433826d020e146432f410793a6043c455893f106a041c4958651149e29244878a7904420d54065880b10ce09b4439887510f6043451c82d5032214ec46c45199016219c3a78625085e0ddc54e41918322237c0b68a7b0b66055615281548443202c433826d10e621d443d887910ee28e453985190442197a28cc2d50a3214e40c885d28443219c215874f0c4a088430b85fa8ca322ac49f892b106a15c448e458988a6281a083c5890ca2133452a88ab0b122f5441a880b127e210408389d310e5194607080a914d1135632884d48fd30adc1e887e881ab035406b82e08f0b12ec3c2487f8bd6146a42eca4308e62c5a42bc7f110ad1fbe53d8573124e1e3c29687ef1125140e27989d30a0518064e786008cc7))))) (q (q (q (ReplayFast.packedGroup 6 0x287c296889f124e08542a884d91c95192e53b871700122e2c4ca8f030b7116be07a8aac8a9f03d454381cf839e0f7424643e984da282c1f88a431472105c12ac28f04a9092653b81ad035633641a8826d0196196c3d2824913ce015c50d8c650bc2137c49585670b5d0926443850518ce296c12442238806088c367420588fe081421383528793135c2a842239aa6088c53d826d113e0fa433c83c90d11111e72382b68793153c1e48a7b0fe2029453b43c98792192c66c43c989ba159c53d892507921edc66c43c9879221bc3b784468d1329ec492876687d30dcc1ba87e106e20ddc1118a7b14e6279c53b83e90915088e53b874d104e0a94661835104da1e74510837706d20dd43f0825b066224dc26e890b110e0b644f3856711be317c29084dd05ee141c33c85150d5e0ad43f1876f0c4a1a244de89a7109a088c2fd4a21880609b41f746898c4a1a244ca8009135a2eba50dc0970406015c08e49e786a229cc04b80571519242e15e834d0b5a243c4858a3b14210fe6136842b07f1274610687b703b914463578511056926de2b3892b1ab5209e0d78c6a87ef0da4210825d07ed1bce379882693573abc5e18786931f0dc41fc438f829e186c230838e92ef194c6b2496991fe2e1245dc98f117633b217cc2f9199e33445638690926b24d453b49539d52206249ac85b1b25240620882928337333c0cd408586a2006411f808491bf0ce449b8ba0919b29ec1528bc09187286c44f8c369153161424548a7815220cc461441d80b610720d1c1a315b118ee49f863a90f715b467145d594ee14b451485d4827720dc12e893f0275173626e892b109d013653d82a50b9a29bc02682b68fa3343c19341018202333c6688ac71c051b9e3718cbb19a2285c64f8e02843b1e1c75786bb193d037e4b480de843718944ca89ad043608745d787d084fb09f453b43618dce0d82423c74510f500c63718030907337cc67248359be633a2418cdf3136d20be6f88ce88fef2ef46ee42c38fee0b0a416c7f71bb920566938e8c887310e467f481188723402005c439001502d605a8cfe901f02d46804795816a002a066c0cd10211e4e06688148f0f033467e42f985f2203a399c2f912a50406080880e8dc32ab439945798dc225da2b5ce7f11bd0ae607482b889db15e42b54199833213b23b2c7e11e6d0fae1f58a768eb7159c480474d84da303a37dca2f14f11816152860485bf287c16f46f5855224d230bc20b0c2d1ade512878684430aec110437b86f620d2271c4e314e5193e06986b6843f087c53c409f81d6027a30ac0c704ca00d2209c8a70de90d0e1a18412846b08fc11a419186ee0642252c82d0c291246076875a872b20bc454874c814320ac5e9408b92b61c4a014cbf70116309c08080a114e6254c05a8aa919e233fc08f84a51dae1244699802914ea337a06fc96d01bd02860458a73014213cc4a3864f011629cc0508947105613cc1ca884309c1193e19d8a7514aa1edc2c088cd0f2a274c3b18839047a211c7284395817e16144158135168e08f2050c08b184e04044a980b504ba1d9455a8d0101420cbc69983951dae33c42f340a1811609740508a7303de2d4432d8a7514aa30cc0a7865706e220c428a84f681430ddc050808b0c6629ca19dc1ef0cb5046e17482c0811733c44b4808b14aa34cc4e88cff12da0e5476b811f0406087a045c08b19e21e4c4b48d3313a233fc4b683951dae047c101821e81bf26ac1ca408b993e0d6c05a808b1a66046c06f808b19be080c6088a2082372aa41ca8ed7023e33c467f40df811634cc64f835b016a2ad468083951dae33c42f3408b993e0d6c05a80df0116046c080833b1851046e66f8ab51a020e5476b8cf10bcd037e64f835b016a341c55480df19be2abc25280290921037e4158a550202193c6148653128e0b92045c33b13ce20ac2b98bff0116227c1f3408b83de102402380630ef6080c05880970236025c53d8345040602c449582ad0ee2022c63d80df1aed0cee3db86e50f1e159437d80b10676098c55c46fb844e295420d892b105e29a429086fa95730d54198892b15960682423c1ef108d279e52a8d328dc704044a9464f82021b8c614411f9a0e216c4f340f3823e020407944458dae0394327860d08892ade3c686d70ae6132a55ac00b1a0225b2557cd011a262d4a554cd07001625bc4b6885b19e633fa550c36712b52a7e04c8b1c8a07194c3db850284fb09f4335415d960e0c8a0a1c15d02852a6649984d30c3d179653b852d0d79136e33884da85d717941754129825238a203bc077075d208e640886510461f6a1e6ce991d422dbc49c85bf079a00e2544ca8914f52a4641284b4951f1f8c56c45d3898a174c4724a7d929a29f2544c30f18992a065bc83f4879f19741e78eca94fb26644c683d5076129c62fa85ef1635226632b86f993a633d2302c3390c090ace2a986b910e1090e37c8242810f0dc4050407b80f6021c15981ad1131246641b8263123129b62c08a550cc512be53d82a9095d130615d84c090cf100c1fa413b8276219a31dc82b0c7529ae1bb848894cf16142b981dc91bf0ad430688de8e0318bc3804a6386fa115a121c35d0485297e1dd87c494bb06bc5fb8a7694b708ec34549778ca6352a471c92f17651bd637a88e292eb24cc292485192ea25dc42842c1898a) (q (ReplayFast.packedGroup 6 0x1a6e5398207065e03da344ca3b0645192e26f817a8c7b1b94351878f0ae6295434d87888c2f320443289088a471b5c3a285231345004611d80108c0f39dc49a419b9976066a2f9ca4111a914e607d853883ab075478645eb85d2251c5ad45e99d8e20d2050c57314aa028214dc153053516ee71983251c6916666e185988b5f3abc73b45a5827a1c72089ca73011a320c08945998fee06f22c4c3710b1215f21f3cbeb07cd162653f855885c30d34170458784c60cd449143a987522be22bec371170915462f789a289db186c2c344b3916a28ec28a84c71c3912364ad87e687430e8446444858db23022224ca7b0472118445b42e194f608e423082e0814322ac050444792b6230a216ccb3038a201c4d5441b913e284a1f4c5eb0c7e17cc28d429b97f60a6c41c427f847209fa1efcc2f0221004645b8aa305c60d3449b878f0b59003e008800f06d90f76201882487b720dc174832b12210ede41b892d0652244a1b3c11f19e6179a18dc58914ed0c2e154872c82c716ac0b18b1c85a317bc29385aa859f100c5eb42bd96b229ca050c92b01410a4e0b28bde851f08343d981dc850f1ebc4cf425b9ca61eba074c0e904b60d6437a8a7a81d303a43178965100a28ec11d825b06fa11243f58a7d080503a607080e701d2147a12dc80512ca274c12bca3b0b49095651d870084a3118445142498556363a123c37112d108fe3c98ea91902178a0cec19d076d088e23f8616840b274c6e041f9926636820f4c40317e9056670f815883a30be450b8c9e838b32cc37341bd97f620e409bc8e71bad01ee3c98dd2804b29cc04b802480c70cbc03d8a77026e1b7c0d58ac9035a06bc0eb80c901b2295453d8c6705b2013c0d287b708060434259865f153a018c2bc851480c729d43db858114aa0cbc2428791037a2edc01d8da5051e0a140318389071a362c27f808f156506f62bc85ba834b29cc02b842c826f04dc1bb8a9c826f29dc09b8a7b113e287c68841378ae6043419781a514e60d741018097022213d453b8827037a1b9425981c514ee209c37284f9034a29cc1ae8203065e025c08880570c7a295423f846f090a0d9c2358d5f1432194c32b80790e161c344478789162222543dc813703e217a435841c586ba362c143828f0cbd06f632a86ee834b069416d8a770f1e1b9403d8a5512561a7c6f541a594ee1b9403d8a55104e330c19781a501920abc02781bd14ea29da0dec403021a12cc3db852b170a197c21381c50f6e1b943d281ef083613b432981bc838b07a40fc857905b21b9452a832f0a2a11ac2dd87911b4a07dc5db814d07120e3407a828f050a095c22341bd8d5e089a0d2c00f06d901ee53b81d1038a1d3413681bd054a295c52a8223104e043410284030f1e22741238333066e24dc1528351012a0af403d890b059e137c556830500c605d411f846f0349091e12481c5104e09b41a881bd065e0a9452a8223021a22743a6878f0dca074452b89370ae6100c16c804f13ce1cac33e87b70af2094423585211d4e091c2d642518f1e1b943db85791bd6145423586af0fc630047534249910e2a72123c4df00c507460e2826d037a0a9452b8333066e0d4452a8827021a08140f58a77113a074404a82bd059e0c14237852b150d07460e881c5104e09b41a881bd065e0a9452a810d14ee227437281eb03ae295c1998337040a0db416c804f13a215e4295846b01ea2a1c0e78ea683a3279c4438a9c838b29dc13681bd14f6249c44f8223021a100c3728a1f17f229545048013131d06f666c82491cea29cc12d865b0f4a29dc1f4826d0492096c32d81f1009608141a882a506620ccc0de846f0a562a1a0dec25b0cb61e9466c8a77049239d4539826d06a2159c1528331126e19f43958333104e19e40f881dd021a11d414982d1144e071451c8535153a073c0de804f110e025448582550616134c3158625048e094435641bd837a0f6c1ef82b7048e0c6a0dec48d037a0744623830a838b096c32d81f106a209b41528331066609240ee82d1144e07141498cc3060a02540de8519091a013c1ee8ea687d329ec44f89270a5a1544184ca7714f614b450f84d909a634ea128c25105a90b46136852a852709b412d865b03e2092402582050a5603d20e2c25b0cb609241368351054a19e40f881dd0096043423a82050c62071412a852b01e9095612a830484b70344067836c84ab28e4755830a849306b412480d106d909261248a7314ee06b40d586df19b211d4086820508060d44136865b0f4a07ac0f8868919860a9412d8c670662159c49b8333058a19f412a833114ee06bc36f82d1143e14b444f8a0b1c460fc45218a3910c60a3c184425584aa0d342908a3b052617742cc85df021a1c5c23382a507e214ac4ea80f50c960b8c312862b04760b543578b1f10a50a4e53985670b662e5c1f8852b051e03d45438aad08de181c04c830a84ab1e9453b826d06a2159c1528331126e19f40d582c5035a319c02782d9044607c40f586df021a11d410284031622187c2ee85df09be2e5c33c83e911561454315864b148627947538293033a09541f843e984da19e40d581ad18ce0b6453b81af0dbe043423a820508060d441f485af147214d400483f10b7215f4312862b05aa36d435645af86a2100c10282a504da0fc420b828f0b5d1a2653b8a7b111a) (ReplayFast.packedGroup 6 0x3b1c7098e271c7a32147508eb71d9e173c74e800b12da25fc1618639137627344ef85bf09520bd479642b9966e1fca157cad509550a8657b8308842311fc108407d883e01f214dc79d09d907e62b685a6810b07e453d401d803a021213fc0d3114d097e3db8578845b039c15c404f84de013a113c8a110f50676205819c819b07dc066422385361c320fbc2f90f0d07ce52086d8806300c466741d38c7227020d0c41104fd06566dd86b0831329042f987e882d324ac47240e39a0e216c3e840d990fe17b41f440ad89b21ee2044ca691e2d004600886e5011229ec1b880d881130224222863d00220dc41bb8a550ae613dc327851481132fdc0088a550dca062406c8169011202b403c81ef0ae62b9c1ee8017110e36944a3881b071632445e040ad82d22fdc044807914aa15cc0088a73016208040f78ae706e60dd444380ad06fe0c446d28a9107b60e2c258408997ee05a40f786e50312036452a801106ee1c4c51d84671c0e2a2457383dd002e2d8427f8bc101022a8c1c68bed1b4a038c443808901561d243f241698ae62954372801106ee062427b88b3116a1e3c6f58a730022062452a837515ce2fdc197837709ee22cc3728a3b06e6381c31e878f0ae624ac415867f0ee20654031809718f60c442a88b3f055e1c8c1a6813d0b6236e42fb880102d22ee41da41958ae600441bb81890e261b9452a8a3b105619fc50c84f70c7a13e40ca8bf714e6081c1978c2f083906560ca882b120604b20cac4e10aa60a843d486270a4613120c4c371002105e6415892b122a121463084fe82cf21a45a0886c826710141fa412d8dca04ae3c7804c81bb29ec44f884a80ab2ebc2d9403d80aa233a008ca55002200f42238a7a807b29540088bf7007a209c463848d116a22cc06e80111056101c53280110c361e345fb803d146a28743728063080615cc4a687a10c7a1d6426a812b10d903765fb803d104e1b944158011091a28d45168a1d12b61dac5508063025a0f74201857303de253400b840709fe18f42558099012e29cc2e589470f560372095c98b11f9042e1fd841907e900f654e8403129a04b4008870f17ee15cc51d895b143a1b5c52a8713025624ac28082ad0c7a29cc72b810b036a06dc18d84c5076a21b434e880d047212ec01e877c825b1b5c096878f10560132096c573170a004413688370dae1e3c50e8eb5120618f427087d71bf103762a984e0802315cc00840db8852088a046c3ff08ca0d1c24940118806036c046801117ee0cbc52a82011812063c2f540db802201a41f7408d88060fd2008c57314aa00443c686e5099501f623d888480231e3c00886e51056013203bc33f089101d6049841c809b1ec4113401180ee2fdc0088a7b07ba07bc00b888300fa0ce4466846309fe0a945b28b6103ee100c433842912d219140a480db02f201d41a4819480232944385840307f2274c51d878f0ae61b9438780110f6603c41918b7d009a0f0a028c39d0de9013647c82c4802330a4539807714f6190470f8e0b08060fe440e8dcf1a0e216c64f835b0f2a25bc60982f9101e047c6dd897f136a18e44dd870f0c7a3ab44e982a50ae61b9474c8a5512563b544338b85083210a41948cf119f6343c19382cb1c560044194892b17ee29cc103878f14f60a942b9840308c2059c1d981f103d603d45d4825f1622137c02840119e0202342338011026623746e188190f2630f4432869b0aa2013417783b4811b295431e8a3b0dca2fdc264833d12ce240c28a84e1150615bc3de89870eda1cea03bc6e501b220ac03b8a550ae62f4203bc08d03a60aec5c48077113e287c3728bf7065e24940d08a73040e0d540f987bb170a10d45b580dd04ea04b447f84a107ea1064734818902920de2046c07717ee0cbc536808c83a72fdc4158a5503ae07645c281670ae62f42096c401080a117203bcbf71056227c52a8a1f0f1e15cc29689270b8a25f409e84df1a22259c4b2831d152a100c03b40dd94e6199404980dd022d023653981ef07ba0aec1aa8e850216081c0f7865102ce08b41ce407780ee01461978a7300a2081c3b8808d12aa0ada03bc52d0f1e1b5c002807f19ae2b640a7846700ee074a046ca73011a04b408b421184220d4a1e2c7ff10ea0f1224bcad9092d206e496833904790b2e6dd8dcf103a0b2a2b7c63d0add1176492845c8d63370c46e4407949a1ac2148c4070521159603d81de8a7318bc5ef41698dca27544e4816906ee0fd20b4c82b09f21c4c50c881a80231e3c7618ec502d20f8c00184d90a4a13fc00841698c7e1d143e9863f032e149c0b484df074103c62b280f10a7104de70f88f3026e38aa3c0ce1f138a26ec71586411c12166209bc82f026e20d2361c78111d61b0a34dcc3f0bea30f21dac4c51b7e0b52099ce1f1c2623cc1da405194e60144099869a902f30fc61e88650bea35ca361cee90d8510d63c680ed020610d2386cdcf02a61c32047c08f06262b52255c30309551fce270886d05d23b8a3f3c3910c391ee62fa85b28ed72b2c3b547a79b8a375c60c479199de1e9a3c4ca2302f5124668e84911a351c3640e8bfa8e17108c1b488668ddf28ec24646e789d61fca36cc5f309fa0bf20acc15919091ade53d8e0b0c823722358c9290d6d00fe3a2803e8277202c09d46ad9ba6205a351ca550a2a244a34fca391aa9))) (q (q (ReplayFast.packedGroup 6 0x1b1c49744a99162276425444ab93a63b1431f8981013d116e36e856117661a221a5c661005614bc001831312110c3638786dd14f614b4499889f143e1f0c1fa86710e5d05b653b816d06fa1b7437a84c114f6119c2968933113e2afc397840307e90ac629d8745163905b653b86f514f6227c49984c108ce14b4460837d0dba100c38783f50e5e05b426d40a79056032c04282b106fa11cc1aa8a6308b612ac053830d06963c74624892b12c2026404985d303f223fc2698b7288d3116c2348a62831b0dc4067ca7910ce164c5c2818d031609d40ee80cf0a311bee51d862f0dba256c14984030cc2136438788508de31e9453d852d1266227c50f8a991a751bb643a84c50ede2562343c6dd14762c1c5be428f8bb2149c523820d051e1a1c0f2408594f614b404246d994f6119c02446d59266304c3a585cb187e30f43098a708d87322410381dc8733387c32083988d6317341c5467f982607442168eaf0cd730fc61e8c810bde178a044c78f0111125e31787bf092d171e2e385a28c8b191464b466583e235b20b1c5270e8a058a32ec74502ca1f94091458f8a42163a328c6971e722c12327c2f919e233ea322c6411c3118f632089c08c6f2684567408594f6227c042413994d204e2221cead0dee2db203dc9b3088601ea313c76f135a189a0dec82d03790846214821087673a6431f87510765189e773876e8b9f34d41c645118bb63baa1fcc8b511150d2e1a585ce844719044e083f881a7088c06944a986f23802248c42b0ba10e7e06c879b0a3501de07a8077073d114622885108203040467d8c131a1e364c40a8491095101d65398207018601d22fcc371126117ce57d882b184517b644d8cb882731bc43d881388a5302d418e4443987e30f43ed85f708850f6e49985290bb2155a069cdc315fe375c64b8ec71d720f6a054c0d3015215c442445d18192197a273c7bf0c5e1554273802a85c708ec1a688bf05c517362b885cc89ab243c2b884d48b9f0ccc198441d9d4223b41a9841c8b9b15b426344518ada114206ace1f1c2604dc06a45cb9966304c64f86910b7d0f6e4e08c87139a0f6a1d9cbfb07650fe674c8ead192e375423e89df062239e417a893916de3a841fc89c7190d16fe7548bc3047d169e24985a68ad7387c6598e131c4e15ac64386c3198d169e28186f880fb082c03e459f8f4e384a06ace2701a916464e9862f0aa9104e44f841300e5161e4e98b8e87b73a841ed43f9939a325c6ea89df071a0c447618ec51cf20f8c4d982f50dda0fe2205c40b07f515e653982030196200a2b7cc971d322704643849f07f515ae6148a7318261b5464388b103be205c17545238c4a360a276c4c510ae0b52274c4930b2113562b6859e899721941754413882620ca11fcc13047e3aa2172c94710560b9220ececd083912c61528586847f2cc43c9823f01f61f6a257ca370f8d12ae3a987dd07e90c964ad89d314e61efc51d85d0864338cc71a8321064a1f721edc35306ae0f6a1fecbd707fa3b62254c7db0f25129e2ec8b1089430d4c5b7865d1bdd124e402848c88ff384c23f448d898e12164e9825688ff370c74c8e1f0f0204dc3208e27139a325c64383fb9d323a841a98b6f12720bd41fd8e7888f718bc4e984f30f7e1552232ca3d13a6202c31784c7133111763ad8762888f13ac49f8676888717e434640b389d602ca0e8c73303a10dfe64b847d06ae3bcc1888ecd06fe39e221cc3410ad5064e0c982b682db1d140b68396886b1d2460e441d86921fb220dca0d02010f765068e0282ff387c320817e879f2834371438b943e1b7451d841a8707373c6dd8db1032a060a191c4eb0571094617a8e788483020c0ca4193848231120c1cdc30f0204dc1c6417f93760f7206bce271c3203560d3849f071501661b8805880d7225c1c14059905601641ff841d113e29e44928135087a29e40f786fb0afa100c1fa801f00d63bfc0c1839c80b320ac1b883ff14f2107402c80d7017629ec15481ef08c2094411880d481af10741ff8a7900b2113c2218c6914f60aa40f7801701aa08c43b0814706f623bc0bf80d702f5035600b8a7b0552064a02cc3ff14f203540f780590cd503561ff841d14f229ec21a8447128e161406a843507fe29e44a384e903de1bec521844f0dba31a41068439064503561e780bb14f60aa40f78461151209443c4823101a9064e06a8193095d111e1ff8a7903de1bec21a866b1982251c36f84e90d1210e6201894c82bb13a40ae83c2883b0ffc21a843901d219d42bf43cf976a2d1c40d438394821072162c3cf058903360668d9280b306d40db88af07060162222cb03163910e653c81af15610f1e1e3850a886b0ffc5398ae4883b202c49f88ac881722c41bc44078b9a1ebc26243dd939a0f721ffc0a100210f6e18883da87bb2bfc1ee43fb8b7e277c1a485c11d590fe664389391d422dba1a3cea1068d0fa66e7881d13690f764ec8c97062237541edc0391d9a0dfa1d9caff071b273464b838b93b237541888ecd1cf20dfe49c82f486f338f425343578c6e27721a9c6371d790d2662989dc868f314c75e433f9c56390a19cc79512dd002e005896e863b1e544b643119e022502184cf0112a10bd67808948858b0d5c21c835b19761a446688cfb1bf63b5c6d88bfb1c56390464b8c531d76343c6c98dc31bae) (ReplayFast.packedGroup 6 0x44c58f814b056e2b6454f894288b310ec64f879d09ba1114283858f12ca0d0415a44578be2146a222ca3b142222cc45a843888773a6453d86411c3e382c6998dbb1a0e304c399885b067235040e8880f023e3b5c16186391376273465986910cfe3c946e1859915fe05fc64b8ec31d8a0fec4d889b307c2362474a87db09461ab220eca3b142222cc3898a730dba0dd44438c8905b2194458287df013212e43838736853f0d7453c826d0196048c152810d01de14ac32f8679111e16745f284270e4a03d4406829e881f34cc6dd8d0718261ccc42d83391a820744407811f1dae0b0c31c8cb3193e1a44678867f0b963c946e98dc31e3e1fdc23f43d1947618bc2b3872b0f7e332c1e8836915390f4631983af84da043433c8b8a87533c946788cfa828701d40a180c886fb29ec3208e1f1c1634cc6dd8d070e66216c19c8d41193e0be4407811f1dae0b0c31c89bb1d32127c1ae86dd19f2100c2e0836908ea20ec6cd879f1c9233c400a8865192e10ec17588b11e3e12b46c4841c8697013c633428f90561b742b3872b0d0e251c14789d314c10c6e13e8a94861b227c50f810d14150bc669b8712819b0334335860685c734cc6098c27093607dc678860684d319d45e7815d8dba2f943a3874116fa291c2628a3b0b3a13cc344815d09b2176c285894f0b861b1c471415999e2387c6c481590bca077c36a8dd284ab29e453d89330a5a36dc539889f0cb6204c12a82a10c3d033e53c8403005a033c1348b76858b186410c87a08577154c587429d83ee3c9214dc23f1a3e1cc2143ca790ad2159c681427d8ace2e0c53340af855602ba045ca1d0115096e2888a72849703ec120c6dd092d01f629385d90abd01960328a5500f9073607580fb1bed029607887ca810b243448382c080cb01f453b89eb13fe01944958a790aea0dc420183f5104e1b2a032ca7700ca01f44fa89fd140227ac3a1868714e625c43d281cd111a1c1453d86f50cc10196032883706e22e12032c0a500fa28044f589710f4a1ebc0328dab13a618ea032c07d13d6029450089710f4a1ebc201837113ea27f44ff8a771b560214262892b07ea275412082d500061494275823b10d62414365813d08c20aa4171806509fd090679786f514f614b4127408594f224ac50089eb12e21e940f881eb0f5e021415489f514021a74472829d137214e41be84690266107c20a87dd01ea0bc41a788e1149e026422240a5814a20dc2be40a5925629dc53980a50ace2eca052ca7700fa27ac50089f514e609044fe89ff05aa0dc420180a504ce0fd44ea824a814b090453c86f514f6029429689330fe2095455286f105aa07941068aa684ab29ec499852d0ad22c3440982a10b550906561820d04b508fe29384a68467189c33041c78d8629e20b6cb75053503be19b81f1081d033630386bb1cda327c066407d94ee01f441580ef0f1e1b9402640ef80fa36ac415802702da02a4699892b0a3a387c3198c2914e6392440e8dcf14ee36ec60980ef02da274c53b807d0c6629cc4b887a5105624ac34e818c81df03a407781c706e220ac495851d0ab218bc36e830b1486118420182a913a629e43198a73040e2bec2f981f514ce031c50289fb18121dc41a5885f0d2e20841b08514838f33c41b884030616156465981d11486341c120862f10b6118474c864113a63ab4609838b08723cbc3308e0b1b12071a054ca050152131a0e3cc9f11e2185c7508e95058906364ad8a1d0dba28ec143416f905624ac34e86370f5e267c439816882db01f42398a77061603be3198a7314f225c43d2882b004e24ac53d852d113e287c126877519420a8469d85f313a608342d58629028901f653b816d00fa1b943748371014e11e463586d908ad01f603e80a102d9029e37287b116f901f653b816d0dca1e3c6d580110dd205bc0b686e9094a29dc3c7847314c6119c0778a7702da11cc37480850dca1ec418d8a6308be1e3c0c683550f0615cc6cb888f00fa029a0c6c97705ca29ca077c4030dea29ec2968933113e33bc4608bf91a762ba400180ef07a229cc1aa8d9082df15cc074818d0dd2287429f895b123605bc04285890ce905be539816f08f2184412a418d86e2055c23c8c6b08ae29ec233852d1266227c446813d1c95055e1b8878f08061c3c07489d30ae61b943ea87b11e2e18bc51d8a6902ca0b6c2908157058225a458888f90292051416a87210ffe22ec1d7416f8faa055c61b416d82da0aec23c872d14ee05b46f68a7306e229ec2968933113e287c22c872f038d05b653b86dd02da2df41068ce103b905b651d8dab13a629dc36e816d056218ea0b6c371057605b451d862f1b56274c074818d14ee1b7453c81230806197438784c516520b0437d830d0e5a11841a5896702de1b745f287470e8218bc4e984f3095e1a2422d84c10d4d05be53980cb12e223e4119816f075108ce0c68cb31826327c3488dab02da29dc51d86dd0c5e19741b884030e1e274c15d81231652131437d80e9061a1cb41a584ab07ea3b544b389ef140a387c40e8dcf1a6636ec683873310b60ce46a089b503a2203c08f8ed71b6203fc32089bb1d320b0475688f919e2116c11f870f13a614b4009827d0476053c4ba88cb0a960b5411988ba847f33ec6148e0b1e4a08fc16581951ba62bfc70981df093e0e6471384a88983)) (q (ReplayFast.packedGroup 6 0xd642e2824d01b2342c1c18711111a3a644bd884680db2ff4415892b14f2080c533848705d22ddc06180c7110e2f743d280db012e2e140ad8c8900de01b40acca7b054214b472e402186d229e4101882b12560a1c6db8b8503ba3604243802101863224174806f038d00960188a79010629cc1018c29009620ac4958065182605640de8771055a05e465981d11b6e39245e880250186031c0bf8065011505fe74c8ed5038e3ab467886411c3e373c40e8d331b76304c399880f063a35044da8e0b0c7226ec2f38cfb1dae0b2c57f817f012a3b0c7628d89136626c40ca87db100e03320e3c59b14a505e6032804b006229e40418a730406056449581bd055a20ac3b8809717fa036c01280c3018e221c0ad8c8917ba01b60f881eb170a042c0368ccc804b24ac4158913055a29cc3b889d314f2025c10181e3103e35a401287a5015a033c51d83b505de18940bc84ff090212544c685fb13da280c38241bd850e00c200acc2914e6005426540cd982603320acc92b14f229ec296889f143e365419e81e3049a38e2067c5270bde16c2041c04b006218cc03480cf168e292452781590105033e31980cf1b6e00c2041c9470c66159c415892b14f236dc5c2840306ee0dd41b98a850eca020c1e181dd102608340d98b0f0bba177c43c860f0435056603483691709033e61380650ace012c3318a7b0c82382c44588b307f200c43198069128e1cac5f1882b103a373c6998a791b76304c39984030afe274c2798c9f161e0a6c17c81f7098a18fc107880f05c637ec312831d1b8606544bf8ed71daa00b45eb83ef019e1fdc0de89b51d5a0dd407f863d01aa1f8474c89d1102628745ef89f90589052e1018a66809700c402580d3953a003c1b98dd08097012c3198a72812b325c23e837f0dee0fea025c03100d20d4453c84030096003c016865f0a561f84213865b03ba09540f882a501ea0cc41998a2708de073c182878b012a0d2a041c4030a4e176411f8557165e204a02dc36912e500c66998dbb1a0e304c399885b0672350403286dd1c3e29e4201805b1b9e207441589b5011628ec1478e9914e630a40698a49149e25c476a87a519e202d408f8ed71b6203fc018805b103a34cc6dd8d0718261ccc42d83391a82373c4da8a7900ca0a3c53980d312e233c405a811f1dae36c407f81eb03e21e9476a8b471852022c74c882b08061b7470f83690a020fd40e8841f082a33ec18c8f251376370c0ca8137093e050c0a58e4902b20542018cead02c619044dd80310c5e20ac09189070cba235416040319c9200c42e689e9039a12ac1c1838d1e4a2bfc67d82cb05f20744705831b193d00c640e8dbb1a0e304c399885b067235046e789b5016a047c76b8db101fe387c32089bb1d5a022c74c89d30c5e28ec36e871309f219847978a1f1c160b2c57f8223071a389c76183911c260f8430e81951d2a00c40414163968e29ec0a18a1f05e1054664b83fa828724ac53d8bf90285034e032805b051e29cc0458e99147634cc6dd8d0718261ccc42d83391a8220746e789b510561b744958cb514f6382c31c8ed502c6019402d8ed51a6636ec6838c130e66216c19c8d41103a373c4da8a3b0dba32d4705863914f619041478a7301163a6470f85c102963924069882b004e170476a881d1b9e1b7469981511312173426384d3040a13343de869717c9034e0e8880f023e3b5c1d480d282c73ab40b18a3b0dba32d453d86411c3e34cc6dd8d070e66216c19c8d41103a373c4da8e0b0c7226ec0458e990c5e20ac0918e6b0cba23540e882c119e2203c48185e719f6284476b8f25095606546e18db101a9058e7248027038e259c2e684c711a2134c1a089450b66327c17c880f023e3b5c165817f095603643d18162838f39247568ed51a6636ec6838c130e66216c19c8d41103a373c4da8a3b0dba32d4705863914f61904614808b1d32274c3178e1f088a19847978c9f05f2203c08f8ed705962bfc0bf856f1d86389c4d98e130fb60a740ca41519c9236ec6838c130e66216c19c8d41136a28ec36e8cb51c1618e453d864101163a6470f8445193e0be4407811f1dae034c3278f2482970da42018a790246032c1aa8273054a03bc1fa8bd7111e107c20a82751db203d404985190c620efc37041438ece007a089c4030dba1efc31984f30eb6251c4e985470ec620342368aab0132290c5eb832d06560bfa02dca791a6636ec6838c130e66216c19c8d4100ca1b7470f892b1daa022c51d862f1d320c3453d8e0b0c82330c1e88a7300b62d1c5248a4f021a2a74007897114160da40e38c890f4a3ab414f81d103ba33c4724880f041a179c67d88d517ca059476b8f250e821c241618dc30b3218e43fb863d15fe0ecc22b838c80b701941e88c2914e629e436e8a3b061a29ec0458ed51256016c03283d114e630a453c86dd14760c3453d8e0b01163b542018369084211d46b182711c92009c0a18113098e0d0420741139c1634cc6dd8c130e660744407811f1dae32cc210840306d209c423a802714f60d7432086dd1c3e33e45088cf71b3622cc37f8865085a3c946e1859915fe10e41be405b9d5a0a7c7248459021a29cc02d8207085601d41ae80650dba28ec1868a7b1986022c201892b142233dc20e827107e609bc06485191abe1a0c0a884d30ae208ec11b85b310a6) (ReplayFast.packedGroup 6 0x7453b8a730ace251c089832480c3007453984f314ee008436f81c10fae0ae426288750481016e53d8a79003a29dc01084dd0f3a016c56481ab035a022406583551256025c40f858f068201bc15e888905a2023c4e98405035a19a4030818f0a0e1f2415a84c5100a059a047c57906aa032c152882b109e131417789d312d235fc27f83771dee1254312868480632874018408994ee29cc044852112562e82044ca7300df007453b882b128e3bb42bf403193861374495882b00622e64037407d85f233c467d40758a6e01f202dca7b00b629e40658b3d12560d5420180ef14ee1e7426e82a500421b7c2c7834100da0da45eb83f50652107c20a8ed901ea00bc5d488ff0b5a0b74487891680db29dc283879d09ba163c1a084930569016e4e98a7314ee141c3df801d04d229da02bc5cd0e2500766d5801d14ee008436f8a3b0619012e04c8cbc803b00746d5403588060da45e2401d803a0094317810d085d007653d8a7700da00745fb835d198624ac0108ac9035606b459f8c890192016c047401d94ee00740458e990c5e28ec5fb8d0718261ccc42d833900da0d7453d8cc30c82387c7248e0b00421b7c6dd80a31d5a3b5403a89d50856109c20b81d1101e0d9c4bf808914aa04340078d3304ae322476b880d167a0b0c31c89bb0096387c53d86411c1636ec6838c130e6629dc42d833900ea10ac0e8880f06ce25fc00e808914aa34cc76b82c30c7226ec0368bf71986003c64489d51476028c0868f2f00421b7c27c8a9d168e145c5278a4919662b6c0688c291daa3ab40458e991256392402b8c65006a02543178a3b14ee008436f879d02e222046a4855519961c240944095993e1a4433f8f251b8616640278095071a36241c887d31c1e18745aa82d68097012c124802f19e20c1c67d831301ea3c940f885991102013c0b285ce8113043403a842b003a03446148ed501463ab451d8a77011639242228a11193e22cc45a843b0ae6022203ac01d01a230a476a80a31d5a29dc5fb840301163a646838c130e66216c19c8a7b0c82387c7248e0b00421b7c6dd80d300ea33c40e880b506ce33ec4bf80e3058618e44dd80d914aa29245278d371a6613e47928dc30b32013c04a838d1b120e4406b8e0e81b300740688a7717ee034c03a8c291daa028c75684030116392401086df021a0fc42228837193e04ac21d40d78c3a2782069ca7b0cbe09bc02540d187a229da051c369153901b600e863314e5016e2b380d2809f387c3208afe803b007402780210dbe257454e404f94f2008402781ad15920db406881a5003a22ac53c8021009e06ac0d6805b14722a740c8890f14ee09b433c810d0e5601b2047c1a518cd01b63df806c80b710842e8404f803a28f4455892b04da008436f847508062a7432f86b50a2e275426a825711ae18bc51e8a7700421b7c2848b1d0e121c0c2d2401d94ee00742b98a550f1e3c5c32986550a2a036200eca7b19860a94136802114f2016c59f8ac9035606b4068853306d6028c1998a790ba2105c213801d054a07ac543846f011e013a069c0211592069453b809700ae04745cb85e10b65016e53d8cc314f2016c3178a3b06a20a94495826d14ee008436f852b01de003c08683d10cbe19e43f0871314e6109c12b8b3d101a03d43708307041a220404c802f17de1e9458e804b01f21c2438e8b971c1902be10681fd01ea1b82027c26d14f214ac15280ef19860db43f0804f06d6196c15b833303d6153a037c61b0f3a1924545816c80cb374c0ef805d9c3e1ada010c02114ee1e3c372805d1056013202ec0650042035c53b86e50c1629542b986e50efe1e3c78b86550ca6145406c892b105624744a2893b05d2034c53980a10022274c3d8832f00de03bc197888f080600b41b48bd707ea09d420f841501ea02bc4b4851900ba0ee42a5406f89d201bc317833d0b1e123c0538be51432136416a87410d1d03662018de509ed034e52a80d281af00840328a5514ee1bba069c25f05c9020e4dd80d680df18bc3d88a3b185e0d544e984a50dca15cc101881f105601bc0418bb30b4e0ed429e87430e7d020e1aa80cb040601bc15281170af202b451d83b505de1aac27f849503a901be0788551022d012e0078c668043008453b403193861fac3e7402586d22a72010c021006200944558287132636dc33d8a728063008401888ab132600840188a790096043401280d314e62a743958373001e09b43f0867913a201b651c86dd0c5e150c69c8f2f0e8625aa018c02514f2159c0a58a72804b008445586dd147a00941588031132601b2018c021004a28f436e82b114ce274c106803080db048c4e98031820a18ea012c065004200940188a3d115624ac02589930c5e29e436e80cb075e048c086881317ca332c38987090279012e1b48a9c8063008431785cd153a0da421740258b2e008603280251daa293c5248b47006229e40418a730406012c415881d1b9e387c4958d331b76304c39982871b6e008403684871c9207946788ead03a224ec3d280b501be179c4da8ed71b6203fc0ac8641137601bc64f84dd0682141c54a839f0b1e382c15a82cb152e2bfc74c838c80df20746e78c130e6633c405a8d3303a2037c4da8dbb0bce3b5c6d880ff19f61e946598c291056387c4958a790d2203346e18195026e02546c4852d143e)))) (q (q (q (ReplayFast.packedGroup 6 0x36c407f8641137603a4229845510b6341c0da81b7012239243198027192e30a4054847d087206c40ca8d89018a3a6428085c11d420d242e5835300ca0f32065cead00da327c0d881951c260e6423e82471c9218cc0138d89185202a477982571e5e277c3108c4900ba0c3c18981df1ba60f4c3c940c594f2008400381b7036a11542298a7b0122392470f801d036206546c48c9f1a6629dc0d78c130e6633c405a811f1dae382c165804f103a373c6dd85291a8226d46d880ff0c8226ec64b847d0c6630a422787fb1daa216c68386df0dee1f5c1ab8501080632cc2e583f51ba602240ef8313062a01740cf83c51d461f6c250409194f223fc065892317ae0fb459e83370122028e044841f01e9018600e882b1256001c074802114f206bc51d8453036a06dc53b86df14e618cc343888b0ace251c1fc88ff13e22ecc5a28a6101f6149c71d8956807f24ac2c64007804229e403081ad0356001c01f889b14ee1b7c201869f0d6a23fc2e68d2280c3001c010803f003a29dc36f8a3d0562287c296806114f21b7c51e82b1143e165c29680cb13a618ec3a180c480c3276c4e9863b0e86188c783403f803a008436f8a7714f2001c2968a1f007e06ac0d680a30806034444f833d01aa18cc6148e49103a373c6998dbb18261ccc67885291a8226d405a80d3193e0be42f38ed71b6203fc67d80611d5a2924527882b1d32274c76a89330c5e1c4c02b8d37090e24ec06b84ab0a361e6443040d7870603343488259196630fc61e869b030a17dc6fe868f15b103565248a4f1056025c065835511fe241c40f86b509c213e42724061803a20746e78d331b76304c3998021007e33c42948d41136a02d4051850103a2179c76b8db101fe100c5eb80690c6630a41b483f5078233ec7248cb3090229dc0038a1f0dbe227c19e8a49149e20ac06880971d323b54499806100ae327c243869105d203346c58dc3032a1e047048137139a15ac0a840d394ee287c29680210dbe13743ce83410a0e19c422840d1880600744e98a79004200fc0d58ac914ee001c50f852d0dbe29cc319802d0fc223ec10a86bd029e159c1ed8762814700744e9802114f200fc0d58ac9000e29dc36f80a3012e256c3fa8a1f0a5a24cc44f882b01ba23646c284c909f2293c5248315148613946d68d7105720a9412484f5018e23ec2f583170cda147a051c01d0042001c53b86df14e6256c4e98a1f0a5a20ac46c84f9161e293c52484e480fb100c5eb403f803a20746e78d331b7629dc42d8c130e66341c19c8d41136a001c03e8e99007e33c405a811f1dae36c407f840314763b5450f852d1266008436f882b00c21c4c02b8cb5193e34dc5278a4902c60be400f82d319f608ec1638f2512ea06540448ead011e39240c18ec30dfa0e6c2ab408f8c5e29e40658f070e861d14042408987820ef438c403f8c5e00744e98a7700421b7c53987bf007e1a1c3b1407d811629da02dc403074a05ca003ca79003a29dc01086df00b618cc495882b00fa1634455893f1472202c0838a4f1492264c33684c70ad213e42238a590b7a13d45cd855301062b2407b85f70aa621d443b862f0f5a25ac774800681071eb40c4407d94f6190470f8e0b003a20746e78d331b76304c3998cf10a5235044da8639137602d402d8633185229cc7248a771daa020c74c807d0806018203ecc9f05f2179c67d8ed70596013c2b78e271c260654066869104b232cc64088650a023ac403e4083811629da018c92b14ee008436f84dd0f3a163c018407d9d5a0e32030ca77011624ac26e879d0682141c036858f098e147c1b4871304760fd423383bb0761016e53c80610196016c00e802100fa2b2449f867b0cee13d415e407d80b629dc4058083003a008436f8a7714f229ec02d806100fa100c4e9862f0a261c3c1fa880b147a0ac406583bd0776152c0a7814912d200bc04481050e861eb43e088810f4a1e8450c8a150aa616f415c82e909ea07ca044c01d0c75020e63c8107091901f60108083003a29dc02d80210dbe28f41588a1d00f9020e36f87d680fb132431d806f06ee21ca037c82b02d101862cb805b94f629e401082a500c2032c59e805b035606b432d88ff03e201bc04b835504260ff2037c4030d6a025202dc05b011e00746098c9f1c1634cc53b806f14f6190470f8e0b003a20746e78d331b76304c3998c9f05f2203c18e8d41136a18e44dd83671dae0b2c57f8e99093e29dc42d8d071daa1c2c0898089185233c479285cb032a374c70981df0732389c205406f80de384c0ca807d1e4901be7568a7b0c82387c705801d103a373c6998dbb18261ccc02d8c9f05f2203c18e8d41136a18e44dd83671dae0b2c57f808f1d32127c4e98a7710b6341c76a80610732389c04183fb1d863b141bc83e3136622c441181df1ba601bc6148cf10f2502560e186110909023e53b808a8113304c03e406194f6190470f8e0b003a20746e78d331b76304c399805b193e0be4407831d1a8226d431c89bb14f229dc0108a73184e126c5f1821d1bf63b5c6d880611d32274c76a8403005a01bc56481ab035a33c447f87e1059e23ec0668ead1b86065406a8ec31d8a26cc41585670dda2c3a037c01d14ee1efc415815c80c329ec53c8a7700421b7c50e89d3080601bc0d581ad11fe275c495882b09921a74521806080df) (ReplayFast.packedGroup 6 0x44c2398a4312e21e9422680070552274c3178a77143a256c33080e512f2094c6e58b268227290c53b800714e6159c3df89470ebe15f436e81cb139d044607c8a7901ff001c18583710375028e53c8007045e028c6448b3c81f329dc53d852d124e001c2048371143e03c653d83f5113e1cba024ca770092209c5fb404994f6012453d892714ee29e407c8e5b0186031c3ab889f01e103e653d800714e6021c2be889f01f103ee45a86f88147105405140f9906e01ca078c52d000e122450f872e809329dc296878f124e15cc09e8893143e1b9402487151bd2061c0788a73143e14b44938007113e093c5fb84b104d503c64e9876281df1bdc74c40a981522042075c0eb0d4d015602a800681d704fc2da40e794f206dc06181dc81cb001c208814906f6079c77d40e3927e180a070c5710061036e3a28ad90ffe22ea022c007082234d475885270e8a01140cb89a90f4a0e8203ac2a90ace001c03a867d062a24b422440d981a6389a06bca7b124e14b445088bd049e1e7429686db01aa184c3a1871a81ab249c2b6854d086d034e6e7859e81a3093c72740cd800e1044493852d0b8a155c0668799029e1b043508646819b249c2e285b30f4a192a065ca770f3a0fac5008a770f3a227c3398d2b07ad023e320808e818b03ac12540ad81c2039c24940a9838a1b8c0cd40a59d9e0e8a050cecd0611025676683a281233b54188408f9062270203ec37707dd017654e805c80f71bac0fc406d81be0fa202fce7f0561015642288430b5901366788c13193e0be467d80cd14ed00f636e8743086100c62688a9280432f641328021167e030c644838102be052445c402197b20994245401b818e00f2009c79d09ba24ac2c740078026028400340138042006c52e8a77000e006c01080130dbe1ec4555878f0dbe01344fa80e9003a1264072805e803b06dc0da8246802729dc003878f00421b7c02680130036297401040138036001c2b9802114ee004400e89d3094a1e3c36f87b10c5e28ec0188a7700262fda018c0310a422c440a28293005627f40ab404d90560132009c01b004206d40db88ff0025006e0038a770f1e008436f801b00da29dc02a8bf680db29ec2968a1f0429015653b8007003601b420180a705de129401086df03ae15cc0d581ad00f629dc003801113a61e3c3db84f30c02148c10c858703fe1aac0ba896312561afc26f8a151432015203dc92b00f629cc15288ff0af2295435a84ff08d63bda03dc82b0d4501b63048656803729dc00d8bf68063274c26384930271006e53b80070f1e008436f806d14ee001c008802103b2076c25280310ef21ddc32986ef07ce29ec20182a500f60a94201801d000e29dc01081db03b21ec44e986df10560da4139883b07de0fd413a83bd07762cfc2a58be50b3a05740a48ca5013229cc00d883c80f701ec51d89d3000e008453b81ab035a23fc35a892b1e5e02540528a7280f720ac003801d14ee004401081db03b200c43bb8a3b0c5e1ec44e986df17ca16740ae8165194a02645228111125602b427a83b480db20ac02640318c5e1ec44e98c951d4a1a9453984f507bd004e2018bd6800f008453c80070062004c53b81b9003a24fc52c86030d2606bc52086df05fa15040748465098e0ad410b836280cb041c29840318026007400383710062017620183f513aa18ea018c007002629e40108a77035e1b7c51e82b0804f2cc422e4013800e009c4ff89eb13fa27d4010845308aa113c53c81af036a06dc53b86df1daa004c0108a7714f2001c01389ff13d627d42298455089e06d40db86df109600c463b831500ba212c63b83150a5a24cc53c80650c6623fc03e406594e60224122882b02661d9431788471e0d017602e82470c6501765398c490e0100c670f801d103a373c6998dbb18261ccc53c8021000e33c42948d41136a29dc0d780b5023e3b5c6d880ff004e27fc425864113761b7c3eb86f71daa27ac4fe89f508a6216c6838e0b0596013c0188ead00ca05bc3ce8b01193e06c40ca8e13073211f44ec805d13d627d4047405d9c9218cc6c48c291de63b342018b57129a110c5908ea30fb6159402e4065800e008453c81b5036e29cc123863280273a645c28403048e20dc1fa894d1c9218cc0a1892b14e630a403080650a5a1aa403d8013047608c41698d8512ea0e7462482d9132e26342a4862d044e147a032cead1c3e007440e8dcf1a6636ec609873314f200840038cf10a5235044da8a77035e02d408f8ed71b6203fc32089bb139a009c5248a4f10b6341c70582cb009e325c6ea89df00ca327c0d881951b123a8475b8b6f16ae23a40368ec880f71e74338840680db01747618ec500f6077a032c92b00d901862018a79011210541dd841f1afa08c41668765167a199407a403180c200c4062406194f2008400386df035e1f5c53b801d004e27d422981b5036e29cc31988ff168a35ac3b14027804229e400381b5036e29dc0138933113e091c3588432804f29e453d801d1a6629dc0108007035e304c3998cf1016a047c76b8e0b0596013c70f881d1b9e36ec2948d41136a36c407f8641137628ec22a844f10b6341c0da81b7125620ac03089d31daa032c0108a77003a001c53d8a7900c23b544158d33035e304c3998cf1016a047c76b8e0b0596013c70f881d1b9e36ec2948d41136a)) (q (ReplayFast.packedGroup 6 0x15464f82f90bce2954699806d087e273476b8ead0c6630a442d8cb300ea001c0088a7b008a12c47248a77000600540458e991c16387c3208c130e6633c405a81d10bce2954699806d087e273476b8cb308121c4c05e8485101a28ec317866113a63ab423386dd09f208e43198c291492293c415892b012e00040678c9f054e0aac56f8691019601341ba80570e1a32246e888cf009e070c27a8c9706020ae403b80fd10ee321c61e86c5007101d63488d07009a16fc3868dd3009e034c03a40c38fce025203acc9700e901560098438808b001c0018a730c66098c4a38015121e102403e8a8514ee1b742798c0b0bba20ac5278a4909f20aea00aca77002a2fda01cc2eb01b10056003805514e6004453d84b11056000c495869514ee022c36e8a3b0c5e00e41bb89650b9a131c06d87710682366426985b31a663a640038a7314f612c4724840914ee10341fa80c31d5a005465980e70d2e063c0b28aab0e6a0e4c04c85f5196d00e653b8003000e0154539801114f612c40458e991c92382c70f8641182620ac4958695147628444598439193e0be43998cf1016a1b7406d8d3301be30a41f4843f139a179c76b8cf7141e33e431789d310b6102405e8ead090a3cbc33080cf1a0e0404386804f192e375403b89df190e02447138e7901a60bd46e980950b9601143c940159c16387c53d86411826327c17c873319e202d406f8c2907d210fc4e685e71dae000c348804d0e1a013c64b8dd50042277c64380911c4e00e406982f5002a025475887d319022d5417540459902011206dc78f0ae632ba067c80d000e08e420480cf06ea0dcc02b8dd10c2a070c624831309fe38543f74055800629dc36e8a3b002229ec00384090c66098c19a8a8500fa283c50a82df069a159c41584af161e2e6c02a40a3800e29e4206823908120eec1b782490145033e53c80070812361c11580cb035a3742065cd871935031e3e084fa8187001c11c8409000602f41dd833d06de2b2c05140bd800e0da452f83f4814b24ec36e86b916061eb45f240759d1e01da02bc37506e6032a010cef313be024403a8038800320ac4e980070f3a141c1a082f70026131c15a851f000220142d4883f013e21c40b382e9127613d440f8cb70b0a031c06180cf18be2cfc28c82d50bee18c42ff89a70c690046003840914ee000c2968a1f002202f451d86dd01ca249c44f8a550e26015c151851714f202945a88d37129a20dc1328261003e008459f85050eca25c40a487a5075a1c5409e80da81d7001c1318409113e01f450540e5800629dc045401b94f2001c00d80e51bce20ac13082f30eca2cfc0ad40e794f2001c204801b01ca379c1fa826103160bcc59f80c30a31039653c837506e6322417940cb967e374205eca7314ee000c50f80bd000629dc0038a1f0812098c03e8712817b104c4b38712814b29dc296866e80ef3bcc4ef80911cf201d617a8095014a03bc5ae401194ee000c50f8010809303ac17a40119456227c19e4003800e29dc024801114f201d410380e7000606d43c24003809229dc0088a7900ea081c0738371000e10044a680770f3a09f473580cb071e0aa437a89210dba290c2f28c990f0a051c001818d1b9a02f44fe89ef140a1c441db82e0819709f44158a770f3a001c53d89270a5a00c409e878505ba31744f580f8817b29dc2b18e9f01fd000e23082a9000e000c26b858309fe0d34628844880eb29dc024801114f2001c03a81b7036a1e1203ac007009229dc0088a790bf229cc4a3856706e210044a680770f3a02f4065838f0552209c37a89211b9a1b7452186870e7a096c2f2807505aa1ffc2b1827f098d032e0038371105629cc53d892714a2156a05eca73128e159c53b879d017a29dc50e861b019502f653d86f504b6063203bc04914ee004453c8007081201dc521847306e2253405e8461047203c410381f5022212ec072895b1b0d04460038371193103c60038a7906860dc44158ae108e229cc2be826304ca09841ce81fb0ab6249c4968449021603d205eca770092004453c8007081229ec493852d017a081c00d81f50afa098425d839d0a32052413e89710c3e137c0bb8181070902f60038a7b124e20ac53980bd04c6156a05ec00706e2326203bca770092001c204801114f20dc42be826504c20e741858a7b124e14b450f80f08093012405e807681b718bc06d40bd94ee001c2008371017a06dc0da84bb07dd01de024807700920c2c53d8a770a5a287c44f879d164e183406b8b2506820ad4112882881ff2b6416a8527119103e653b8a7b0a5a1b7444f8d6080ef11cc003840106e229dc317879d068203e44f98a1f0f8a162c03b848314f6053c247852100f636f44d982d501fe232207cc34113a618bc53b879d000e03e41c78b270a4201da07fc71f165903e653b879d14f6035c2968b270c1a0bec15a8b25044a201466a40eb9baa025203bc0e90e710126003804906e2345a024ca77000e102402480f900ee15cc36b80ff14861f94075837108c208e423b8d87029e001c05c82db01d2226207fca7701f203fc5fb40eb8f621e3c4e9862f0a7e217440287ff0df22b6429084eb028a03aa03bc0f905520124003840914f20d0c08884710226048c4b8811703d60dc411c83f51b9a007c04d80768247001c22581b7036a12ec5a8411794f2) (ReplayFast.packedGroup 6 0x3ab453d86410dba382c74c8e4903de04344408d4919e205943a48ad30b6e364c69a842f0035000e40e8dbb002e32cc42d8d07001634cc6a08dcf136a29ec3208e0b008a30a40e280a906ce3b5c1658db103a6000c0228a73016218bc51d882b0dba29ec1b481ef0806087c44083f5197a2df40b283bd07820264160805d05d2362a001cead00062d9c6c98cf115a5000e51d881d0dba382c53d8e991c92000c00a8ec31d8a00e41588eee80273ab436e8e0b14f63a6400b8da90b46031402a80990e92100c54e810d005e119c67880130dba01541b287470cea1efc51d85070afe008427386af0fc6196433389cb0d320f1c7844013993e004c7618d35070e0e240408313015622945f640218a0e1abc36e87bf0afe015425b8a8e801b27340064007867e001a00bc0211aa6016436e801714f6287c017882b07fe2f1c66c8c1110ce29cc10689d5128e05aa017c3770e25008600b8a7b124a016444f8a1f07fe1c4c4b2896703de2f1c060864314e5006e70f843f0b32006a00bc02f00ae02340248a7307fe2ac40e081c31056005c5658021017e01a4108865b0cbe07b44ea8423083235e407a82af101a13bc2594021809218cc5394017805e0ffc00b80bf0cb607ba00bc04914e60164017807907fe2ac40d58491128e20ac0e181c114761b7403282ef00d601245398059011600bc03c83ff156206ac24889471056080401080650e861b74233806d0a7a01d440688050afe07bc2018b870aee005c05d8761125a221c124807113ed01d62488be680db28ec69c406b899207bc32d80bb04922f9c4c083030d66005c27f4065818a274c3b14057809200bc03283ff0856015a032c67b14e5015e558865f035606b4064402f809229cc6d4802e80ab1efc5f2402f809229cc0228059080607bc0468a3b0dba0ffc215830d19862a740868d51001e1c4c137828b05120a0c248876104923b7c2338b8719b62a240178209060e278c18980f5088206741c4817c8043251c51d86dd143e24941ac8c050992259c697401180420d1c75685c10021013644f83e480930ffc5e340459476274c3438d6b0ec500e641580c71d863b141c88eb1135e26cc17680a5058100c62588e491d3200c41ec834f07b204c47584031801a325c0278add17f5004e6dd885b1c92341c3208e1f06b60ce46a080b5023e3b5c1618013087e006a009c5991b26106c5694007834e00e2001c08f002500060038401000629dc000862f13a6144c63c810700ca131c232871307aa1f12009c9cd1d2e19140064003800e10041b8800304ba0fba001c00114ee31e4001800101c6202c1b88007170a099413080510919002653b8a1d0dba1e5a001ca7b001229dc0018045002600c2022c0070812000453d889b143e28e4022826b124e24fc5fc8049003e34dc08a4049800228e400380490dba145a024cb5104ca09844548918808b000451c8a2b01d50026133800114f6002444b8927000e29dc296880b13a624fc022800114f620ac09240458c5e01ac2be883704ca098409d891910e20e742c28a67102608340a08103199500260438006800729cc53b8a7b0a5a00040038045009a28e429a8a1f1136249c2b38cdd07ee093c004879d0026012457a80031cb2043c3128809149e292431389908013000453d8a1f0a5a337446d8a730ace226c493824f000e0fdc51c825d1b52043450385ed0a8a1c5c0048a4900aa189459d89950c4e033202aca73000212fc0688d1f097901361b88007008a345a024c001079212fa022c0010cf629ca01cc49f001b37541a4800c802b190470f85e9009e325c23e8e97002900d6493889f0865006e4e6801a806329ec50f871301ae131a00dc9d9009e024464b80491cf100567138c8700ed004e49380e080230d5c006c09501420942001c92714ee17340188a77143e14b43ce8965098e342c10a80d4800329dc5fb8a77000600040088a7b0026043400180070e26119c1ae800d0c5e022c661825d0dba28ec2048035081a1214330880d07e2003c295836d052a109c1248c89015e024c183811d062603d40978014802729dc5398567128e1efc0d9801307ee001a009c10d0025005611c8e15046a23d41d34013818e18bc4e98a3b0e2628642ef85dd0d1e08ca000ca7717ee004453d8a770006001c00a80450116295420480011a6e247c13280a31d5a12c4415892b0b9a121c49d82e904f209ec1308377129a27a4206863318523a647248a49149e2d1c69986dd10b628ec7058cf10c5e004c495809709162cfc3b289711a5a05243d281c90a961ebc6c5880d013e22ea009cd070036042c0c2842900720d0400984c6807329ec0038239081224043bd8177069a07ac0a480f504920b9a00dc64118261ccc05a80031c3e07442f3806d1dae10fc4e68ad31b261c340278c9700ee375464389df1c4e02440698e791ba60bd42e5839f012900060018a77000e102400a801114f601140458713017a3ab436e84f9096218cc6148e991c9229245278b4714aa34cc495885b147619047058c130e6633c405a8e1f13a602b47978055193e0be42f3806d1dae10fc4e680010036341c080870d009e325c03b8dd5190e277c713809101a639e46e982f501861e4a000c007002229ec02284b11c9229dc001801501163a647058e1f0c82304c3998cf1016a102438980bd015a))) (q (q (ReplayFast.packedGroup 6 0x68c3ff8871127602942e488c4803720ac00d8a7b113e01ca011ca1f0091006e001801b0802008c53d8a1f1bca1c4a011c01b000609741b88c98803729cc058833b0046006c53d800306d2227c24482a3003d008e01185d514f5008e011801b000629ec50f871308020da436e8a7b113e1e7429682a3093a0eec5354023800629cc0588020803729cc00d80b10675006e00d8a4f1492005c4e98a73016229ec50f80030dba18bc0568a3b00461c4c1bb8967080200940018a7b0dba227c0118401143e1c4c1bb80170c5e274c34582a3007a1e741a0852d0bfa131c247807b05aa13ac3aa871f0b21009628781ef008e02e46a4888102ea0b6c05982b51996068c6e3402394e602c400180218eba06fa00dca7b0716173401a401594e613cc4a38837139e2c3c3ff855c80130dc4212843c8007000c004826b14f5000e00a8003001229ec492889f10562efc19d40158006002400a86dd14f6013200ac003001229ec1c5896512ce28ec31786dd06e2227c50f892503de20ac2018bd1177e0fd401c8d49003e1cbc3de823b0212214a004c003007e000c00b800900f2005400d832f0dca0234031882b13a606a40108a73040607bc201802505ba141c4b3862b0cae194c0a781e91b4a2a6c44383610492152c2318891013a019c27f8c1b055e0d7c01140258036009432a8d98804b000c00d882b0a2a3092011c4f51cd100864e9882b0b0213cc281823d0af62c3c11688410331006e004801b14e602c419d401b800620ac2d04015811600245ff863314e500460f78a3b016218bc0f0843d1102352465e844f00561ef401040098dba005c659885b1a0e002c3208e1f000636ec724862f14760024045804d1d32382c01180270f62029c55b87e502ca1d4464f874906b616dc2f18a3310220d9c4bf80111b76005c659885b1a0e002c0018027156e327c1ad862f14761b743d8816500461f943a485b70bc628cc408836712fe00240458d35009a382c74c8e4900361b7451d87e50ae619d400a401b9852380c6018327058619040128ead19e2254c00d40119b9e0f744da8c03087e0c9c4e682cb009e325c0088c871c4e3a5c5b3881919e23aa2013c00901161b74001804d1c163a6400b8cb310b6341c00586411c3e36ec7248d331a82009c6dd80171966216c683800b1a66350401180b10dba000c004804d1c16022c74c8a3b0c5e1904724835d0076008c36e85c7105626da01dcc29038a02a41b38ed7058600dc01d81650e8a083458e809909fa33c40298ad31d62364c00d8ead0842358c1b482811076064a01dc6dd002e18bc51d802301620d7401b8641000600240268e0b1b7632cc42d8d070016350461480a9038a0d9c76b82c301163a647248d350076341c6788ad28077364c00d8ead0842358c1b4828d050620ec0c981210075009e6e78045103a0f3c4e989b51852009c21f80a906ce273476b82cb009e325c0088c871c4e3a5c5b38d9319e22b4a025c62f1d86170469a84ab1d3e046c01b403b996e012c07b40378b6e10d460a4023800629cc41585a0802b28ec36e810d009213c4381864c801328ec00b862f0dba07bc0018009016222045be8be50b3a05943a480990b6e00542b98ab704ce0114074882b0ff20b04174800512b61b244bb80fa802b1b740f780b11102167404c862f147605945f28b7d05220aa43ae821f167a25c410581b5036e113c00a8a1d12b6284c121882b13a6031c3de82c100aa0ae447b89bf0dcd005636e81ef1102167404c862f147605945f28b7d05220aa46d5882b0806011416083f513a61ef417482b91e3a13d404d86d30d01002653982670089001615481ef080611841b88a890fb2053425a82b7004632da001c00314aa0cec058863314e5000e00180dd000a000c04540058006295436e89f504ce00540048003000a07bc5248a4f13fa27d4133803714aa1d7436e846108e60aa414881ef10b2100c1fa8415083e015c53980b1167a03d412280510076016c00f8a30802b188c55580150f7e348202bc7bf15861d8a02ac82b0dba07bc022862f13a629cc0588b3d043e220400a8d49041632f40b2874706ca02641608d710d9a029201bc82b0dba18dc032862f14e61984058899b133a220405281650581002649f882b072a038c520805f0581001600280030e860022002c0050006186c50e86dd0f3a0c7a002c003138601ba001c00500062954492833b1056227c09a400580062d1c5248a4f002e07bc4928a1f009220ac09a888113a61b742018a3b0c5e01145be8be50b3a145c0b28039098a0b043a3809907ea007c17480a5047621546d1829702f61a9c05984f515b200dc65b8005099d01266d5802f1539009e65981c51466009c6144039802e18bc23d8a73016222042c888d502ca13ac58d40158e8607bc6a4400394aa000c3198a730406087a009c36912be16ec1908a80800729545a38a49149e000c4fe89f5002a004c53d882b0dba011431789d314e602c401c8a7b055220ac1b886f5036a24ac201806107e900e679781ef043e10f46a48cbd089e0d9456c802181320c8a009c82b0dba24fc158862f13a6202c1608013173900560018daa802716f44d680830aa5000e52a8a49000636ec00b8cb310b6341c0058a551a6635045a38a49149e00940098c29015207141b38ed7058629cc058862f1476) (ReplayFast.packedGroup 5 0xb400d82750f9a28ec0b28007010a32d2005c7790ca619541f34007802e000c05f81ef1102003c010801b06aa008c41b8275080600b43e680251d5a20746e78dbb1966216c683800b0dba28ec31781650582171c61480a9038a26144bf89b51c3e29ec7058641001a00dc025843f00123a642f18c9f1c06004c1938006804b1b742ce809917ca1ef451d840313a618bc1b483f507820ef41dd8d8b05fe29ec15f82210796287c1b78a0b047626244c1809f0de6332a011c01b00060d5451d86dd080602fc2be815500fa29ec44f8c8e804328ec36e801b0006100c01689d30c5e02fc0f788811016144c1f7870f04ea027c3e6896b17ca16740b28c6d031237643a087fd08ca131c49e894b11a626942dc868d1896282c5258126801f003c00dc06514e5004636f87731db9003600b80030dba20ac4ad89d30c0a022c008853f0019003e0018161001d006608180ed09e635140ff876900fd00564998790800f20746dd8dcf1c160b2c0038e271d2e2d9c40c8cf11d5100262c884eb13a618bc36e8a3b018e0bdc665816517ca2df43ff87410e8e0024012401399e216ba007c263123e12c42868712801b28ec52a86ef0bae03a407d4003800620ac0964009937a0aca001c009143a01240018409008e07bc00b800d016202dc2c280bb14e613cc4a3801310560e0424489d516f61d3c114800e802700340588a730b0a0024001808b002a1d745a8400f94e61efc2ae86230aaa3414353400d804600260018409008e006c1a2800904ba1b3c14c8049001e06841b98edf050a00cc63140098012274c001801b068a011c01388371256156a004c01713a6000c204804703de29cc058821f0676130c106802b000600a46998017196630a40548a73038a261476b83e901620cec42d8d07043e082c10684c300422cf400d834503de011c07989d31b9e023474c80091c1639246788ad31b26054c386800d0026074c4e6800306d2122420a840904721b4405884c3068a07bc02380f3011a09dc01780f5032600c400c8d3d0086022416483aa80572f641f78377147618bc01584eb016615543bd402f947a0414158805c801b3a647568a3b0c5e2354320816503a62c4c0068c970c76013a00ac9d312b61efc51d86370029008e00180210115002650f800300360024024889f008e0d144e98027106e01ca004ca730046000c00d80b10a5a002400b8239143e274c10f833b098608340178b51091220dc00f8c6f0ce20e5c5b580351492293c0124035800602c450f80090a5a31bc5b583970ce2005c65a87270aaa13ac4928bd10b2a13b2013c1a1105621f458740258e8e1d042c884eb05aa)) (q (ReplayFast.packedGroup 3 0x1d3453d86dd1476043444f8a1f1b56282a002c00714e6000c1aa8403005a00143a1862f017e07bc44086dd14762df408c8f130c0a138c3e68a7b00161ca2003c01708f6000c05f81ef110200144e984f30e861ed4008862f0d4e07fc1778a3b0232100c00c8769008223241a68882800b003c00d8003080600b431780bf03de220436e8a3b004620dc13a87cd17ca05943de82c1000e0dc409388f907ea001401c801f04760052002c003000e007400b801b0dba02fc0f78403005a008c13a87cd106e28ec440862f02ca0b042e3859d01320d5453d86f5001a00dc0048004800f000c05f862f0dba008c0f788810806) (ReplayFast.packedGroup 0 0x29dc001800117ed000e0018a790dca000c53c8a55147e29e2001c0050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800800a000008080002000000004000820008000000010240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800800a000008080002000000004000820008000000010240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800800a000008080002000000004000820008000000010240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 52, 87, 101, 107, 122, 157, 175, 183, 205, 207, 219, 231, 234, 243] 0x804800800a000008080002000000004000820008000000010240000000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
